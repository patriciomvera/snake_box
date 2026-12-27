import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s29721 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3506545) (lf 286731) (lf 286731)) (node (lf 1523884) (lf 9372080996614564446262) (lf 1523884) (lf 1523884)) (node (lf 6107553803) (lf 7748515291257270468616) (lf 6107553803) (lf 6107553803)) (node (lf 131956832059566) (lf 9003056034351061729318) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 95117487743109) (lf 981880382318559267) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864341) (lf 1157503178686709768) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 135249460641806) (lf 46734814781461) (lf 46734814781461)) (lf 9445854497302006923448)) (node (node (lf 47832447000599) (lf 6715371531134182948888) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 141303753916436) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967399051474) (lf 1044942872669356052) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3293453)) (node (node (lf 1351717) (lf 9372080983420424912926) (lf 1351717) (lf 1351717)) (node (lf 178125984563269) (lf 1157540566243360838) (lf 178125984563269) (lf 178125984563269)) (node (lf 876579) (lf 115462009143366) (lf 876579) (lf 876579)) (lf 3473729))) (node (node (node (lf 10134560903) (lf 3506553) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 7896134315027861192776) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 127552744914956) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1675407239156768852) (lf 9224317900536851087428) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 25840603766799) (lf 1144026463994478627) (lf 25840603766799) (lf 25840603766799)) (node (lf 11437260579666835849238) (lf 1157559253780561928) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1098997070630109380) (lf 7748524301755060109326) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 139654890217658)) (node (node (lf 7896026205551489900690) (lf 9372026936926361485336) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16980091037) (lf 11141390374) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 1108013059601661972) (lf 16980353243) (lf 16980353243)) (lf 3424537)) (node (node (lf 1368103) (lf 8855364989270316662824) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 141303619682412) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 16509747308) (lf 15638257831) (lf 15638257831)) (lf 3424585))) (node (node (node (lf 1188989886728896521) (lf 878288798419763216) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11745419407) (lf 9371927886321861476428) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 7748515293456293724172) (lf 1712209) (lf 1712209)) (node (lf 1135041811574325428) (lf 9003056058540317540434) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 927837191354318991) (lf 7379382255796850196496) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655833) (lf 1157559254048997388) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 882787994900283412) (lf 122609976631447) (lf 122609976631447)) (lf 9445881521099733975230)) (node (node (lf 1286173) (lf 9371765730346996776988) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 17249026170) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 7748371183765775745046) (lf 8523603999) (lf 8523603999)) (lf 3309861)) (node (node (lf 22542605918217) (lf 8043699245025388494892) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 738665108095533064) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 9002893903664964468772) (lf 136904835899593) (lf 136904835899593)) (lf 3277139))) (node (node (node (lf 6198790635083801870468) (lf 927828389891694622) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686313) (lf 9372081014206750490710) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 82472901722126) (lf 14027399313) (lf 14027399313)) (lf 1144050661371592886)) (node (node (lf 7674638256168252850316) (lf 9371864802941729341456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 1098966829294845966) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 891802890870751252) (lf 8120901657) (lf 8120901657)) (lf 3260675)) (node (node (lf 855771900802154638) (lf 7527109338470707314718) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1548465) (lf 1157552658723962918) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 137449960325156) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440943)) (node (node (lf 128104447402121) (lf 9150485880549023481910) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 135249057988616) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930637) (lf 7748515307749944885286) (lf 68727060930637) (lf 68727060930637)) (lf 3342691)))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 1597573) (lf 1597573)) (node (lf 11068316686594672459788) (lf 8043744288718243676218) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1486246156383649802) (lf 78074720927756) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 13577380161132188991536) (lf 1125991174495895590) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 95118293049477) (lf 981884780365135907) (lf 95118293049477) (lf 95118293049477)) (node (lf 11363716799950966136852) (lf 738678858701897736) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 51132995510293) (lf 7748371179367729233934) (lf 51132995510293) (lf 51132995510293)) (lf 69827377979483)) (node (node (lf 87421443301523) (lf 7527055291976643887128) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094009373) (lf 1157516373765963798) (lf 4094009373) (lf 4094009373)) (node (lf 137453719216338) (lf 1126007667169984532) (lf 137453719216338) (lf 137453719216338)) (lf 3408145)) (node (node (lf 1315079681447600162) (lf 8855256902879259574312) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 125907840344261) (lf 1157560357452955718) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 135253218738246) (lf 1892547) (lf 1892547)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3244411) (lf 11208351879) (lf 11208351879)) (node (lf 1360121175480778766) (lf 8043744296414825070664) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 990906280989720716) (lf 137448349712396) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 139104933028021) (lf 9224416979728653418564) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9961593105863934074890) (lf 981901273039798307) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16577405111) (lf 1157507577001721868) (lf 16577405111) (lf 16577405111)) (node (lf 48934106587159) (lf 945833994321805326) (lf 48934106587159) (lf 48934106587159)) (lf 68727732084845)) (node (node (lf 1253401) (lf 6862900449926877265948) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 17248600134) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 90170020102166) (lf 14832803997) (lf 14832803997)) (lf 3375389)) (node (node (lf 1324087980348203042) (lf 9150548923247225389096) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 179226167279687) (lf 1157562559563251828) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577781959) (lf 137455463252086) (lf 16577781959) (lf 16577781959)) (lf 3162443))) (node (node (node (lf 110510650499207) (lf 981863889644052496) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288719377) (lf 9150666037728258162766) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 1044912086612508684) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511223) (lf 1099005860212736104) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 26939175854093) (lf 7526974222785304559632) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639541) (lf 725162012908371982) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 11006148628) (lf 135804653068487) (lf 135804653068487)) (lf 1056889)) (node (node (lf 85837127663781805736230924) (lf 9372026939125384740892) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325151) (lf 1044925284308811812) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 9076545764274534137878) (lf 14967070879) (lf 14967070879)) (lf 3260711)) (node (node (lf 57727112224777) (lf 9372080991117006307372) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 82472499068936) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063144) (lf 9076689887159191650340) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3318163))) (node (node (node (lf 7379454317793767399558) (lf 1080971123556745246) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16174686377) (lf 9372081016405773746266) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 675618016679084046) (lf 185823237144659) (lf 185823237144659)) (lf 66528440393833)) (node (node (lf 14161207443) (lf 5829873772398985314328) (lf 14161207443) (lf 14161207443)) (node (lf 1414197357364871227) (lf 141297310679060) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564384921) (lf 1098968476816801812) (lf 14564384921) (lf 14564384921)) (lf 3350935)) (node (node (lf 8191210140627843072142) (lf 9371783745845017919518) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515681) (lf 1157560355305472038) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 127554489745446) (lf 2105567) (lf 2105567)) (lf 3424565)) (node (node (lf 128105521160357) (lf 9371873831031705026614) (lf 128105521160357) (lf 128105521160357)) (node (lf 7969930299079227113608) (lf 7305649318299359805448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788193594314408012) (lf 9224254833649393369126) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3342697)))) (node (node (node (node (lf 106662426886276) (lf 3277175) (lf 106662426886276) (lf 106662426886276)) (node (lf 11879686309) (lf 9150566947541339553850) (lf 11879686309) (lf 11879686309)) (node (lf 7315529805) (lf 747674506507747340) (lf 7315529805) (lf 7315529805)) (node (lf 16175145169) (lf 7748524331441874059332) (lf 16175145169) (lf 16175145169))) (node (node (lf 774704907479523460) (lf 981894675969933347) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16443187381) (lf 1157532865501102088) (lf 16443187381) (lf 16443187381)) (node (lf 119311307530437) (lf 9224110705267177717774) (lf 119311307530437) (lf 119311307530437)) (lf 69827243499579)) (node (node (lf 118208171548823) (lf 7527109335172172431384) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107373) (lf 1157552657650221078) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 1107994367903711252) (lf 6241869853) (lf 6241869853)) (lf 3522833)) (node (node (lf 99517145063557) (lf 9297996775047603634216) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 1108000967859552338) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 134154512400466) (lf 15638241445) (lf 15638241445)) (lf 3293509))) (node (node (node (lf 13356032135) (lf 3473789) (lf 13356032135) (lf 13356032135)) (node (lf 11879702695) (lf 9371909869724328706120) (lf 11879702695) (lf 11879702695)) (node (lf 52232104501263) (lf 738667311950757900) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104664461525) (lf 9224480030123436720196) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 113811198713999) (lf 1117012562409111587) (lf 113811198713999) (lf 113811198713999)) (node (lf 12282290327) (lf 1157515273583230988) (lf 12282290327) (lf 12282290327)) (node (lf 65426781003799) (lf 1044913186124136462) (lf 65426781003799) (lf 65426781003799)) (lf 9445872513900345000124)) (node (node (lf 84628054252200188107194376) (lf 8043492070646436053020) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228243487) (lf 17248878696) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 115458787917846) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 819750800968704134) (lf 9371927866530652176424) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118210990497927) (lf 6051171642093026263048) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642313) (lf 8560036937906308562980) (lf 66528037642313) (lf 66528037642313)) (lf 3342667))) (node (node (node (lf 110510650499205) (lf 878288799225069596) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703085) (lf 9372026969911710318676) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 747675606019375118) (lf 14027448525) (lf 14027448525)) (lf 1684415537923153974)) (node (node (lf 82209907429036952849072140) (lf 7379472327789397770256) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 1157515273717448718) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 14093533204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105593)) (node (node (lf 1302559) (lf 6862972508620426952734) (lf 1302559) (lf 1302559)) (node (lf 401441) (lf 1157559255659610148) (lf 401441) (lf 401441)) (node (lf 17114587343) (lf 91270471270436) (lf 17114587343) (lf 17114587343)) (lf 3424553)) (node (node (lf 89464347826477860678582280) (lf 9371765743541136310324) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614661) (lf 90169080578056) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052578913616040) (lf 9076743930354720194596) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473761))) (node (node (node (lf 122891) (lf 810742494416699427) (lf 122891) (lf 122891)) (node (lf 12550840467) (lf 141296371245064) (lf 12550840467) (lf 12550840467)) (node (lf 118211795902611) (lf 90169483231246) (lf 118211795902611) (lf 118211795902611)) (lf 113643749955257345633878072)) (node (node (lf 46732801155093) (lf 8043483061248158040088) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845873339) (lf 141300398063636) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 945847186716147732) (lf 16711885001) (lf 16711885001)) (lf 3514795)) (node (node (lf 270361) (lf 9298086841542593069086) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 1157533969039278148) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 137450094542886) (lf 2105565) (lf 2105565)) (lf 3473719)) (node (node (lf 8560081976655523119240) (lf 8855401025763917086774) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443753096) (lf 7231871349203642138632) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17114734767) (lf 9002902911963730853926) (lf 17114734767) (lf 17114734767)) (lf 3309933)))) (node (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 12684992653) (lf 9372062984415078187066) (lf 12684992653) (lf 12684992653)) (node (lf 59928551661581) (lf 91268860657676) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867093) (lf 8560235113882099269700) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918828892453707908) (lf 981896882039767116) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702591025317) (lf 1044923633363648520) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 9002758783581515202574) (lf 134704470319301) (lf 134704470319301)) (lf 13946306040904549089338)) (node (node (lf 118208171532435) (lf 8043699234030272217112) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 11006148641) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 1098993765584617492) (lf 6241755165) (lf 6241755165)) (lf 3211543)) (node (node (lf 1026919682631073957) (lf 7896107275837910876200) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7822338331541218279556) (lf 1157559260223012968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099005867796758692) (lf 134155988795496) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 3473791) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226767) (lf 9371900864724097204300) (lf 12819226767) (lf 12819226767)) (node (lf 14966972615) (lf 9002758782482003574796) (lf 14966972615) (lf 14966972615)) (node (lf 1135043461982748884) (lf 9224317901636362715206) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 113811198828687) (lf 1144046259834699888) (lf 113811198828687) (lf 113811198828687)) (node (lf 9076653869361651826838) (lf 1044923633632083980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 9224470993237368012814) (lf 119311441748119) (lf 119311441748119)) (lf 14093889002893308837950)) (node (node (lf 972865490711134344) (lf 7379472334386467536924) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819325103) (lf 17248977012) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 135249997512726) (lf 6376054863) (lf 6376054863)) (lf 3178789)) (node (node (lf 1035927981531652230) (lf 7896026213243641315372) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486430125394151096454) (lf 9002650693891923230728) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361844068098120) (lf 9224119724561060380708) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3490127))) (node (node (node (lf 92919001391241) (lf 783713199668355102) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702701) (lf 9371927891819419615318) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 78072573493262) (lf 14027432137) (lf 14027432137)) (lf 136905775308983)) (node (node (lf 114908697059469) (lf 7822320286348798918672) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622761) (lf 1157552657113350158) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 16509747220) (lf 8120901719) (lf 8120901719)) (lf 3195139)) (node (node (lf 10551816850933027094542) (lf 7822230222052832739358) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1564849) (lf 882796797234806822) (lf 1564849) (lf 1564849)) (node (lf 778321) (lf 127554355527716) (lf 778321) (lf 778321)) (lf 3391789)) (node (node (lf 92919941079177) (lf 9372080995515052818484) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 115457848393736) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930667) (lf 1098968476817391652) (lf 68727060930667) (lf 68727060930667)) (lf 3195235))) (node (node (node (lf 42334217707533) (lf 1116987273641295907) (lf 42334217707533) (lf 42334217707533)) (node (lf 12215287954) (lf 141303619682337) (lf 12215287954) (lf 12215287954)) (node (lf 981901281160872082) (lf 115458251046926) (lf 981901281160872082) (lf 981901281160872082)) (lf 136905641238713)) (node (node (lf 1243039680132513813) (lf 8043492068447412797464) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 2056379) (lf 141302814277652) (lf 2056379) (lf 2056379)) (node (lf 6376087635) (lf 1107976775717404692) (lf 6376087635) (lf 6376087635)) (lf 3211529)) (node (node (lf 1319065) (lf 9371927861033094037534) (lf 1319065) (lf 1319065)) (node (lf 1728707) (lf 141300398391364) (lf 1728707) (lf 1728707)) (node (lf 1777825) (lf 13154222148) (lf 1777825) (lf 1777825)) (lf 3350935)) (node (node (lf 12550791341) (lf 9298140897932261146678) (lf 12550791341) (lf 12550791341)) (node (lf 7181393997) (lf 747672312182259720) (lf 7181393997) (lf 7181393997)) (node (lf 15503843503) (lf 945847188461338662) (lf 15503843503) (lf 15503843503)) (lf 3408241))))) (node (node (node (node (node (lf 17314365450) (lf 3539313) (lf 17314365450) (lf 17314365450)) (node (lf 1523886) (lf 8043699252721969889338) (lf 1523886) (lf 1523886)) (node (lf 7181295627) (lf 8560235080896750436360) (lf 7181295627) (lf 7181295627)) (node (lf 139654084542638) (lf 9076843010646034153510) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 95118293082253) (lf 918833285130780707) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325524299797) (lf 88519813005320) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135158293) (lf 137448483930126) (lf 64327135158293) (lf 64327135158293)) (lf 9445854496202495295672)) (node (node (lf 47832447049751) (lf 7895963151853741735960) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 10805755926) (lf 4094074925) (lf 4094074925)) (node (lf 122060556427474) (lf 107759387836436) (lf 122060556427474) (lf 122060556427474)) (lf 3211535)) (node (node (lf 10773132750418941878306) (lf 7822230227550390878248) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 178126521434181) (lf 1157552660871446598) (lf 178126521434181) (lf 178126521434181)) (node (lf 23757406242) (lf 127556637229126) (lf 23757406242) (lf 23757406242)) (lf 3506497))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (node (lf 11142112670088899641358) (lf 8855365006862502707272) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114362968211596) (lf 9396125708) (lf 114362968211596) (lf 114362968211596)) (node (lf 1675407239156768820) (lf 1044942872938086468) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 43432789811215) (lf 1144026468625399884) (lf 43432789811215) (lf 43432789811215)) (node (lf 11437512784544570728486) (lf 1157503178955145228) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1098999269653364932) (lf 891790798793261070) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 138555311210682)) (node (node (lf 7896026202252887867526) (lf 9372080980121890029592) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228341815) (lf 17248337958) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 1126027458379579412) (lf 14832853149) (lf 14832853149)) (lf 3473689)) (node (node (lf 30239724216359) (lf 9150512894450206359592) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 141303753916524) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023655) (lf 16778215532) (lf 2023655) (lf 2023655)) (lf 3457353))) (node (node (node (lf 1188989886728962057) (lf 783705503086960656) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1450033) (lf 9372026965513663807564) (lf 1450033) (lf 1450033)) (node (lf 7583965263) (lf 7748524300655548481548) (lf 7583965263) (lf 7583965263)) (node (lf 9298276040562678857908) (lf 1098993765584830546) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 927837191354310790) (lf 7822104113566684741648) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8120639543) (lf 1157560353560641548) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 891795194289242132) (lf 135804116164807) (lf 135804116164807)) (lf 2105473)) (node (node (lf 51131384569877) (lf 7527172387765978988572) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114325175) (lf 747687708901818404) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 738672809508896790) (lf 14967070935) (lf 14967070935)) (lf 3326245)) (node (node (lf 57727112241189) (lf 9298077842039919706156) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 747672307484491784) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474212521) (lf 9076680879959936892964) (lf 128108474212521) (lf 128108474212521)) (lf 3293523))) (node (node (node (lf 7379382255801213173892) (lf 927848736225869854) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686289) (lf 9298239996915272777818) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 6051207674188580175886) (lf 16174948497) (lf 16174948497)) (lf 1117028512710705334)) (node (node (lf 7674638256168252850312) (lf 9298140877041540218896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622809) (lf 1157559254183215118) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 945846087204503572) (lf 14564384981) (lf 14564384981)) (lf 3293443)) (node (node (lf 999887088878010510) (lf 8043618172535514284062) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1548449) (lf 91270270517286) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 107763280150566) (lf 1827037) (lf 1827037)) (lf 3457327)) (node (node (lf 97318121808009) (lf 9371846809433940754486) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668906181) (lf 137448081276936) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930605) (lf 8560172046994641551398) (lf 68727060930605) (lf 68727060930605)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 11068532865974057410596) (lf 9298122885732774887482) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1486246157188956170) (lf 7231763265011608305676) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 13577380161132188794928) (lf 9076897053841562697766) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 112710479093893) (lf 1144021519950659638) (lf 112710479093893) (lf 112710479093893)) (node (lf 11363716797751741415444) (lf 747686057956655112) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 64327672045589) (lf 738668411462385678) (lf 64327672045589) (lf 64327672045589)) (lf 69827377979451)) (node (node (lf 100615582834835) (lf 9297969744653746339864) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107757) (lf 882794047717539862) (lf 8389107757) (lf 8389107757)) (node (lf 137453853434066) (lf 945864778902454292) (lf 137453853434066) (lf 137453853434066)) (lf 3440913)) (node (node (lf 99517413531813) (lf 9150404808059149271080) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377215173) (lf 1157562556476244038) (lf 125908377215173) (lf 125908377215173)) (node (lf 15436906690) (lf 137452242026566) (lf 15436906690) (lf 15436906690)) (lf 3195205))) (node (node (node (lf 13355835527) (lf 3277179) (lf 13355835527) (lf 13355835527)) (node (lf 11879702695) (lf 8855401035659521736776) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 7231862344203410636812) (lf 1695823) (lf 1695823)) (node (lf 136905641205973) (lf 1098986069003436100) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 96216999387271) (lf 1135023662652096547) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107859607) (lf 10805673996) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641470487) (lf 9002956941965119864846) (lf 52232641470487) (lf 52232641470487)) (lf 68727732084797)) (node (node (lf 13745439023113) (lf 7379409283991684235292) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 14094180434) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 91269531746326) (lf 16980353229) (lf 16980353229)) (lf 3391773)) (node (node (lf 100617059377319) (lf 9371909852132142661672) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167328839) (lf 6124949611188743929864) (lf 179226167328839) (lf 179226167328839)) (node (lf 16577781927) (lf 7231871364596804927524) (lf 16577781927) (lf 16577781927)) (lf 3195211))) (node (node (node (lf 92919001325703) (lf 1134986279256350736) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583703087) (lf 9372026966613175435342) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 675618010907705358) (lf 7583965257) (lf 7583965257)) (node (lf 66528440148023) (lf 1126035154961088620) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 44531361898509) (lf 7895918111459421437968) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825541145) (lf 1157507577135939598) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 11140382740) (lf 135804116066455) (lf 135804116066455)) (lf 1056881)) (node (node (lf 103364831715468) (lf 9372080982320913285148) (lf 103364831715468) (lf 103364831715468)) (node (lf 516145) (lf 1157552658589745188) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 9224119716864478986262) (lf 14967038159) (lf 14967038159)) (lf 3309863)) (node (node (lf 89462576903014139050622984) (lf 9372026949020989390894) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729259970569) (lf 7231799291609604079624) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 8560235096289913225252) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375457))) (node (node (node (lf 7379454317793767399556) (lf 1135014319085289502) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686353) (lf 9372063014101892137072) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 9002686725987477143566) (lf 185823505580115) (lf 185823505580115)) (lf 113643749955258445950943288)) (node (node (lf 1728659) (lf 6198808653873847435288) (lf 1728659) (lf 1728659)) (node (lf 1414197357364871227) (lf 1318932) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564368585) (lf 1107975676205760532) (lf 14564368585) (lf 14564368585)) (lf 3416479)) (node (node (lf 1318945) (lf 8043699237328807100446) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 1125991177113255974) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 11140956198) (lf 1826977) (lf 1826977)) (lf 3359031)) (node (node (lf 128104447385737) (lf 7896161326730020814902) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 7748371176069194350600) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429734148749316948012) (lf 7748524314949199642662) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3178861)))) (node (node (node (node (lf 9463472261) (lf 3309943) (lf 9463472261) (lf 9463472261)) (node (lf 11879686285) (lf 9298239979323086733370) (lf 11879686285) (lf 11879686285)) (node (lf 7315497029) (lf 1098955282677137420) (lf 7315497029) (lf 7315497029)) (node (lf 16175145137) (lf 8560181070686570725444) (lf 16175145137) (lf 16175145137))) (node (node (lf 918820095555379332) (lf 954875276826345507) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12685058213) (lf 891801246032773128) (lf 12685058213) (lf 12685058213)) (node (lf 134704738771155) (lf 7305658328797149446158) (lf 134704738771155) (lf 134704738771155)) (lf 13946306041455445885018)) (node (node (lf 100615582834823) (lf 8855337958876459368472) (lf 100615582834823) (lf 100615582834823)) (node (lf 12685107357) (lf 141297311383574) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 1126008766681628692) (lf 8389369941) (lf 8389369941)) (lf 3178773)) (node (node (lf 99517413499013) (lf 9371783751342576058408) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 1157560358258262098) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 135254024044626) (lf 16443547845) (lf 16443547845)) (lf 3342661))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 9372026963314640552008) (lf 12819226791) (lf 12819226791)) (node (lf 12322848423588720590862) (lf 7231871351402665394188) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104664461493) (lf 945864780647383110) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96217938911367) (lf 1135026961187029027) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577388711) (lf 747686058225090572) (lf 16577388711) (lf 16577388711)) (node (lf 65427317907479) (lf 1098956382189486094) (lf 65427317907479) (lf 65427317907479)) (lf 1153060609606779068)) (node (node (lf 101715094462601) (lf 9297870667660967264284) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341871) (lf 1319020) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 127553416003606) (lf 6376087639) (lf 6376087639)) (lf 3359007)) (node (node (lf 1035927981531660455) (lf 9372026945722454507560) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023109831) (lf 6124958618387998687240) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 747687705345048612) (lf 66528037642281) (lf 66528037642281)) (lf 3391821))) (node (node (node (lf 92919001325701) (lf 918820090991108124) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288670225) (lf 9372081013107238862932) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 891790796242714638) (lf 14027448521) (lf 14027448521)) (lf 1684412239320891446)) (node (node (lf 82209907429036952849072136) (lf 7379508356586416799760) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 747675612126429198) (lf 12416639145) (lf 12416639145)) (node (lf 9076770979996205891734) (lf 15570108436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105585)) (node (node (lf 34636696838159) (lf 8043564129339985739806) (lf 34636696838159) (lf 34636696838159)) (node (lf 96718788214909369626001440) (lf 1157560355171254308) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14966972575) (lf 107763145932836) (lf 14966972575) (lf 14966972575)) (lf 3457321)) (node (node (lf 89464347826477860678565896) (lf 9371864822732938641460) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502125765) (lf 91268592222216) (lf 119310502125765) (lf 119310502125765)) (node (lf 8255283307) (lf 9224317882944665042980) (lf 8255283307) (lf 8255283307)) (lf 3514795))) (node (node (node (lf 1155085) (lf 918828887084204067) (lf 1155085) (lf 1155085)) (node (lf 12550856851) (lf 1319041) (lf 12550856851) (lf 12550856851)) (node (lf 120410819158163) (lf 91268994875406) (lf 120410819158163) (lf 120410819158163)) (lf 136905775554793)) (node (node (lf 46732801187861) (lf 6198817661073102192664) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564859) (lf 141300532297748) (lf 1564859) (lf 1564859)) (node (lf 14564270233) (lf 1044926379994693652) (lf 14564270233) (lf 14564270233)) (lf 3547567)) (node (node (lf 270353) (lf 7896161313535881281566) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 945863684692525124) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 108864805060676) (lf 1810593) (lf 1810593)) (lf 3359035)) (node (node (lf 8560118005452542083208) (lf 9150548930943806783542) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6107553869) (lf 7305658325498614562824) (lf 6107553869) (lf 6107553869)) (node (lf 16174932143) (lf 9076689888258703278118) (lf 16174932143) (lf 16174932143)) (lf 3342701)))) (node (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 9372080998813587701818) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 107761535320076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867061) (lf 945863681135755332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7527046286980976582788) (lf 1080976068271767587) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1098981675520925860) (lf 1157552656710696968) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 9076545759876487626766) (lf 134704738771141) (lf 134704738771141)) (lf 139105067032763)) (node (node (lf 118209782210711) (lf 9298077831044803428376) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091061) (lf 11007172644) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 1108000964973576212) (lf 8389369885) (lf 8389369885)) (lf 3277079)) (node (node (lf 1026915284316102788) (lf 8043681228427855724584) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412634141899923931268) (lf 1157560359734657128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908967) (lf 135255500439656) (lf 1908967) (lf 1908967)) (lf 3260743))) (node (node (node (lf 40134926082057) (lf 119859854393379) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564847) (lf 9371909871923351961676) (lf 1564847) (lf 1564847)) (node (lf 13893165199) (lf 9076545758776975998988) (lf 13893165199) (lf 13893165199)) (node (lf 1135043461982748852) (lf 9076843028238220197958) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 783713206245908614) (lf 1135043453861691427) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1515577) (lf 1157552656979132428) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 10066509844) (lf 135804250415303) (lf 135804250415303)) (lf 17114816759)) (node (node (lf 972878685320454294) (lf 7379481341585722294300) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325087) (lf 16510099574) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 137449020801046) (lf 6376054815) (lf 6376054815)) (lf 3195173)) (node (node (lf 1384489) (lf 9371765739143089799212) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 9076437670186895654920) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621357445551554600) (lf 7305793448880598712356) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3162451))) (node (node (node (lf 110511187435657) (lf 878297595452440606) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702697) (lf 9150666042126304673878) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 1098956382188765198) (lf 16174948557) (lf 16174948557)) (lf 140204310192311)) (node (node (lf 114908697059465) (lf 9150485859658302554128) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622745) (lf 78072573599758) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 16778215444) (lf 8120901717) (lf 8120901717)) (lf 3219847)) (node (node (lf 10551960966121102950414) (lf 8855247890182446678046) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1564833) (lf 891803996489564198) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 11006738468) (lf 761937) (lf 761937)) (lf 3506477)) (node (node (lf 128104447402149) (lf 8043618185729653817398) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 127552476479496) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478797) (lf 1107975676206350372) (lf 68726792478797) (lf 68726792478797)) (lf 3228003))) (node (node (node (lf 42334217805837) (lf 1135001672419213347) (lf 42334217805837) (lf 42334217805837)) (node (lf 12483723410) (lf 725156514947497992) (lf 12483723410) (lf 12483723410)) (node (lf 981902380672499858) (lf 127552879132686) (lf 981902380672499858) (lf 981902380672499858)) (lf 9445854497302812360920)) (node (node (lf 1237015) (lf 8855148807692109463576) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 10805411860) (lf 4094124085) (lf 4094124085)) (node (lf 8255135827) (lf 1125991174495322132) (lf 8255135827) (lf 8255135827)) (lf 3293449)) (node (node (lf 1319057) (lf 9298239963929923944478) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 1157559257807093828) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 134153572876356) (lf 2105553) (lf 2105553)) (lf 3375425)) (node (node (lf 12483674284) (lf 9150666024534118629430) (lf 12483674284) (lf 12483674284)) (node (lf 6107537419) (lf 9002758780282980319240) (lf 6107537419) (lf 6107537419)) (node (lf 17114456239) (lf 9002956955159259398182) (lf 17114456239) (lf 17114456239)) (lf 3441009))))) (node (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 9298077849736501100602) (lf 1417261) (lf 1417261)) (node (lf 7181393931) (lf 945830695786921992) (lf 7181393931) (lf 7181393931)) (node (lf 139653413453998) (lf 9224416963235979001894) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 112710479126669) (lf 981883680853491747) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987297813) (lf 141296371138568) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 6125057700878335901710) (lf 64327403610181) (lf 64327403610181)) (lf 2056315)) (node (node (lf 1252047977422454807) (lf 8043537104443686584344) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094074909) (lf 17248206870) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967399051474) (lf 1098986069003108372) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3244303)) (node (node (lf 1315075283132653602) (lf 7379517376979811090472) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 178126521466949) (lf 141300532609094) (lf 178126521466949) (lf 178126521466949)) (node (lf 1892581) (lf 13288439878) (lf 1892581) (lf 1892581)) (lf 3522881))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 1360121175547961382) (lf 9150512912042392404040) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 120960239378572) (lf 134149814779916) (lf 120960239378572) (lf 120960239378572)) (node (lf 1675405039931916340) (lf 9003056050843736145988) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 43433863553039) (lf 981897974504865827) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639143) (lf 88520081440780) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269854716100) (lf 9002902898769591320590) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 139654822838458)) (node (node (lf 7896026205551489900678) (lf 6420178592157042720796) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228341807) (lf 13154656324) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 134148204101652) (lf 14832804045) (lf 14832804045)) (lf 3490073)) (node (node (lf 1324083581899038754) (lf 8043744278822639026216) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1468220762757857351) (lf 141304022384748) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892551) (lf 135256305746036) (lf 1892551) (lf 1892551)) (lf 3490121))) (node (node (node (lf 84122371432583) (lf 918813493921341456) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288719405) (lf 9372062994310682837068) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 945832894810177548) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 1126015363751706706) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 5829873768000938803216) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 88520215658510) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 945838390622994452) (lf 118211661586583) (lf 118211661586583)) (lf 1056895)) (node (node (lf 10478164998020239958036) (lf 9298077833243826683932) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12819226783) (lf 1157533966891794468) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 7305658333195195957270) (lf 14967070927) (lf 14967070927)) (lf 3162407)) (node (node (lf 26940786663433) (lf 9371864818334892130348) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 882780298318872584) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 9224254832549881741348) (lf 132506789159081) (lf 132506789159081)) (lf 3342675))) (node (node (node (lf 7379454313395251101828) (lf 981871586225446942) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174686381) (lf 9298276025712291807322) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 7231799294908138962958) (lf 1728595) (lf 1728595)) (lf 1144050110474928310)) (node (node (lf 7674638256168252833928) (lf 9372026932528314974224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 1125988427059118094) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1044925280483049492) (lf 14564384969) (lf 14564384969)) (lf 3318163)) (node (node (lf 999903581619609750) (lf 8855274911780210950174) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 2105533) (lf 1098969579348983846) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 108862791794726) (lf 1827033) (lf 1827033)) (lf 3506479)) (node (node (lf 128104984289445) (lf 7896125297933001785398) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 6125057697579801018376) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 9002893904764476096550) (lf 62129722466349) (lf 62129722466349)) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3211639) (lf 1597575) (lf 1597575)) (node (lf 11068532865974057410572) (lf 9371909862027747311674) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1486246157188972554) (lf 7748272099076415275020) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 13577380161131920359472) (lf 9224471006431507546150) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 112711552835717) (lf 981886979388424227) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593222676) (lf 1157516372826439688) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 9002749776382260445198) (lf 64327135043605) (lf 64327135043605)) (lf 68727732002907)) (node (node (lf 118207768879251) (lf 9371765728147973521432) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107741) (lf 1157533965952270358) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 1044943972181000212) (lf 1810525) (lf 1810525)) (lf 3457297)) (node (node (lf 95119098552453) (lf 9371765736944066543656) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111478853765) (lf 1157552661676752978) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 127557442535506) (lf 16443580645) (lf 16443580645)) (lf 3227973))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 11879702671) (lf 9150548940839411433544) (lf 11879702671) (lf 11879702671)) (node (lf 6375989319) (lf 7748371178268217606156) (lf 6375989319) (lf 6375989319)) (node (lf 136905641205941) (lf 1126007667170312260) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 113809185431687) (lf 981902372551442467) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819292327) (lf 17248124940) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003847) (lf 9076743918260092289038) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792886373586534460)) (node (node (lf 84628054252200188107210772) (lf 7600770212876601507868) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309023) (lf 17248698450) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 107762206408726) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 96218610196615) (lf 9150566937645734903848) (lf 96218610196615) (lf 96218610196615)) (node (lf 118211393167559) (lf 639585915219591176) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 7305658340891777351716) (lf 15503777959) (lf 15503777959)) (lf 3244363))) (node (node (node (lf 110512261111943) (lf 918841536568459288) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288703017) (lf 9372062995410194464846) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 9529622542) (lf 5436416017) (lf 5436416017)) (lf 69826975031351)) (node (node (lf 26939175854089) (lf 8855148803294062952464) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639529) (lf 10805690382) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 13153894420) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105599)) (node (node (lf 120958896832669) (lf 6715371534432717832222) (lf 120958896832669) (lf 120958896832669)) (node (lf 516129) (lf 90170758889508) (lf 516129) (lf 516129)) (node (lf 17114587351) (lf 7748515298953851863062) (lf 17114587351) (lf 17114587351)) (lf 3326247)) (node (node (lf 89464347826477860678582308) (lf 9372080992216517935150) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 99135754527527676485877768) (lf 675614718144200712) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150634525732254580904) (lf 945846088949710884) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408225))) (node (node (node (lf 1006739467) (lf 918826688060915747) (lf 1006739467) (lf 1006739467)) (node (lf 12550856885) (lf 9372081028500401651824) (lf 12550856885) (lf 12550856885)) (node (lf 185823505596499) (lf 9076473702282449567758) (lf 185823505596499) (lf 185823505596499)) (lf 113643749955258445950812216)) (node (node (lf 29139004497941) (lf 7379400274593406222360) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548475) (lf 91270269943828) (lf 1548475) (lf 1548475)) (node (lf 16711885013) (lf 882796790993436692) (lf 16711885013) (lf 16711885013)) (lf 3449251)) (node (node (lf 270367) (lf 9371864810638310735902) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 1157562554328760358) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 134151559610406) (lf 1810649) (lf 1810649)) (lf 3408183)) (node (node (lf 6789194545579406164104) (lf 9371900852629469298742) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262138234951729288) (lf 8560027915313891016712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429788191944845393964) (lf 8560181054193896308774) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3195245)))) (node (node (node (node (lf 11074084997) (lf 3342711) (lf 11074084997) (lf 11074084997)) (node (lf 12684992677) (lf 9372026955618059157562) (lf 12684992677) (lf 12684992677)) (node (lf 5167947789) (lf 82472767504396) (lf 5167947789) (lf 5167947789)) (node (lf 1153054011328954544) (lf 891820485607211076) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 918828891648401540) (lf 963882476215304227) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16443220149) (lf 1157533965012746248) (lf 16443220149) (lf 16443220149)) (node (lf 121510330785989) (lf 8560036925811680657422) (lf 121510330785989) (lf 121510330785989)) (lf 13946306041455445884986)) (node (node (lf 118207768879239) (lf 9371846792941266337816) (lf 118207768879239) (lf 118207768879239)) (node (lf 16980091067) (lf 1157560354231730198) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 1044950569250865172) (lf 6241820701) (lf 6241820701)) (lf 3277077)) (node (node (lf 125906229502117) (lf 7600959370658021179432) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 141302814310504) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 137453047332946) (lf 16443547813) (lf 16443547813)) (lf 3162439))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745419407) (lf 9372062992111659581512) (lf 11745419407) (lf 11745419407)) (node (lf 14027448519) (lf 8560036924712169029644) (lf 14027448519) (lf 14027448519)) (node (lf 139104664330421) (lf 9002956972751445442630) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113810124955783) (lf 1144034160575987747) (lf 113810124955783) (lf 113810124955783)) (node (lf 16577388695) (lf 1157533965281181708) (lf 16577388695) (lf 16577388695)) (node (lf 65426780905495) (lf 1125977980356362254) (lf 65426780905495) (lf 65426780905495)) (lf 1153060609204125884)) (node (node (lf 119307280507017) (lf 6641584557038233780252) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341855) (lf 2105452) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 10067214358) (lf 6376087631) (lf 6376087631)) (lf 3408159)) (node (node (lf 1035923583082487942) (lf 9372062974519473537064) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393151111) (lf 7748272096877392019464) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129453998121) (lf 9002758795676143108132) (lf 62129453998121) (lf 62129453998121)) (lf 3457357))) (node (node (node (lf 110511187370117) (lf 981870486713819164) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583703081) (lf 9150566962934502342742) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 945833992576466958) (lf 16174948559) (lf 16174948559)) (lf 1684415537855774774)) (node (node (lf 82209907429036952849055752) (lf 9371765723749927010320) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 882794047180668942) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061472918) (lf 884756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162371)) (node (node (lf 52228882882575) (lf 8855220868584682405918) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564861) (lf 1125990077601628196) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 108862657576996) (lf 17114587295) (lf 17114587295)) (lf 3506473)) (node (node (lf 97318121824421) (lf 9298113875234985246772) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 107761266884616) (lf 128106595147973) (lf 128106595147973)) (node (lf 893035) (lf 1044925280752042020) (lf 893035) (lf 893035)) (lf 3539297))) (node (node (node (lf 24740957921293) (lf 981879282806915107) (lf 24740957921293) (lf 24740957921293)) (node (lf 102266796671122) (lf 141302814277665) (lf 102266796671122) (lf 102266796671122)) (node (lf 981902380739748034) (lf 107761669537806) (lf 981902380739748034) (lf 981902380739748034)) (lf 136905775456473)) (node (node (lf 1243039678521868309) (lf 7379409281792660979736) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16845889723) (lf 141301337702420) (lf 16845889723) (lf 16845889723)) (node (lf 16711884953) (lf 91266713174036) (lf 16711884953) (lf 16711884953)) (lf 3383707)) (node (node (lf 1319071) (lf 8855419026968287068190) (lf 1319071) (lf 1319071)) (node (lf 1614019) (lf 1157540566109143108) (lf 1614019) (lf 1614019)) (node (lf 1777873) (lf 115461874925636) (lf 1777873) (lf 1777873)) (lf 3391803)) (node (node (lf 8560118009301034123400) (lf 9298122883533751631926) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7181295693) (lf 7748380183268449107976) (lf 7181295693) (lf 7181295693)) (node (lf 17114652879) (lf 9224263840848648126502) (lf 17114652879) (lf 17114652879)) (lf 3285391)))) (node (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 8043699260418551283784) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 108861046964236) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528305913909) (lf 9002956971651933814852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1171471) (lf 1117004865827602467) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 88519813726216) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 882783599538503694) (lf 990910679573217476) (lf 990910679573217476)) (lf 140204578660539)) (node (node (lf 6715326495144419672198) (lf 9371864807339775852568) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12684992669) (lf 11006910500) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 127550597431316) (lf 14832853205) (lf 14832853205)) (lf 3326231)) (node (node (lf 1026919682362613892) (lf 9371846801737359360040) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412670170696942895236) (lf 1157562558757945448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 137454523727976) (lf 16577798375) (lf 16577798375)) (lf 3293511))) (node (node (node (lf 1188972293469110281) (lf 684626310546522128) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1433743) (lf 8855419052257054507084) (lf 1433743) (lf 1433743)) (node (lf 14966972559) (lf 9224119711366920847372) (lf 14966972559) (lf 14966972559)) (node (lf 1135043461982617780) (lf 9224480031222948347974) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 927828394321764486) (lf 1144052852273938467) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825655861) (lf 141296640294924) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 738672804676943892) (lf 122609976631495) (lf 122609976631495)) (lf 17114816735)) (node (node (lf 7969822190145161576584) (lf 9297969746852769595420) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325179) (lf 17248993398) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 6125057705276382412822) (lf 8523604047) (lf 8523604047)) (lf 3227941)) (node (node (lf 26940786663461) (lf 7527109346167288709164) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486466157489704943750) (lf 675614712372822024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361843598065704) (lf 7748515306650433257508) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195219))) (node (node (node (lf 110512261177481) (lf 878304192522305566) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702673) (lf 9372026971011221946454) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 1107963581577723918) (lf 14027432081) (lf 14027432081)) (lf 1144050661371723990)) (node (node (lf 97316510998665) (lf 9298059812248247402512) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622837) (lf 88520216379406) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 747687700647411732) (lf 8120901705) (lf 8120901705)) (lf 3227907)) (node (node (lf 10551960982613844549646) (lf 9297978755151535980574) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105535) (lf 1157533967026012198) (lf 2105535) (lf 2105535)) (node (lf 729169) (lf 134151425392676) (lf 729169) (lf 729169)) (lf 3359023)) (node (node (lf 101716168335497) (lf 9297996782744185028662) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906183) (lf 9127690248) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478765) (lf 1125990074984267812) (lf 68726792478765) (lf 68726792478765)) (lf 3260771))) (node (node (node (lf 9887797121270329483274) (lf 918829986595848227) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12483739794) (lf 1157502079175065608) (lf 12483739794) (lf 12483739794)) (node (lf 1744981) (lf 9530343438) (lf 1744981) (lf 1744981)) (lf 9445854497302812360888)) (node (node (lf 30238650343447) (lf 9297870665461944008728) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 17247862804) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 891820483057057812) (lf 138003542139091) (lf 138003542139091)) (lf 3326217)) (node (node (lf 303139) (lf 9372026940224896368670) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 1157560357318737988) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 135253084520516) (lf 1712289) (lf 1712289)) (lf 3408193)) (node (node (lf 12483674284) (lf 9372026953419035902006) (lf 12483674284) (lf 12483674284)) (node (lf 7181279243) (lf 9076545756577952743432) (lf 7181279243) (lf 7181279243)) (node (lf 139654084739278) (lf 9076743931454231822374) (lf 139654084739278) (lf 139654084739278)) (lf 3457393))))) (node (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 9371864826031473524794) (lf 59926403915789) (lf 59926403915789)) (node (lf 1486246157188972620) (lf 1044909887589253128) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 1974385) (lf 1098969576329019430) (lf 1974385) (lf 1974385))) (node (node (lf 112711552868493) (lf 1135006070465789987) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716799950966136868) (lf 10805641224) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327672045637) (lf 7305649321597894688782) (lf 64327672045637) (lf 64327672045637)) (lf 69827377979499)) (node (node (lf 1252047979033067543) (lf 7379472332187444281368) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107765) (lf 1157515274254319638) (lf 8389107765) (lf 8389107765)) (node (lf 137453853442267) (lf 1107993268392067092) (lf 137453853442267) (lf 137453853442267)) (lf 3326223)) (node (node (lf 1315079681179164706) (lf 7896026211044618059816) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 117111747322053) (lf 1157559257941311558) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 134153707094086) (lf 1876163) (lf 1876163)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 1360113478899384334) (lf 9150539933640156676168) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 120960037978252) (lf 135249326424076) (lf 120960037978252) (lf 120960037978252)) (node (lf 1675407238955171892) (lf 9076843027138708570180) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 43433863667727) (lf 963886874261880867) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639127) (lf 141296639574028) (lf 12416639127) (lf 12416639127)) (node (lf 1761367) (lf 9076689875064563744782) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 7896026205551422750854) (lf 6641539521041959993372) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228341791) (lf 13288874054) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 1108019656671526932) (lf 16980353237) (lf 16980353237)) (lf 3522841)) (node (node (lf 1324087979945549858) (lf 8855401018067335692328) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 179225630408775) (lf 1157560360539963508) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892519) (lf 137455329034356) (lf 1892519) (lf 1892519)) (lf 3539273))) (node (node (node (lf 92918464454791) (lf 927820693310300176) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288719401) (lf 9372081008709192351820) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 9224317869750525509644) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511255) (lf 9224471030620763357266) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9346855575561) (lf 7379400270195359711248) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 141296773791758) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 1107967979624251412) (lf 135804116164759) (lf 135804116164759)) (lf 1056893)) (node (node (lf 10478164998020239958028) (lf 9371864809538799108124) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17114325167) (lf 945846092506480676) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 7748380190965030502422) (lf 17114587355) (lf 17114587355)) (lf 3211559)) (node (node (lf 57727112241161) (lf 9372026947921477763116) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 891787497707831304) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063176) (lf 7748524313849688014884) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391829))) (node (node (node (lf 7379454317793297612932) (lf 981891931754414110) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653521) (lf 9372063002007264231514) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846528083) (lf 8559964868217642598414) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2039929)) (node (node (lf 1237139) (lf 9372080975723843518480) (lf 1237139) (lf 1237139)) (node (lf 172627486801979) (lf 1157562552718147598) (lf 172627486801979) (lf 172627486801979)) (node (lf 16711885015) (lf 90167201529876) (lf 16711885015) (lf 16711885015)) (lf 3326211)) (node (node (lf 999903581619609742) (lf 9297996769550045495326) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1515697) (lf 1157559255793827878) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 115459861659686) (lf 1827025) (lf 1827025)) (lf 3391797)) (node (node (lf 101716168319113) (lf 9371864823832450269238) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769540) (lf 7231862342004387381256) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792233005) (lf 9076680881059448520742) (lf 68726792233005) (lf 68726792233005)) (lf 3309929)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 8855419042361449857082) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 9395404812) (lf 1679437) (lf 1679437)) (node (lf 111225898279994892218925104) (lf 9224480013630762303526) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 112711552966797) (lf 954873085252239432) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622757) (lf 882794046778015752) (lf 12416622757) (lf 12416622757)) (node (lf 102762974726248130400518164) (lf 9076536752677232869390) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 68727731871803)) (node (node (lf 100615985504407) (lf 7379535382582227583000) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107381) (lf 1157540563022135318) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 1098987168514752532) (lf 6241869901) (lf 6241869901)) (lf 3490065)) (node (node (lf 125905692598437) (lf 8043618178033072422952) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 141301337915474) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 14093746258) (lf 15638241477) (lf 15638241477)) (lf 3260741))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 1450159) (lf 9298122893429356281928) (lf 1450159) (lf 1450159)) (node (lf 5302181903) (lf 8560027917512914272268) (lf 5302181903) (lf 5302181903)) (node (lf 136905641074869) (lf 9076897070334237114436) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 96217938927759) (lf 1080983764853276707) (lf 96217938927759) (lf 96217938927759)) (node (lf 16577454263) (lf 738678858970333196) (lf 16577454263) (lf 16577454263)) (node (lf 47834326425623) (lf 9224317870850037137422) (lf 47834326425623) (lf 47834326425623)) (lf 1153060609606975676)) (node (node (lf 84628054252200188107210760) (lf 7822131141761518780444) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341879) (lf 15570575464) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 108861718052886) (lf 16980353181) (lf 16980353181)) (lf 3473693)) (node (node (lf 127004935774343) (lf 9298140890235679752232) (lf 127004935774343) (lf 127004935774343)) (node (lf 113812943986823) (lf 78074452492296) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 7748380198661611896868) (lf 1908841) (lf 1908841)) (lf 3293515))) (node (node (node (lf 92918464454789) (lf 981868287690563608) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288702993) (lf 9372081009808703979598) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 738668406630416398) (lf 7583965201) (lf 7583965201)) (lf 1684415537923154006)) (node (node (lf 82208726765350394861289480) (lf 9297870661063897497616) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639513) (lf 17248141326) (lf 8120639513) (lf 8120639513)) (node (lf 8191327264458147414166) (lf 13288128532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105597)) (node (node (lf 990895282853224588) (lf 7895963155152276619294) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 499761) (lf 1098968479837356068) (lf 499761) (lf 499761)) (node (lf 14967038111) (lf 9224263832052555104278) (lf 14967038111) (lf 14967038111)) (lf 3375401)) (node (node (lf 89464347790445215167578120) (lf 7822239241346715402292) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 99135754527527676485861384) (lf 9002686722688942260232) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579047833768) (lf 9002956954059747770404) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440993))) (node (node (node (lf 106507) (lf 981877083783626787) (lf 106507) (lf 106507)) (node (lf 12282405011) (lf 9372081032898448162936) (lf 12282405011) (lf 12282405011)) (node (lf 120410953392339) (lf 9224047654872394416142) (lf 120410953392339) (lf 120410953392339)) (lf 113643749955258445145505848)) (node (node (lf 46731190542357) (lf 7526974227183351070744) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845873339) (lf 141298384551956) (lf 16845873339) (lf 16845873339)) (node (lf 14564368537) (lf 891803990382395412) (lf 14564368537) (lf 14564368537)) (lf 3482023)) (node (node (lf 270365) (lf 8855364983772758523934) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 891820489163980868) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 135251071254566) (lf 1810641) (lf 1810641)) (lf 3424567)) (node (node (lf 8560118009301034123428) (lf 8043744286519220420662) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769480) (lf 738665112927502344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114734799) (lf 891803992932794406) (lf 17114734799) (lf 17114734799)) (lf 3244397)))) (node (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 11611185293) (lf 9298276008120105762874) (lf 11611185293) (lf 11611185293)) (node (lf 7315496973) (lf 90169349013516) (lf 7315496973) (lf 7315496973)) (node (lf 2007157) (lf 9002902928456405270596) (lf 2007157) (lf 2007157))) (node (node (lf 918828892453732493) (lf 981896874993221667) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443154597) (lf 945844441561317384) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206611) (lf 747675610717143054) (lf 134705007206611) (lf 134705007206611)) (lf 13946297033705294348346)) (node (node (lf 118209782161559) (lf 7822338305145354944536) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 1157562553255018518) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 115455969345556) (lf 8389369933) (lf 8389369933)) (lf 3326229)) (node (node (lf 810742502202318980) (lf 7822320299542938452008) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8412670172896167502018) (lf 1099005863232700520) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 15570141288) (lf 15369543845) (lf 15369543845)) (lf 3211591))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433767) (lf 9372081006510169096264) (lf 1433767) (lf 1433767)) (node (lf 14027448463) (lf 747674511205515276) (lf 14027448463) (lf 14027448463)) (node (lf 134705544077493) (lf 9076743949046417866822) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 113811198697607) (lf 1135039055815114787) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015642742935) (lf 945844441829752844) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 9076897040647423164430) (lf 119311441748167) (lf 119311441748167)) (lf 2089087)) (node (node (lf 828750302635278472) (lf 7379454319987958022172) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325111) (lf 16375881844) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 134150485868566) (lf 6376087583) (lf 6376087583)) (lf 3490079)) (node (node (lf 1035927981128999046) (lf 9372080988917983051816) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486466157489772093634) (lf 639585921125171208) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500509225) (lf 9076545771971115532324) (lf 66527500509225) (lf 66527500509225)) (lf 3490125))) (node (node (node (lf 110512261111941) (lf 1134992876326117404) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583703057) (lf 9298140915524447191126) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 1044913185855012878) (lf 14027448465) (lf 14027448465)) (lf 140204444672183)) (node (node (lf 79724190736521) (lf 7527172381168909221904) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 1157532865903755278) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 16375513108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075)) (node (node (lf 52231030431767) (lf 9297942726354516951070) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564857) (lf 1157562554194542628) (lf 1564857) (lf 1564857)) (node (lf 778329) (lf 115459727441956) (lf 778329) (lf 778329)) (lf 3522857)) (node (node (lf 101716168335525) (lf 9372026952319524274228) (lf 101716168335525) (lf 101716168335525)) (node (lf 110514274869385) (lf 108860778528776) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007723) (lf 9076843009546522525732) (lf 1007723) (lf 1007723)) (lf 3162467))) (node (node (node (lf 42333143965709) (lf 1080958476085461027) (lf 42333143965709) (lf 42333143965709)) (node (lf 12483739828) (lf 17247862817) (lf 12483739828) (lf 12483739828)) (node (lf 963886882651390098) (lf 108861181181966) (lf 963886882651390098) (lf 963886882651390098)) (lf 136905641238745)) (node (node (lf 1243039680132481045) (lf 7822131139562495524888) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16845889723) (lf 127554154201108) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 1098969576328445972) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 1319069) (lf 9298140884738121613342) (lf 1319069) (lf 1319069)) (node (lf 1630403) (lf 1157552660737228868) (lf 1630403) (lf 1630403)) (node (lf 2105561) (lf 127556503011396) (lf 2105561) (lf 2105561)) (lf 3506491)) (node (node (lf 8560118009301034107016) (lf 9371909859828724056118) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302231051) (lf 8560036922513145774088) (lf 5302231051) (lf 5302231051)) (node (lf 17114652847) (lf 8560235097389424853030) (lf 17114652847) (lf 17114652847)) (lf 3375473)))) (node (node (node (node (lf 9597689991) (lf 3473785) (lf 9597689991) (lf 9597689991)) (node (lf 846773498580074636) (lf 9371864833728054919240) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120960239378628) (lf 115458116829196) (lf 120960239378628) (lf 120960239378628)) (node (lf 68727329169461) (lf 9076743947946906239044) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 17043571204107) (lf 1135019264605519907) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633159703) (lf 141296371859464) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716114) (lf 9224254820455253835790) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 139654890217690)) (node (node (lf 7895918115861830975622) (lf 7896161310237346398232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091053) (lf 17248321572) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 1099005860212703252) (lf 14832853197) (lf 14832853197)) (lf 3408153)) (node (node (lf 1026919682631049348) (lf 9371864816135868874792) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172895966150788) (lf 134151224066156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 16375513196) (lf 15638257863) (lf 15638257863)) (lf 3342663))) (node (node (node (lf 1188989885655154697) (lf 711647908310794256) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12819226791) (lf 9298140910026889052236) (lf 12819226791) (lf 12819226791)) (node (lf 999913480378695822) (lf 7305793435686459179020) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1117027413064843444) (lf 1044950569519480914) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 927837190414786694) (lf 1144052856904466556) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3825655849) (lf 1098966829160628236) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068499) (lf 747680004065902612) (lf 135804653068499) (lf 135804653068499)) (lf 17114783967)) (node (node (lf 972878685320454280) (lf 7379517370382741323804) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292335) (lf 16778535034) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 7231862349700968775702) (lf 6375989279) (lf 6375989279)) (lf 3260709)) (node (node (lf 31338833174565) (lf 7527172396562072010796) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 9126969352) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 8560172045895129923620) (lf 128108608430249) (lf 128108608430249)) (lf 3227987))) (node (node (node (lf 110512261243017) (lf 918821190502735902) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686383) (lf 9372062999808240975958) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 1125977980355641358) (lf 16174948553) (lf 16174948553)) (lf 1144050661371723958)) (node (node (lf 6493974569610265067656) (lf 9298077826646756917264) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416524441) (lf 141296774512654) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 882795691481792532) (lf 5973286937) (lf 5973286937)) (lf 3252619)) (node (node (lf 86441664369572614550765582) (lf 9371765731446508404766) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 1044926383820439590) (lf 1548473) (lf 1548473)) (node (lf 663585) (lf 135250937036836) (lf 663585) (lf 663585)) (lf 3408175)) (node (node (lf 128105521160359) (lf 8855337975369133785142) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 134149546344456) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930564993069) (lf 7305793449980110340134) (lf 59930564993069) (lf 59930564993069)) (lf 3309923))) (node (node (node (lf 86321394720901) (lf 927837185984806947) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 725157614459142152) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 134149948997646) (lf 64327135158341) (lf 64327135158341)) (lf 9445854497302812229816)) (node (node (lf 47830836387863) (lf 6641584554839210524696) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 141303619682324) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356819) (lf 945863679390810132) (lf 138003676356819) (lf 138003676356819)) (lf 3244301)) (node (node (lf 319523) (lf 9298275992726942973982) (lf 319523) (lf 319523)) (node (lf 1459212463857270853) (lf 1157562556342026308) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9445732885817342951584) (lf 137452107808836) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440961)) (node (node (lf 1425580) (lf 9372062982216054931510) (lf 1425580) (lf 1425580)) (node (lf 7181393999) (lf 9224119709167897591816) (lf 7181393999) (lf 7181393999)) (node (lf 139654084739246) (lf 1044926380263669798) (lf 139654084739246) (lf 139654084739246)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p29721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16cc4c6820d153e0fc40fb85e30bc2165c4dd89e703160e1c4e886430c362a82106c6cd0da627f436889ff0c1216cc4c686cf14021b0c7a3805f00ba243446a8171089e08344f385e10ea601cc06a870f0de2200430547538d9a1b4c4fe86cf1402178455e80771e85083636686d313fa1b444ff86090b66263402e88d500be24347a68f470af615c41068429070e0e243a98f2f137601d47a1cf2112813cbe36686d313fa1b444ff85b3131a1b3c1b78365043e3cbc0c586428ea71b3c3668a010da227fc4f686190da627f41b78365157a2b042f186431376062c10f420d8d9a1b4c4fe844f0da227fc27081710d9e280403980d50e121c2c38686eb0dda1bbc3ac87210f021f4409781571282023c4dd85e3061608320abc0fb0d9e1b3450086c30ad20dc41ae851b061a15841a9815702ca257a304c6cd0da627f43678a010af615c430485e30bc226ec4f38f550ea63d0c2148073010e023c46a894102e6095c28d830d1e7e1c247abc6eb0e56051a7aac6cd0da227fc2bb837106d60b3c7a68f348ea71b3436889ff13da1b3c50086190ea62a6c5508f4b8b1a18e23a9c6cd0da227fc4f684db0d9e280430c86c30ce2207c377875310361bb438586d313fa18242f089e70bc626ec2bd857106de0d947a38f3f0852087c1c483e503022e640e986430316263279fc073010e23540b98f3e8c131b3436889ff0da627f43678a010d862a7c7a386090ff61bb440d8f4d1e9627b430c84db0ce13d2e36686d113fe2a7c7a68b9507be0f945bc8b85077e11f47a584d91ea70ea47a8c3831e9f39b43ca4f4d859a0b3c4c6805f12193d2e54f8b9507ca1b3436989fd1e8e18243fd86ed10361b444ff86c30aee15c43388f498c2e1292304c6cd0da627f436186089e8f095412b898d00ba23527a2c57706e20dac09f4f438d9a1b4c4fe86cf14020e1c4f385e1153e0f945ca4f4184ae3cfe22780d49e7b0c1c3564f3b9282023c0a74f39861a146c33886ad103220bc4164f379e66235401a8f35827e2432799c57b06e20dbc04380e49e631d043c8c7c90f213cb679689d09e5f1b3c3668a010da227fc4f6861916713cb60c5829a9e570e1c31c49e9960219a457c453f93d214fc4af4f2987023c9e2c187891e4b20943eb4f238aee0dc41b5813b004204fa790c57106e20d940a74f1f80e210223e0c5951ce91b8600187c10fea1b8278ec5a30bf93c6e36786cd0d413c662d283bc9d6715ec2bb801b00260fc237bc8250ded1d363a68eb307513c5e14281889e0709840c58f029e2b09840c581ec8a671b2426c85330ac13c4e26c86c905860cac32583530cde3be43bf43bd86ee0ef2786c4591e193c4636685fe906b0d742b481668f97158476688350f950c6618c8f0f82ee0532786c38707d11856369845f0c293c2e0d681ec9e1315a42b583729e0f1b4c30a4f058efa0d4a781c1ed03ee16840dc4f0186ea0e7277fc18b03ed3bf61bb83af00213bee37987d49df31bb440d4ef78ac21cac41787cc8f6f20bc3ac475b8a2e179c107841b0eb61f4c3db4835906e20d238cc8270e313bd641787669de707d401883ee9de313c43404eef8b1e0e72776c2f5055a09f25abc261062e062c558cab1155e0dca5aacb5516ae0dca775c1791db615dc1b94ee982920a343968769903a1da2773c31704c20dca772c597083d04de0bc813682c305d40b04aed95da2bbc1b94ee38a561ad2770c17502f223ca76fc5a70b153b760bc84f302793b6e0bc813c9db305d419d81609daf1eb43df4ed58b4a162a769c5a30b151c164078704895712ac25485609da31aec2d186648ee720dc3b94ecf85f2080a1dbc377076d1ae6362853d0d713b3636286b89d9720bc3fc4829901e20a2764c21701213b1e2ca858a8fd720943f54ec59d1a0692761c7d90b053b062d186628e371fd438d4ebf8ae215a407585049d7b15ec2b880210022005c00984289d770dbc1b2801d0036087a75cc6cf0d9a3a5a3cec7c90f393ade73e87449d531b4c3688ea88dd31ba43a64eb58e9a0eac759c6e90f3d3ac636d879707551c0e41387029d3b10bc74e4eaf82fe1b4c36885c70b920efc0dd83a7034a1e743e4874a9d5b1b840014eab802e00424fdc6d30da216d42db89fa9d5316d42db8a5a9d4f03a40084ea5895a3a8e1d58ea188da3a7e3cb88270f793a762ea8e588f5b203c3d64e9b870a3a663c486d70dab1b5400147438dd21d0a74bc2f90d413a5673687ba8e2720943894e93804200423e1c7c90f851f762c1846b0fba3a463fa87c09d1f0f542e34e8d8b061d1c41387d89d17070c0d34e8980360042743c0f115fd3a162c286d30da215ec2bb859f07d21742741c5770ae200742524e81893218e273fc7dd0b0539f641287389cf7175436f4e579cae1eb273cc04901c539de06b801f017d2936326864b149939d636886cf052e18ea72cce5908191ebe3e487ae8dbf102c3d686df0dbb1b740014e599cb21eb2739c3ab1ce3396c3d54e6f8f5239b641287889cd71b443668e6989861972733c0eb04f91b962c187df0dc71b9437180029ccb000c39c88250da9398e00f80109cc30eac72fc7970db61b6636c80029cbb1f6472dc8270f2d396636f87db8fb6160a72bc80f0fb5395641387469ca71b4c36682370bfd39460bf81a89c9f0acc2d5865e9c9b112c12a85b50c19) (ReplayFast.packedGroup 6 0x23840d281a704ae0e047898b7b07520f545c349fd8d9a1b3c5238b950f822e643548eb9173927b6793838493cf1f5c2c149e389b219c24e8c5831cae10224ddc8e1006a23524c6c6d10d9a29143678a4706d60d9430b861b12bf0a6c4e949418e5620bc38f490d8dde1ff246ac13f1239222e1b583650c2e0a6a418c02901c51fe6503868f14811f461b5836505351e861b783650022064c321c013043d17460a082050bc601d404d8abc8b9f1b4c3688b9916a207ac28bc5d10b0a173a1a7ca9515220f1454d43198ce20f3c40f87ff0f4508361b7836b03de07d40abc0151cc5023e36986d10d9e1b3436185770ae228044fe89ff041a278c22584dd0b620d3c18c808f137609442f1860f0ff61bb43d0851702ae0f3a28bc64300e61b3428b890d041a278c2bd837106de00cc01b80e511a9190e36686d313fa08344f1844b0da227fc2d886cf1402023c4dd85e30d86094430787f90dd61d6418c8ba10c362744185836b06ca083c0c0829a811f1b3418c86d313fa1b444ff820d13c616c43678a0106d60d94321861b13a2023c4f385e1172a0a6c36986d1032a062c2e8415786f61292047c6cd0da227fc28b890d059e05c410689e309ba1b4c4fe844b1062222c04780871282235412b8f3f0e161c3437686ef0e421e043e88157025d222e41886cd0da227fc3678a010c86186c4e88517121a0b3c36989fd041a278c2d884dd089615ec2b8836f06ca10a410f837b0302062c1e7898d0f4e09540e986f30ead190e36686d113fe145c48682cf06321b4c4fe820d13c616c426e844b0d9e2804361857b0ae22e8433885e1103e279c37787a310620f3c321837b085120c63668517121a08344f18033006e3ccc46a45178d9a0c6428b834f111615dc2b8837106d6129424f813b1e463aec753451786320d3c36686d313fa1b444ff820d13c616c43678a010aee15c41b8836b06ca26ec2f18b951742186c4e884a5053604fc2c7801703d6066a18cc6cd0da627f436889ff041a278c2d8844b0d9e280436185710c2e145c2c6863b106226ec12885e30616183c3fc86eb105a1ab428d8319128120c628b858d0da21b3c369820d0b8e18ec2d085d10c2e1b34445836f06d60d9478a818b0066087c00986430f6a2432321c0730d9a1b4c4fe86d113fe08344f185b109ba112c36182cf0ce2206c376864302e21c2c4a0808311aa095c06a464380e61b3436989fd0da227fc10689e30b6213743678a010d863ce432185e111aa021c4f347b58aee0dc41b5813b1e461ece07380108ea704ec29fc0e71d79145e36686d313fa1b444ff820d13c6144e2d88b30869f1b3436989fd0da227fc10689e30b621b3c500888b13da18641a785131d762ce44dd8f430bc62e52289c39d1dde164c5cc434f8d9e1b3450086d113fe27b430c86d313fa08344f185b10af615c41b58365069e279c21480730a263d0c5d085e31376021c04788d512823cbc16682c91e5a2632289c5710af61b343678a010da627f410689e3069e279c21480730da227fc2d8888b0aee0dc41b7836b172a178c4dd8087011a023c46a89411e5e0b3416782c9131a24344e8818b03ee012c00880e702750d3e2f0837d16f1083636686d113fe1b4c4fe86cf140215ec2bb820d0066144c4f385e1069e27b430c8ba108363d2c1f8441b8da21b3c2c98638869f15ec10680330aee14fc1f785af1e6e0dec36686d313fa144c4f384470d9e28042f085170da227fc361836b06ca1d4c039841b0f661ed437586ef0ff220c4307834f04a2095435689bb131a185c30d8f2c8a7f3cdc1c6837b0d9a1b4c4fe86cf1402144c4f385e114ee111c28b820d00661b444ff86c306de0dac1ea895f172a16cc4c681f703ea16b40dc875300e6106c79a87b30dd61f342b0853f1e8f085c04a453f8d9a15ec1b8836f01c602c4057853e8ea71b3428989e7041a00cc2bd837106de03943a988d49e6f083401985770af60fa44af86cd0da627f43678a010a26279c2f0857106e20dac57e813f093a24340958b1301d227de262812292bf1b3436989fd0d9e280428989e70bc20834019856906e20dbc1b5836506ba00ac01783b102d23bac58989f712be03fc4864513841a00cc36986d10af615dc2b885131e6e0e1c1f88e850b9216342524f378d9a1b4c4fe8513131a083401986cf140215dc1b8836b1e8e178c79b89ba9e8f1b3c3668a010da227fc4f686190da627f4289898d0b662e545d08f438b1a3d1a289c20d00661b342bd85770ae20dc41b583650a263d0c2d783f1070e27b457e813f121a03bc0a689409e8f1b4436786389e87144c5ca85c30b7e1b34445858a9e770e1c2524513841a00cc36686d313fa1b3c500857b0aee15c42f18f5513763ccc46a851308520fc4039808f0b5e250479789ed1e6a3d243214f35841a00cc36686d113fe15dc1b8836b09c23cd2321c6cf0d9a2804186851b02e61b444ff86c30c853cbe36786cd14020c3428d81730da227fc361861909b6190e3388f571031144e36686d313fa1b3c50085e313763d5410680330da227fc36185770ae20dc41b5836506f60e1c4f6861909b6144c32185af0ce2206437587c7091e04fc48680ef1e75190e10680330af615dc1b7836b07de07d401885ad0c1308dc0dc420d8d9a1b444ff86d313fa1b3c500857b0aee0dbc1b586090b5e)) (q (ReplayFast.packedGroup 6 0xd3c5b883c916ed267636986cd133a16c4521499d8da61b344ce8a3296a30dbc1b58efe962716cc5894b398dde1c3254fc8370e6529c6098894102912036413880c948b165431d4789869e0f2c3c4491d970a2e3c2568ba2841f1b4c36786cd041e24745364a438b6e26ca51dc59503390a264db85b1051126762d9899c947300e454d4a1f8d9e1b343688a6f0da629b42bd857707e228dc2d880371535274e3258a5c938b1b4436786cd14de192c530499f8d9e1b342b4835d06e205a44c086d114de1b0c2bd857707ce2b645bb8b83162228dc0aa83c30ac219c477c87ce923b17944e448e18d9a1b4c2bd837106de038c418c0ab015a180a107c6d30d9a083a3c4c3c71705174636986d10a2e1b345358921136628cc2db828980762a6a107c5e10bce271a089c6d30da215ec2bb836f06d607b41f485a10b8d01fe08982890c2e17442d7820f0da21b3452286d314861b0c03f8f23123a1384338881b0dda1fec3c4883111c225b612b88a3889e18323c4c5d105121634369878880ff1744144858d0d9a1b4c367807f11461b4452285770ad20dc41ae8011133e17242cf859d0c7609bc3da80e701d6023c48e8165099e25b451d80fd0c962c524cfc07f041e1b343698a430d9e291c59a85e3138a228c00885d1051216341b2836f0b861b442bd85770ae20dc41b580eb0c7618e40a6826f093a024c1cd83e501c607b411a8f0282271b3403f88a30da2291416682c90586267c4e9808f022626ee137801085130a2410786cd0d9e291c03f88a30da229142bb857106d60d9414d87b5093e274c48e8a39128f186c7434289841e1b343678a4706ca01fc2e885af11461b4452286c30ae20dc41b580eb00223c8c14d891d13a613841678289029a03b44a348318af60dc41b7836b008e20c40f642898c360c1c144898d8ce21d9c417881882271b443668a450aee0dac16782c3123a023c02581131db5257e1f2839a904712743ebc0eb00211bce36986d10b4207842e445c38d9a1b4c52186cf148e0d941b7820f043e27142f18b3480ff174410786cd0d9e291c3698a430da215c41b8836f06ca01fc2e1821f138a178c55e8a9f029e251c03a88e1009e014428b45c380fe17442d7820f0da21b3452286cf148e1b4c52186c30aee0dc41b580730026263454f8a71027e178c48e89c509c20b3c040867111c2208c12b844f01aa1bcc388407f8ba216bc10786d10d9a29143678a470da6290c361857706e20dac1b280330fae04fc48e84e1059e170c470808100fe27144a385e315fa3ce4076861712bd170e366837106d600cc2bb813f123a17441b7820f1376267c0f685a1006e287c2e186cd1146162a3ebc03306de083c36686cf148e1b4c521857b0ae20dc41b2821f01ca27143eb88e0937700cc366857b0aee0dc41b7836b167203944dd4b398da21b3452282cd037600cc2e885af041e1b3c52386d314861b0c2bb837106d60d9400d813f1d0a24742e484e1006a1634470829b010201fc4e989c5128e186c2f18f38962700d454d45d18da21b3452286d3148617444cf8a798b662cc22e8c20f0ba20dbc36686d1148a1b4c521836b03ee29e42898a1e94f30d941b7820f043e004c2b8837100ba1b5e0a680928ba3083c36686d1148a1b3c52386d314860dbc1b589c50bc62e542d885b3143e267c0fb805d00ae23842e88947012a3c82107c6cd0da229143678a470da6290c36b8019041e267c2d98a79138a066c2f18591172929e610b86d691ab39742c1420f8dae01cc0c086cd0da229143678a470da6290c36188d5143e137422585b1041e27140c589d30c360c1c164867110320a1e3758767050d27fe36886cf0c75083e12885e30616083c3078ecb0eb1235636688d500ba27fc47048d58dae006436688a30da229143678a470da6290c2bd85770ae20dc41b7836b11aa185c30d861913a628e40c589c50bc62a7c09f849f15fa2474075812b012a00445898a77804e038a46ac6d7003201cc0c086d10d9a29143678a470aee0dc41b58a07128e026428d830d0316274c1648a7701da235253bc16f1dd1281e1b8857106ca05324ffc0c50dae00647a346d783021b443668a450d9e291c3698a430af615dc2b8837106de0dac1b286d70b5e16c42d98a1f133e27f447089ff02e6281c0c589d3060e053c4a38a7707de07d42d68e5294ef0b24019805f123a13840768131051a3bd438f4a418af615dc1b7836b009a3bca503c6cd0da229143698a430dae16c450f85b3133e27f447086cf148e15c41b88365138a1f5e2f18abd00ea1f5a4ffc6cd0da229143698a430dae16c450f85b3133e27f447086cf148e15c41b883650c36274c0c58191138a17443eb49fd8af60dc41b7805d01c91f5e0a789468f131b443c446d793fa1b342c886d10da615c41b88365029e251c36b87898b36172236dc81f0ce11b5e36686d713a627f43678a470da6290c2bd837106de062c0c881eb138a03942e888e08daf1b443668a450d9e291c30d86d70f822e8236bc7c10d9a1b4c52186cf148e17643688a4505920c1c30d827f13fa16440c088a10d860a1c3b386eb103219c426d84dd1472287c7418583033a16fc3ec86db0f2e1d1c3eb86d70f121b443668a450d9e291c30d8a79060e27f42c888a10da6290c2bd837106de17242e381bb03d6076c1df80e516ce) (ReplayFast.packedGroup 6 0x23a4a3c7d7093d20c64f48afe902f1b443668e4e8f0305c4538476b8d9a1b443698a6b0aee15a458a84d113a51bd636886cf1d011bb640e8720816315ec1b8836f0162038a0d7c6cd0da21b4c5358ebb1242006400d81af0c2e0b3c27086c306de004c1b5878103ee16bc338881b0dda1dfc40b86f50ed616344ff811312fa07440d08831011e03f419682a0835f1b3c36686d314da1b4453585770ae20dac1b281ae822702cc36686d311721ccc008801b00323aec49086cf14da1b4453585770ae20dac1b28113035d1cce2b4837106ba039c0b241138e661f0430b80b30d9a1b443698a6b1d76248416784e10d9e1b0c2bb85710ad20dc41b7836b06ba001c009801b0f0207dc2d7858d0ce218e4089881b093a1bb43bf883113ee0592418c1d10d9a1b443698a6b1d76248416781710d9e29b4361826d035628544e58301064a0d4c124824511ca02044e347818036004c75d86d30da215ec2bb85d11d660fa42cf858d0b911cce3e080b31d761b4c36688b90da21b3c2bb857106de0dac31e863b0b1a164c24e80eb0022004c75981f70ba11c265b38b868ddf252428d80ed0292250409643b18efe0d4a0e8c0b30da61b3445c81d10f661b343698ebb12422c1405988b903a200443678a6d0da229ac2b8837106ca15644eb861b0dde0ec457f46ef9d762c1436686d3124202cc45c81d10022156436886cf0aee15c431e863b0b2603ac24e45598da61b342b4837106ba09bc047816501fa25f20e8c6cd0da63aec49086cf14da1b44535857b0aee15c41b7836b06ca0064009801b03da174475983e90b3e17242c681af894a0a6c528894713ad06b62c785c6819f03ac24f40b38d9a1b4c05988310d9a1b443698a6b0af60dc41b780e30092011c05bc99d0a2e2cc2059c6cd0da63aec49086d10aee15c41b58365131a0744059804d016e07ac2cd85c70b1a163c78940b78d9a1b4c47281d101660134519844d004600cc1b7836b03de060436686d31d7624840b880730d9e29b410b89c70616093c10480d50eb220bc38440b383a21b4c1b7836b016602d40fa81ad035e3c4205ac6d30da21b341b7836b0b36171c2c88f0b0bfd02ce0e8898d0d9a1b4c4728ebb124215c41b8836b06ca29042d78acb013a009c01480b51496111406789cb016625f405b824f138e3c544eb83b181da3c0a05bc6cd0da21b4c5358ebb12420b3c270817100e61b0c1b5835d01a21c2c37786ed065a02da067c6cd0da21b4c5358ebb12420b3c270817100e61b0c1b5835d0492034438586ef0dda0cac05bc81b011e19bc32282b8816b2b2c014809d03a229042d786cd0da63aec49088e5076226343688a6b059e13840b880730d9e29b43618577016a02dc4be89cb0662092437780d1019e1564224812b00fe057c786873314a21bd430c88170ce11bbe36686d10da629ac16784e102e21b3c53686c306d61c2c38686ed0dde206c3c0867106a6186c18589d71e2a271a565c6cd0da63aec49088e503a20ec42bd8a410b7e15a421f86d78da61b342fe43b18016001436986cd0da215a41b8836f06d60d74017802b006205a40fa81ed12fa167c2c883b10b8e297477e80ff1496028c56541d18d9a1b4c472800b000a3aec490817100e626cc01a82530dae17440e886ed0e1603540678445013a292c77e8ee883a3094c01a86cd0da21b4c53582cf09c205c4361857b0aee1c843a8881b025e03ec76583ef0b5e074433781a10c8a3bd2765c00b000a1b4c366856906e20d7477e802b14962a040b480a312f91b5e36686d311ca26cc1298ebb124200d400286d114d60b3c270817100e61b3c53686c30af615dc2b8837106ca007c0108025004601ac76580d50e161bb4390881b025e3bd4322866f0cda16bc30c83e714a20e1c36b4ecb8d9a1b4c2bd8eca9e270a6c25289d701e229424c6c6cd0da6239400580051d7624842bd8569131a3c4c222844d149628cc77e8f2d136600d4542801f087d3cb600286d30d9a002c77e804d14823ba42df80b70bfd263636686d10da629ac75d8921059e13840b886c306de0dac1248253049e272c4d989c7035a26340988a850e4a008401286f115d2208410b8ef503de19142d7866e9e271b3436988e5000a1b445358ebb12420b3c27080730d9e29b42bb857106de0dac77b8033006e00d451989b3148216bc79681ed131a271c04a8f130c2e186479d8a509e271b3c36686d314da0c2c0c086d114d63aec49082cf09c201cc361867110321bac3ac8208931b00cc1b5836f0d9a1b4c01a89b31e5a07b40c08037146629042d786d114d60b3c27086cf14da1b0c7898f1513ae186c4c6828c9e5b1b4c366856906e20d74014802d035a2b1c0b489cb014225f2789c6cf0d9a1b4c536857106e20d941868f03829a252277bc17102620354390881d0e153bd636986cd0aee15a41b5835d09aa0ae452e8101011d0ec636986cd0af60dc41b783b5004a0ec452580e31466239401b80a315013bce2c885c69dd31b34369857b06de0dc407188e51d9715a4222843f14953aee7918ba301ce395c743c6d30d9a22e40084e85906e1daa72bc57706e20dac009813e97470dc41b5857702752e3e0b785371dee051a5c2c8210fa61c925b8c3c516fa12b45ba4b6795420f1c5bd4a398b6a28e20a4c30d0291290e30d8f3c8f130b24338434f8f12))) (q (q (ReplayFast.packedGroup 6 0x1384167810f0aee15c424f80ed13ae0dac1b280eb094a005c14d816f028a051c05988b90af60dc41b783870222239473180e0828b02cc2bd8571028a056e21285c2828b1b3c36686d314da146c18680330196294406689210da229ac27082cf021e15dc2b881450c2e127c07689d706d60d94075829b094a165c00b80b31172103c1cd815b02b22af20adc0b30225051639886f110661b3436986cf14da146c18686c30d5a02cc2b8857b084a01fc089c4171559043e0b7810e81971b3436886d314d61b3c53680b701f60c3428d857706e20dac06584db02de0b3c077810f826225040a241098aee15c41c6849c819b02dc07d8ba2819704ec49040b7819a032c37580b30da61b3445c857b0ae210a405b8aa902263af4084810f14a20e1c51941138166039c55440b782261b3436980b306ca0dbc05b821f138e15ec06688b906e201d410388e5160e14fc07241138d9a1b4c05b80cb0dd620b43678a6d061a146c3688a6b0d86290c356888b13ad033605b80b30da61b341b7836500fe087c4e3820f00f62af205bc0b7019a032c37587c70d9e1b343698a6d0a3602cc45c86d114d615ec2bb857106e20dac089842906f60e1c528861909b6123c077875312410526753849c8227032c37580cd016e044c03f801501661b4c36688b90aee15c40a48617093e03ac0ac8e931551056636986cd117201dc47280490021052606586eb00fe20b436786cd0da629b4186851b0d861ab420b80b30f822b02089c07f002a20b436786cd0da629b4186851b0da229ac3618a510c32136c35681130f8e1cac28d816f0292106424741138da61b3445c80ef02b102de066801501961bac41686cf0d9a1b4c536830d0a3602cc45c86d114d61b0c2bd85711466044c52886190d5a0454214807f06fa083c5bd863d031602da08ac5970739044e06680150d9a1b4c45c8113016e04544eb80ed02b31ed449040b78da61b3436880b714d50456066818101961bac3ac86cd0da6062c0ec81eb138e04543e086d30d9a22e42bb8571093e03ac10641158d9e1b343698a6d061a02cc2bd837106de03844728075049e0822089c0cd0af60dbc1b880b30d9a1b4c3678a6d0a3605bc06586eb0e5605243688a6b061a1d9c0c0811313ae044447280e10d9a1b4c066801f002a22e400880e715d1044636986cd018a01d408889c68227186c164828c822300540c580651e4601aa066c6d30d9a032c375810914a21cac08880cd0d9a1b4c1b8836b0aee04fc49080ed13ae15ec1b780b301ca239451985d1021e062c03a89c682231b34369857b06de0dc405980e511ca1b3c536851b02de15c40a480770b8610a41c38a330d9a1b4c2bd836f06e202cc07288e50aee0dac09f8a85006e2482084c6cd0da615ec1b783710166039447287c70e561b3c536851b02de1b4453585710c32136c0848149091e01dc1bd84290b85042636986cd0aee0dc41b580ef0211043e36686d30af60dbc1b880b301ca23942bb836b14fa00dc084c13f1241033636686d30af60dbc1b880b301ca239406586eb0e561b3c536830d0a3605bc066838700fe01dc0a340cd8aee15c43e084a481971b3c36686d314da0c340b780b30da229ac361857b0aee15c41b8836f0e3e206406689d70196248427082cf025e04b401980ef01ca29444728035006e26cc519810f0302062c4e3807502220fc408484a48223093c1bd838700fe11243ad410f8d860dbc1b58365053607dc084c6170b5e19c2065c57706e20dac09d881901661b3436886d314d61b0c2bd837106de044452e84d902122394072810f00b2016c4d98517059a2aec065866e82131b3436886d314d6044452e8113059a04244d941138d9a1b4c06689d70222297436686d30d8620643688a6b09b215dc1b8836b06ca04fc089801503a20a6c30b867082271b3436988b90f6904261b8836b0aee04fc79186cd0da21b4c53584d90f9a1b3c536851b02de22e4361805f00a628cc22685610a7625f4084801082231b34369877d0d9e29b4186816f0da229ac3618111021a045c08a897d011e0b0c19683530d9a1b4c39a816f016615ec2bb837106de0dac09f811311ca038404e815882271b4c36688b904a626cc085c053002103363be87350e3e1b3c36686d314da0c340b780b30da229ac361857b06e20dbc16481131242042c2ab84d909ba29745198ba30222045c4be808f065a0d4c0af809d01c2239406686d30d9a15dc1b5834b04a603244d9815f00be25f40888eda819b1b3436986d114d6042c26e8a3309b229742ab871f02262484164877d0e6a1b3c536830d02de02cc3618aa90222045c4be808f065a0d4c0af8253019a26cc02f8a7c821f016402d899c81971f3439a86cf0d9a1b4c536851b02de02cc3688a6b0d8615ec1b8836f0c96023c087897d0a7615840ad809d01960384472410b8d9a1b443698a6b05921b3c536861b0d86206433686710e3e044c490857706e20dac09f813b03a206bc086810b14ba192c04741d180aa014c4ce41af9e463a1a089c2c902de1384076812c81671b3c36686d314da1b4453580731d7624840b884e1059e15644eb80b3140e1bba059c6d30d9a3aec490811312fa03fc52e80fb035e074405988b90aee15a440b87d709a1156636686d3035e02cc45c8ebb1242074440b801101ce03ac13785590ed6) (ReplayFast.packedGroup 6 0x1bbc5294089851215ec2bb855701120fa41c6841a8113155c14486cf0d9a1b44537861706e20dac2bb813f12460b3c08585af0d861384338881b103a1dfc3e78171022202cc1b780b703a200644ff81ed102e18e4084808b02b2280413681ab14362734125832506a60bfc17e894b01122722045c0b30d9e1b3436183ad08de293c53484430a6a1584288850f1296022c52345578216155c2cf86cd0d9e044445f858a8aaf0a2436786cd0da20dc41b58577027e248c0858111117e15ec2b483e906fa133c31d84ab02b226ec50044ab8da21b342ce865c85131b441b5810b02221b4c1b785170b8e168473a81ec82170dc42b88365029a1b3c36686d114de02cc1b8857b06de042c79189230956183c1448a3701ca29044738513962626da255c6cf0d9a1b44537810b129602cc01284ab0a2628da255c57b0aee12ac1f342898d9a1b3c0858f23124600141b8857b0aee0dbc144860f146e0fbc2ab802b01c6024a307c6cd0d9e3c8c491828906f61b4453782cf0c2e02cc36183710af60dbc2d8831915f200dc09588e714ee2c42144c6cf0d9a0dc42bd857706de0fc450f8a3711ce0d3c01580e282171b34367828913b21b4453788bf01660dc42bd857706de0dac335810b027e0fc44918a370b622be43568a9b007604ac4db8b1103ee03a40c88010821719ac36686cf12961b4453788bf016615ec2bb85710066042c16784e1166216c42d98a37136e0f9c02b805d016e239c0398257089e3bdc077882314a5083e0098010821700cc33586cf0d9a252c0b786170da229bc05986c306e215ec2bb836b124604ec08583e700b6017c05b88e7136e01cc12b844f0b660b3406a86ad0e1e13143e98a611042278a085c37106d615dc36686cf124604ec335828913b2185c3688a6f117e02cc3618a37089616c426e86ad01d2042c4db8255059a19c440d881d0ff6183c3d0820f1d7a291a085c6cd0d9e248c45f810a8d5b1b3c36685770ae212743568a528cd71b34367866b146e02cc36786cd0da2144c537466b8d9a1b3c14489d912961b4453780b30af615dc25583ef016e006c2ab809916a229e44db455782221b443678f2a89571b3c36686d114de12ac259c2cd059e26dc02f892289570f5c019837d0c2e1b3c36686d114de02cc36185770ad219ac49184e1095616cc4db805d11ce095c22786f10cda19142668a610966291c1c38a5301de2bd42ab8af2896705bc28c807701aa1c4438687870ffe1f543918561096604ba378c0b3089e095c36786cd0da229bc270816f1036208440e87d30e161c9406a813100ee03bc523838714a512ae36786cd0da229bc335892309c20f5c019837d02de185c05986c30aee15a457c8b8d0ce203bc40d882114a620743e983870f9e1c94523812f088e146407d84ab099e2982335c3d700660df40b781110c2e1b3c36686d114de02cc361805b00be239c4db8257089e16cc5c68b830aae19ac40d8639103a0e1c3858a4700ee03522abc6cf0d9a15dc2b48645095a13345304319889616c426e83188513044436886cf04fe18ea088c6cf0d9a22fc2c985950b1a1bc408882890aae18dc4ec8a0712961f5c36786cd0da229bc059857b0aee3c8c49180ed15f216c42d98a37136e01341f845578b2a163408882890d9e1b3452985570e3d112610280988223164c36786cd06e215c41b281110892053c4e48a47021e01ec4a542898d9e1b343688a6f01660dbc1b58eb31cae004c51b892303ee0a222abc58d0b2a1b3c366872b004a155c47088e68e571b3c36686d114de3c8c49182cf02e216342c98617016615ec2bb83e7146e0d3c22585b10042007c57c8b770912267a38fc6f10d9e03ac36686f5917e0042378c58d0b261b3c36686d114de02cc2bd85770ae2127452986ad0b6216cc51b89b707ce0fc402f805d0066248c473804d04ae02cc22786cf0d9a1b4453782cf09b60dc42b88365016e01cc77b86ef81de1bae0a6894a8d5b2be45bb84811719198633081588c33056450045d18b1a170e2ce858a8ab328e451b45578d9e1b343688a6f01660dc42bb836f06d600c4017802503de04f44db8b13124514fe262811e821f043c03f44d981661b3c36685e300ea252a247c377002e0f5c1cd44498af615c4214437d8b261bd20acc6cf0d9a27140ac8a60869705c416784e1025a2e14338428d8fa61cc20e8c6d30da2167c2e441af87ae019a0acc101162905161bb8ed4816f0ddc36886cf028a1f040ac85850c7618e41388011016e15ec2b88b35041e170c1c8842882b305640d7807f041e2cd20d7c57b0ae210a40adc5930b150566088858a828b0ddc1008ed502230dbc1b28595043d03361eb8064819702cc36886cd143216cc4c940b786de0d9410f40b38da61b342b8837106ca02cc05b814f129102de05986cd0da615ec1b8836f06d60d941ae80b701f6032c0728eeb11ca2484066807f00ee29f40958aa6821f083c55e40cd8af602cc2b88424819702cc2bd857102b6032c0b786cf0d9a1b4c536851b061a05140a380b306de0d9403d89c70f82087a065c16f0d9e1b343698a6d0a360c3401980cb14a205140a380cd12421b4453584e1059e043c07689d7117215dc2b8836b06ca127c252829b002e165c075811100fe05641cd41118d9e1b343698a6d0a360c3401980cb14a2033449086d114d6)) (q (ReplayFast.packedGroup 6 0x1b0c2bb8569059e1384337812f0c8a12d407d8158809702cc36786cd04aa095c4db805d11cd011e01980490d9e1b343688a6f01661b0c51b844b09ba011c491804b17322be408883cf0f4a1f4c400860d1c9a095c4db805911cd044602486cf0d9a15dc2b8837b091a042a025c6cd0d9e011c49186d114de28dc26e80b30896012436986c306d60d9428b81eb00b20a6c47389d904ae0b242cd860d0b8e1ff42c787ff016a1b6a023c04701f61b3c36686d114de28dc26e80b3089600cc36986c302e20b3c09787250e4e1f4c3c388210f4e19c41e7837b0096145c0f580b580921b3c36686d114de15dc2b8836b06ca0a6c25280ad93b21874529404b8d9e1b343688a6f0d860b3c51b84dd0066011c07d8171025e02cc22587270f0e1e9c1e687d50af615a456c804b0ac210c4029c43f149d012e05986cf0d9a28dc22580330da229bc26e80fb02e20b3c09787270f0e1e9c1e7837b0d861c943e988210ce201242bb8571090e042a023c6cf0d9a28dc019804906e215a41ae816913022e8c491804b17322b640238b1080971b343678ba3124628dc01986d30da2145c0f580530d9e1b343688a6f059e012405986c30aee15c41b5836505362764025831915fe0dec078810a80a71b343678ba3124615a41ae837102d2260451b80330092173c583804715a1012e36786cd0ad20d741b8816913020a145748ac7008f0554088404580921b3c36686d114de02cc36183710aee15a41ae8053146e112c2d884dd015a00cc012802102d226040238b9915b22e0c58881550222248c022804b11ce26dc12b82cd0c1a1ff43ff881f016a19ba088c16d0d9e1b343688a6f09ba02cc2d8844b00921b0c2bb85710ad20b3c07f8a6109aa1914337881b103e208440e87ff0fa61f3c3d187250ac20f3c098848b06f6042e2528a52808f1b3c366856906ba0dc4056802102d226040b68025006602cc3688a6f00a628dc2d8844b0da61b0c023851711ce012c12b89230c1a1b3c36686d114de0b3c26e80b30b62112c36185770ad21ff440087ff0fa6207c39187a50cde04bc1e680b58c8a12d40ac40ad81661b3c36686d114de014c51b85b106e215ec2bb836f06d6038c47380b5005e04f44918037015a2a6a05ac0b30d9e1b343688a6f00a628dc2d8857b0ad202d456c8b83087e10bc52740b580a602b636986d1016a145a029c57b0ad2014c1d7843e81572a540638ab480a71b3436786d30af615dc52780ab00a600bc1f7859b0bf9014e36786cd149e02ac02988e706e215dc2b4836b06ba04f40b489231302028c5408035136e29042df86d6815702cc22186cd0d9e014c473825702e61b4453786c306e215a41ae8033004201340b489b7130216cc051860d01a6200402ac7d30e1d014e1b8857b06de39e2024c6cf0d9a1b4453780b30d86185c08585af00a63c8c49182cf09c219c440d881d0ff60154023896d11cd011e36986d106e215ec1b780e30092011c28b405580aa01cc36786cd0da229bc30b80531e46248c167810b0b5e1b0c2708671103620743fd870b02e202cc04e808911ce02ac05689cd149e092c221860c8113095c22780d080ab02cc36686cf00a6015447382570d861b4453786170111022e0b48155130102267918923059e042c2d784e10ce2206c40e87fb114501561b8857b06de039400f80e080a7042c2d781110c2e1b3c36686d114de1b4c36183710aee15c42b4836b06ca0d7404480330de6014c02a83df0512053c4a5816f0292248c16784e10ce2206c410881d0fa61c2c392812f01f6022c4fe85c90b3a135415c8618811705bc01980b30d9e1b341b7836511ce018412b844f03d6022a0a4c6cf0d9a15c41b8810b011201541f2805302221b4445f857706d60522144c10b011201541f2805302221b3c36686d1117e0dc42bb857106d60a2449181498276052431c428980e60224019810b0b5e185c36786cd0da229bc05986c302e20b3c27086711036207438582891e82239a144c6cf0d9a1b4453784e1059e022401981710c2e042c2d786c30ce220843e98725025e03ec02a83df02221b4c1b885770ad20d7406b805d02d217244c0859d01fe056626a8a6080ab1b3c02986cd117e015405bc7b51245015608580890da21b3c7a186cd146e014c019861714de22fc05986c30aee15c4167831906f6208a029c0890066042c2d781110c2e1b3c36686d114de22fc05986d30d860dc42b88365000e004c4ff814f129605bc02a8a370a2e112c26e8053009e248c47382cf04ae19c440d881d0e16035403a87a11391015636786cd06ca15c41b88013029e252c0b780150066042c2d786170da229bc05986c306de0154028892311ce0b3c2708257089e19c440d881d0e16022e06a8075043e2722044c10b0b5e044430b86cf0d9a1b4453786c306e215ec2bb857106de0dac09f89230512022407d834b01160fa405b81d10212001c00c81ed056218e409184c50939042636686cf124622fc1b885770ae20d940a6894b01de0524529408b8d9e1b343688a6f06e20dac2bb813f124613841678617021616bc361867102e20a2440d881d0f9e0df40458387148e02cc22386cf0d9a1b0c1b885710ad20d940a6894b0a3215842818a6909f22cb2045c6cf0d9a1b0c30b810b0b5e0dc41b58577027e248c3688a6f011203ec1a5857106ca) (ReplayFast.packedGroup 6 0x15c41b58365053604fc05a84a513b2248c04d8afe80b7022c022804700921b3c36686d114de02cc2bb857106de0dac1b2829b01aa27642d989b703ee07bc1eb805f00b61294491809b81e2294a045c0450d9e1b343688a6f016628dc2d8808b013603560248b9916961b3c366836b06ca056204dc0b30d9e1b3451b844b0da229bc26e8047074216c41e687a50fa6208402280490da61b0c1b583650b3e171c2c7829b016a1e244ec408b8d9e1b3451b83710af60dbc01980e311ce031c085405780e61b3c366857b0ae23c84214894b00ee291a022c181008e011402486cf0d9a1b4453788bf01661b4c1b8857b0aee15c41b7805711ce038c00a808b146e16c42e7809b0292167c779409b928e0452045c0490d9e1b343688a6f01660f5c1ef805d029226dc2d98b9880af011c02486cf0d9a1b4453780b306e215dc2b8836500ae0054045814f1296026c1eb83df094a05245298b9915fe2b0407985b300ea27644db818b1391026e36786cd00ae005405980c5008a1b445378a3700ca16c40f58b30811700cc059844f04ae05cc02383a10d9e1b343688a6f00e60354388870d0f0e1ffc3ea87a70e46022c51b85b109ba0f32045c033008e011402486cf0d9a1b4453780b30d860dc42bb85710ad20d741eb83df094a294c26d809b02922b8c5cc8b7b0b6612244db856100be248c08482cf011604ba0a4c6cf0d9a1b4453780490aee15c42528a530136120c0888b7516ee19a45be81438b5239aa04dcaff15e220c423f85a91cd62bd202bc047008a012436786cd117e0dc42bb857106d604fc491805700e600640858a3701362a1457f8035136e043c1ea84a515e2294c23f87d715e9043e02486cf0d9a1b44537836f06d620c440b81f481371b3c3668073021628dc1b8836b0aee04fc49180c5008e01243688a6f016615c4503894b01de294c25283d50136144a085c6cd0d9e0dc41b58577027e248c02486d114de02cc01b81431542044454240578d9a1b3c1b8836b0aee04fc4918181008e0124059857106ca053c0a4894b01de03b452989d9094a165c02b807500ee2724523818b070e26dc0e8855880af0dec36786cd0da229bc059836b06ba29f40a18035146e26dc1c38b57021d011e02280490d9e1b3445f83710af615dc2b8836f06d60d9402380e311ce015c085813f029e248c4a5814901de251c529410b80ae1b34367857b06de0dc402380e311ce15dc2b8836b06ca04fc0a789231296042c00e805302932a9c54280c7158d015e36786cd06e215a41ae805702ce260202bc6cf0d9a281c4a580730af60dbc1b8804701c6239c3688a6f016615dc1b5813f1246015c085837b028628dc1f7858f029200d44db85bf01362b1c57980a101463abc7298aee8293011c36686cf0af60dbc1b880e311ce281c4a5810b0aee02cc3688a6f00e60dac09f892306f6050c51b83ef0b1e015c3698a81150a0284051809b139a293c2fc85c882871384227825702e616c401b80d5079e1c443c387a682171b34367837106d615dc09f8923009215ec2b883e9094a28dc529803701de2a1202bc0490d9e1b342bd8577003600641f480b50e1228da023c6cf0d9a1b4453780b306e215ec2bb857106ca00cc02385af0b6216cc51b89b700960f9c02f805d00ae248c4738171059e1384227810b01aa3bdc38787110e1a1f4c3c387ff0f061f54391812f0286053404dc0490d9e1b341b58365129603bc0768a5313b20e1c14d818b0135050e36786cd0ad20d741b880fb02d22604361857106ca2a8c0a7815302aa252c1a981430ac1042e36686cf01661b4453780470b6228dc2d989b700ba239c02f89230af615dc2d783e7009600cc1b8857106ca01cc0858149029e252c03a80ed1392062c4ec414980e602cc22786cf0d9a1b44537892309c20b3c0b880490d8604c439287d31002182c790894b09b201dc4e48a4703160e1c4ec8a530c3a2bfa085c07301661b3436786d114de011c2d88a370b6626dc02f89230b5e0dbc1b581ef00a6016e02486cf0d9a1b4453788171061014e02486cf0d9a0dc42b8836b06ca053c14d894b01da2762023c6cf0d9a1b4453780470966011c025805307ca052436686cf00b6239c0b9803302161f4c38780d50512200c3c387570ffa1ffc40f86d114de1b0c0e989b700be07ac49184e1016a19c2144c0b30d8618320e9c0730d9e1b342bd857106de0d940e981810852087c52380791391042e023805307ca052402580b30d862004306405b808e014c1f2804b0066012436786cd0da229bc1b8857b06de038402e805b00e626dc49182cd02e2138408582c914a60c644e48083129603bc1448131060a1c944ec87d30fa21d540c081d286331b343678a47009202cc2f28ba116f2044457e42c9809215dc2b884a482171b3c36686d114de138403980490aee15c404380851392252c184810b051303bc28a8780829300cc02486cf0d9a1b4453780b306e215ec2bb857106de15742ad844f088e239c52380e100ba016c043808500e626dc49189c912960b34184878101de042a029c047009602cc36786cd0d8615ec2b481490c1a110c0294149808e01245cc804b00661b3c36686d114de0dac1b287fd10061ffc3c387570292248c02f89b7059a074c0c0815995f20a6c14289d882931c8c40f8a7517061b3c36686d114de)))) (q (q (q (ReplayFast.packedGroup 6 0x162410685690ae214145a0834b079a106c5cd8027172613ec5b4858907d6085c7448b5316e210a60e1899a883712b459643eb96d22b0c5c9817f0bae13ec0378e5886970d2c1e643cf8b1203ac1e783eb08f50fb672a878a87d715c42b48506879f129c36986cd047a180c2158b2916820f3659183ab0f2e209c3ec817f0bae160a0aac6cf0d9a0554504434b86fa0d2a1cec6d30da2296c32489f0871b15dc2b8849f06e20dac09d8569099a2e245c98b01162a2e9c24184af12e627ac07e891e870f0df45c084b116190df625684b5161d0c96369832486972e4c2578b14864b269c7548a2a83231b4436680b3133a06442da8a3486331b4436680b314be16cc4d542c98da61b4416489fb13be16cc4f042c98da61b444c4898b0b622612144c5a50b3616242bd857707ce0fbc00b804484df3a340d341d3802a01120e8c9870b6627ca0d6c9a1134616c44ca41918da21b344ce89b482b316c44d4415594ae1a2c52c41538fc2160a0a7c5890af615dc1f383ef029b007c75541498d9e023c4ed868913b900de348868f006d04f6367807f140a1a24501411382262cd2097c17f1d8904b651f8a3d0bc62702035c5831cba0e9a034c06b000a01a2088c6310b15043e231826b01c5042e1f5857507d9035619086b2816f116428f857e816b1b2c30640ad88c2038204dc177029d015e093812100420b6c09f405381d611ea026c0170b1e257a025c5630ace1092024c0270175011e274813a808b00843d9403786ca0dac2b8857706e21b3436788bf0092011c01b804b12461294026804514a6053c4a580f313b20a6c00a87b48097014c022c045006e007c02380490d9e1b3445f804b15fe004400a80b480a7011c02486cf0d9a0dc42bb857106ca12940268052806f011c02486cf0d9a1b4453783710af615dc2b8836f06ca013407288e702e600dc07d8f4512460b3c2708057103a1c8409684a500a7053c09740378d9a1b3c2bd836f06e2013407288e702e6011c3688a6f0d8615dc1b5813d12460b3c2708a1f0b5e015c40e881b0e4219c40298a37006e2a44088813080a71b34367837106d615dc09e892300ae2074390857b06de013407288e7008e287c3688a6f09c20b3c0b986d307d2167c04d89b70b9200d42c880530261026e36686cf0af60dbc1b8804d01ca239c023836b0aee04f44918a1f07d2011401586d114de1b0c27082cf0b5e015c40e881b0ce222fc056809b016d02b6015857b06de0dc4072856906d60d740f6823502ca02ea04dc0490d9e1b343688a6f03223a0c05640578d9a1b3c2bd836f06e2013407288e7008e02cc0b98045013a1c2c02b8088809b026c02286cf0d9a22fc1b8857106ca035400f8011009a1baa06ac6cf0d9a01242bb80470ae21294529809b008a22fc1b8857b06d604fc4918a0712960134077801115e22a1401583e915e60f1c51b409b808e004c00c809a816f0044790894b009b011c02486cf0d9a22fc2bb8571094a294c02580ef016d012e36786cd009215dc0238571094a294c57f8af108fe03ac57a4047808e012436786cd0da229bc1b8857b0aee15c41b7836b06ca005c00d801d029e039414d813f1296239c4ec892301da2bfc542861d006e294c1c68a36808f1b3c36688bf0096004436686cf06e20dac02280270aee007c09e89230052011c085858f117a1b4c368835d009a0a7415c859d0b92171c25581bb077e129c06a810f019e2c240958a8c821f2c340958a9481ab2bbc57980cf8e9a069a026c6cd0d9e0dc41b58045004e15dc00f813d1246011c08586d11402198436886cd0aee15a426a859d0cbd012e026804700921b3c36686d114de0dc42bb836b00962bfc1f2813f1246043c529861d13b209bc073873314022ba407e8980809b011c36786cd06e215dc1b5804b07ca04fc491810f14a603bc503894a8097011c2c780490d9e1b3445f85770ae2033c1ce4047808a027436786cd0da229bc05983710af615dc2b88365008e013452984db01aa16c42d98a37136e0fbc02e805f0066012c473892302e6113c06982cf0e1a1ffc39186ef0261035657c86cd0d9e013452980491732011c02288bf0af615dc24180d5171a007408a80eb0022007c1f7404d808a1b3c36688bf009a043c06a8af9003a004400f80271e462a6c588812b1245043e02485770ae2033a026c047008a027402486cf0d9a1b4453788bf016615ec2bb85710b6216cc51b89b707de0e1c1c6804d00ba00cc0258a470022239c223817301a61c443c387d5093e11c42398a6114d2143c299405b884a0e62023c0450d9e1b3445f802b008e004402380b30d9e1b343688a6f00b628dc2d88049117e15dc2b880eb01aa127c08a4047802e0074023408b846a080a02dc6cd0d9e1b4453780b300b616cc4db83d7008e007402488bf06e215dc2b88365011603ac3da849f021e0534491812f94a603bc4a5408b87ae1b3436780450056011c00e86f480b7011401583d7008e007454d86cf0d9a22fc1b8857706d62be409f892302561ecc58840478d9e1b343688a6f01660dbc1b581f7136e16cc06a40458d9e1b343688a6f01660dbc1b58047008a016c045810b15b216c42d98a37136e0f5c0fb410b8da61b442cf810987aa06b2045c04900b62b8c02280b480b70114023808b00b60f7c1ea809b80921b3c36683710aee) (ReplayFast.packedGroup 6 0x10ac1de471f8f861d0238ec24103691c5e1dc8715877e0e02388c31f0a651c3e1df842b07711c36207847d07311c2624086ee8bf31b742fc807c8e0f1e3430685ec82b70dd40ad470188fe11a237fc6a70c0e17a237ec597003a0e7a37dc41307091be621584088deb1f0c23446f3803a067a378c409077e103c1cd46ef88d21bae74a83848dcf0f5c01280628db7105c20446d7881239bc1bf46c388260e02360c0e704f91ad613f81888d6710bc1d546b18caa11b435b84f70d49016e1ba805a8d5f14445c741af802e06ba066c01701991ab616c8ee68ce31b24338414782de051a336c6c90cd906160be8184830f05f40c3418382fa060a068c17301a104c60b881308c171b2c30546838fa61ee2340c7d30e6d000e3bc80028cff1de438e467d8ef21c5a33dc7790df919be3e487008cd71f2437d46618ffe1d8a323c81d0edd18c641787748c331fd4403460f8fea1c52306c80f0fdd17e640786fe8b9f209c3f245bf904e1be22d8c8251009160e41287e28ac31f7c2c143538f060d4a001c6e7000505760b6815c81a705cc06941a782fe069a0d2c17f0349057e0b6815e8abb1b4477840d58d9e0352056c17b0159014e1bc8052808f05e40234115803a0452044c1730111156e0be8f168ab30064764455786ea3bba29ac6cf1dc503960bd80e481bf05ec06f40e382f6038a1cdc375073503860bd80e0829705dc0a5416982ea05a20b2c17502c90e661ba8398873f0dd41cf447786f211da23ac37908e90e5e1ba839687770ddc1dd43b986ee0ee223cc37908f111ee1bc847a827f05e409f413982f204e209dc179027514ce36786b48a331b4434145138da21a02287c6d10cfd13e6368867c89d31b4433d416382ea058a0b3c17502cd137636686c089b71b3c35944d98d9e1ac2259c6cf0d5d043e0bd810e809b0dd402644ab8b4e394a245c3530efe122640e875088e71a9c351444386a6158477d878488631dec1a944298b4a10ec01583bc8837035c04a439d82fe3a2a144c4ad05110e1e0388e9c86fb08841014371906e1d721a7ce5b0e750d2e0bf80ce864b081410042c9846a00a4061428989f63a8a046c08d002106b611a8029037106a61bc858a8327015c36986cd0af615a42fe85ff047a10fa0c8c7790e0d053e0be8430815712d41d5408f811e064202bc05701d6053c2c485770ae215a42cd85a70b46169405584d508f63ae4283415586e215ec1b780e3002603820a7c5a7029e0b242cd819316c216945ae85f91d7205520c9ceb9029e0b242d181930b4a2e242cd8b9b0bf20556144842f02a9064e16485a50b3617e40c98b831d722e740a7817f044206b43ec88270f2e1d1c0d4842f0da21b3452683aa83270b242fc8eb9051205542d28192863319a43294193829e10bc59441558da605540c985b70b66288a0c9c6d30da229242da8a24811f064c047428980ae03ac2d285a30b1215dc2b8856905121354283847a85931694239420d8fea20420c4c17d031107463fa882a835b0d2c5ca41938c9a0b2202bc5a50b4e015a0acc0a5014e232a0aac6d30da206b2055c58906de0dac0f781f5002a3a4a02bc5a300ae2cf2047c6d102b2110a02bceb90b0a055473a85770ad213340a7809d0b121b3c1b8857b0ae20dbc2cd8473011e039c144805703a2080413d821703260384022849f022a14141a7820d083624745c58b870156052435488e283a316141b7836b03f209b40cf8199002a07d202bc0e7029e02741b8857704f220d402b408f88e6166c75c81550aee15a4266836b06ba0ae41c381d1040209dc0c5808e83a31b4c36785710ad207e428281d1137227c44fa89ef0bc605245d241d18ad215c428286cd064a0df40a48a5882ab15dc2b484cd0b0a1b44367857106de0dac1ae84730442166c0f7815504020be428281d1053a0ae413682890c760c6420d8b5d17062e2c5a28b870292070c33489ac8633053c106815917060c645b0420d8ad215c4282820d168107461b8814f013a20d42b4836f06d6166c0f78577099a074407381211e46049a0e8c387029e07445b08b11053e2e0c18cc42f04e107463688319073a07441bec5690ae2141436883250c92052452a415586de0dac1ae84730b3607bc2fc85770ad213342b881f91e36023c15c82890a020dbc1b581ef0da20df40aa841b16ba2e0c5c58b45032205240e18647135905560aa815917390df61b7836b03de053c1be841b16ba2e0c5c58b45029210a21bec155144210bc5c5408f84fa3afc073837d011e2d021bec325029205541be864d01662e0a192cb6d053e2c5a0acc6d1064a3aa40ac44738ad2053c04e86d30d9a15ec21f8602829f169c0a74471904e1e5c1d3444b8102087a221c325145a16cc4cc443183120fae2c18f250e71053e2d2814e829313ec59640b38da21b340598a670b6626c2047c149006e1b3c04781490d1627e21e7c6d30d9e02cc531868b141d053e75c8acf0b46053a1e6cb9508262dda1c6c01d03350d2e2e9858284e33ad4728420d8d9e1b345188a290d1228ba0aac6cf0d9a055401b8a0d0d12282a0a7c36b06ba053c07382b90e663afc2bb8569079e13342c286d30da21b3c366823d0c06080c21582710c760e341068b8b16ba2e0458684fb053e12c44f7420d86962d020a7c23d079e07fc36986cd0b36180c0a7842b1652)) (q (ReplayFast.packedGroup 6 0xd9414d826d0b1a3acc1dd84c50a0200dc5ca8b77082602c203fc36f09560dac089812d002607b400380cd008e1a1436986cd00ae064c2fe86d10d9e15dc2b88191075a145c2cc86370cbe050c4d7849d0c7a052413683cd00fd18de25585770ae215a41b5835d0572134413c86370e07141c23c4191822604b400384ab0326015c36886cd06d60d941ae865d07760ae4759858d053609e2096c0cd008e1a14255858700ae1b44366836f06d60d74047812d0022064432e8703057209dc07587d10292163403f81ef079b00dc1e647038b0e1eca0c8c587002226c408986cd00ae1b4c0c98685025a011c04780cd0bae17fc11e857106ca050c0a4807f1e1e024c06281910af615dc2b8856915be104c49141918da61b3402b85ff044217f42158071081a1eac38180a8819b011c089801b011e12ac1b7836b0b1e07bc2eb86d30d9a015c2ff823d032608842fe842b076a2d8456c8b4b02fe01c40a9812f032225b40548025018a03321dac6850ae215a42838036811f044c36986cd00ae17fc0fc8a070131011e2eb86d30d9a015c25581930bfa1b442bd857106de0dac1ae840f083e276c2c781ef008e00bc1da865d057202c40478b3c81631b4c36680570bfe08f425585fd08562d8456c817f00e22742023c4ab06de0dac2bd8571083e163c0f789db07261a1436986cd00ae17fc096804703f227aa023c5870226015c0c983bb0da61b342ff85fd140e011c0588090827b26dc5d2412d8b0e3afc008407f8d9e01fc51f868b0279044e75c8b35022615c42b485070af610942ea89e9168204b42bd8571084a044c03f86cd00ae1b4c2fe842b0d9e1a244f08aac93d327a42c885710ad2141c36986cd00ae17fc0c781f9168227ae01b8b3093d3044c2b885690a0e0d942bd842506de087c59a812d16820d941b7821f00fe1b3c3448b1f1386081c556412d8da61b3c09649e3838604ba4f0c06f113e27424efcf0f012d2776158811c8837004c20d49db8af615c44ecc389083d275e23f838293370dbc1b58025133516d62da81848fc71f8c1c149d3844207fa4e6cb9d0b1a2ea24e5ce7d031127260118010938f17544e84471885e11c478f49c580620eea4ddc2170032066a4dcc3a308d126de2098b7e935726ac0c947cf8f9e17b24dac1c3034926ce1428186935f064c0a185710ad2140a138c42b04e126460e181851d6e06921e7c6e90fd1032e14e80b384fe09e201bc3cf019600dc059498f804a083a1e7c6d30da21b3c1e780370d12284c50b85b313210f3e36783cf136616cc4d7868b131d26ce36886cf14ca1a2c50849b18aee15a407580e709a126ae1bb80570b1526a60be89a08c9f19a432749a79e6206224d1c1d10d31043601283ba808f0dac0088067021a011a4d0cf270705267e0128010933b13ec236499b806207b24ccc42b080d26560c289938e76263672a81a688e311c43d5498b874e262633d879e921b243441c4985804606d23dfc3c50f7d25f67a783a68f7f0e9c3df879492e70f14794496d92da2a6c0e18a8c92db07040e48b6092bf0b5c289494b8a3a141a4a4c0310371251e1a28166928313ac27183b68937164c24d83d300363c02491cad515ae15fa38bc59f0e2d248609480668fb3104c3ec491d88fa13dc23c48e7853e069a472c4a711c711f423b48e18b22232e2cd858a8e2b1c5445e48bf862e09641b948bd8b4a0ee23fac6a50d4214843fa48b9965a2cac1b948a388261c22445c6690b7920de23f8626901f19a4311445b803a165c40782690736116c78348358ae615f40bb817b083e024a419c47f19ed20c620b8413186520be14982ee905b08343a4481d8b422072415cc75078e2eba413c29d034d20961e38bda904712b41d448218a4a109240fc455077120760ed81b490370f2c36148198f5a102a40bc2d903e9204614b8278901f00742cb861504d209940cd48079d321c9214cc2991475201624686fa900711a41df84a707751e1e1f2878690031b743e387ad0df11ffe23c8477096e13fa3fec4350f2d1fee73281848feb0c6c29947ef85ae143a1ecc43507b20ee23f2c0eb04f51f8e79881848de310bc37883a68fc30f141c047d9881613dc3ec47df894e0ea23ecc47908fa0e12399c29f1ca2195411087328fab071c0d346f9877e1be23e9c2e10a1d1f263e4847889ff13f427f857e8f9f1fac4f347cd893211dc3e4c007073d1efe73683808e1f11a43df87bb0f5a39b4204870f06fd1ee62d087b88f8f3a641c047c1885e1e741d547b983be0aac0db47b58f3a0ea23d3c48308d11e962c6858a8f473b5c20647a180621e023cbc3d107711e260e081848f0f005c2ab47818b3e1e023c2c29f1ca11ac610686b08f0739c420647778d021dda3c0c3d507751dfe46a83a88efb104c4e8477b89ce143a3bcc3750b1e162a3bace6f08111dbe1df847d1e011dae1e283a88ecf0f241d4476387962f5a3aec6690c491bd637a85608eb710bc73984088eb30ea43abce9f08d11c6e09581070e363ab23a9c6a70bd90bbe177827a8ea31204669474d8532075c51d46f38b2e1bca3a3c52f0642026a39cc6bd0bf9187e30f85ec8e6f169c11881d503691cd62178e608e4f115439347338d6e181237cc6f907711cc623f848319bd1cae6e0848119d11c9e1348f068e4b104c24083848e4707240c24721894e) (ReplayFast.packedGroup 6 0x7b40fb85a1127606ac08e893f01fa1b5404f81ad159124ee0bb8175125605ec05d893b014229fc095894c94c339b473e838314bf03c40c34a5d81de03b40aa4a5b964a296600d8aaa94af0b540db4a5585b20b440db4a53879619a41c187e70b79135e1ef80250771134e26b856509a52946050833102bd293e169825b035607d2336c2cf0cd913ae761880d0ca9049e010812682d303ac0b4827d1db20cec0b384c109d505a6075834102d2059c275c54908f5087627584e30775086e10d821d06e5207e2348e9507051f9e3c887e68c2b185440f8f06949b09641b94a4b8b56162a524c4e709d10ade01682b70371291e2578468948712341c180f7148319f43c9487f8a5e3c3a430c5970339211e10b820090870d242aa8166907f148426d47278b4e1c9a053c0a710c2216441f40a790fe210c053884690ff028442c887e83b708440ed4a3f8402080c10a8211103b08cc1b941db842a16840ed859103f220740d98005066e067416883729427085c5094a3d88aa17cc0ff82111e0d28e62c885c29427284c0ff4a37874611b251ac6a90cd222ea519c5470d3a1372518c347067a080a517c551145b0d0c26e4a2b8bfa28a6302825f84be3c1a512c543075e13942718114816f150c05b4a23882a0e02510c54f128d216605280a310b1284e11d82011413006410b89bb1412284c0cf4a1f89f611aa50ac005040207fc0cd819f141e0c3c50a4a1b8be607fa509c30f142528662d286008eeb00042c084150eea0e1250bc20103fe285619c8a1384b60dca508c52d0135283e0cf82d90335283600a81e70339282e1e583809413085c00c89bb05b2067a503c00b004e11ec23c84e309a9090601485a7048206e2425c87b10ae01d44254a018a4a0eba45bc0310779226e10a820090ef08dc4f94427861e0802211c4270ade108a2f2c5e5113621cc2f1889e8bcb21dc2f285e110f521de43b85e7116d27fe18980908cf719ec3c949fd878e0e024fdc2df023925262d6894893f304ac02149f78cd222fc2de49e189f627824fac3c50705276e11a80290b4e276c04549f384060c440ff49f1845609940ff49ef846e07fa4f5c10f04d63c1c4f4c5a713d1122e0be817f006a0b2c24581ca93d307844c249e38b4e181205bc4e5016d27862068ed708d9277e11b81b493bb10e41de42f185e208024dbc5ad006226da4edc1b513ab07fc19b89cd85a6261a4dbc1b505a6080c19b899b9336080a0b4c3410236153c0b449b1846e169c4d78809067605a40ff802d037206d41558986935f154c2aa8604935708cc0fd499b83fe261e130831106e5260e11a80290b4e06d24b6c48d070524f633e87c4927308440ff49238052240241ec17f1246002c0738b21160605f441e8b1a924705ec0bb89390ab224f4491817f164224d4581494d926a2b22491c17f164220f60bb817b0ab205e4486883d002a248a49ec17f164200a40168023160620f60bd817915d62a1c5668aab0256031c41e493982fa2c6a49ac17502f22772491c1d900c124360bd81751201242e4798384920308d405d484580ea2112479ce9508d523460ba81791cb639541d581a70202040c47948bf8f3a1f9a404c23704051ffe2a781628fa3168c35d865c8e4f17fc302872703691ece00380051cb616fc72a83a90086069c2538129053a048a390c33b0a920592225c26308951bbe72a8e5b0752192c0d346d3852e09da20dc0d70026106c049831d1e1d1b46072825d03fd196632c87ee8d9f139c28946cd8b361e92356c31706221f94268463781d2131c23b461f8a9a0d0c32d84dc8aff13d4171813e8af715ec03b807b11a115ee49c8079118d15de13580e4879f071c2de83cf034d15c614a82768ad313d409d451791fe260c0778934824b16440cc41218242002c092450183fe0ce410044ff8a3e149423c4037806e22fa255c0370ffd0f3601b84fe816f00dc05b43b5806e1ab21d7c0370afd0dce01b837286df004c013813502790dae74c838286cb275448580ef12790d7603686e2816b02d435c426f803202620c9c62708d606463e18808816b243405a415587063cc40c3414988560e9a0a1c47f0ddd033e0678384827b035c031412d87f61b92089c17d0dc9033e0be8f26819b05fc13740b1838e0692047c72108cd01fe0bf84b5053e033a02bc94d130e03fc4804037806e26aa023c4c508f500de36986cd00ae17fc0898193095608f401b80471d7201fc5b68ba515ce001400d817f0baa01c409e880116fd011e02380370da61b3402b85ff047a17f421586cf06de0dac1b2835d0d4208045d28ae716aa08142ea808f139a2e742c7813d16fe3c7c3d48e7d1cda1fac0c4861f0709023e01b8ba50baa1b4c36680570bfe12ac5b6804706de0dac1b2835d16aa08844f1407f808e00dc36986cd00ae17fc25582210af615c41b7836b06ca0d74047841f0b1e3ae45b68ba5173a2d540e185d5025d011e089857b0ae2011a01bc1130af615c401b80479dca006410b808f040100de2eb86d30d9a015c2ff823d0956064c2fe842b0da2011c0668037000a0ebc4cd808f0a2e0ed45b08ad9172a2ddc0bf80710ef900de36986cd00ae17fc11e812d02aa044c003804700fe09f401b827a80ff15c41b281f913bd00de0c9807f06de12ac1b58113025a004c0f680cd0bae1a1402b85710ad2))) (q (q (ReplayFast.packedGroup 6 0x17b41f5c7f90d121a2c501437d9666175408882e906a617ac30386a3107a15ac1ad84dd07d60df2239c58d0ce6171a1bec5a3030a06ec1be8b2f0e46070c5438b21076308dc4c2437d8b1a19cc2e4435382f605e43f887f30f221d0c37d8381030a062423e83bf037609fc0348641150e16341e58b2e85d30604167817716661754088817b02f21a9c2f687f10fe61e443a182e9164a0e040c28189077e06ec0348a8715d600e453388c885d329d410042cf8afa15cc20f8375059e164c1748b3f0d4a162c2fb820285d315cc1b1868509b615f420f82cf0b2605dc212801b02f602441028b330ab22c6c2ea883d0ac2279c3e18e7d0d6a0da41b1836d06b619043f2847d143e22e2167c1770afa15cc212841f003605ec04882051666156458d85d502220d8c2998b370d462cfc35485ed0fe61d0c2ad8aea851b174c1d8407782220c9403b4111966605ec0bb840f14e2104c04b855914ea2c9203bc07716661754353883d0f9d01de3518175167e2ccc03b86a9166e11cc2f0857d0ae60df4146896310ba25844a88689022225a2146c1750afa15cc347868b10ce25ac4a98979022317dc2c58593083d01de0ba8b33167e174c2b9836309b611cc0888a730ad60da41b6835b12ee259c288869105fe260426e82cf00ee0c8c4ae865b00a6051e27d88b880ef05d40bd88cf04ae20f40b58353051a051c03a80770f9d0b3e0bc817511fa21ac16082cf12ba0ba44bf45d1844205ec0ba842b10a111ce0ba817b06c615cc23984db167e17d42e8897712ce233c34889810be217bc32b885112ad17461b6857d02ea15cc1b1847309b62cfc2fa8f07166615ac1ad86a9166e18cc4b1885d0d1217444b446338ad605d41ad868f0d16219c4bc85d18ba213722fac96512ea1a3c4bd44738d4a1b34088817506c615cc0bc84730cae23ec434896f12f617d431985328caf05d42be836d1e0e17bc431865712e11b3608884730d4a10ac0bd81750afa0db44628f070be2030456686cd119e02944ab46cd82f605d41b185730a661b3405288410cad1b3642d86cc918b10ac0bd8175119a23144aa885181822142462c57306c605d44bd853310d205e447d85f70c6718cc4ad80ed15d504460bb817b02ea23141b18573125224cc26d86a5022217dc2fa8925018224b4428c0a5159904462b983630a6605dc0ba885102f223a43198111124e24bc0788aea925305d40bb893112521a9c34786a3167d18ce319858a8fdf165c2c5465786c615cc366853285d315e41b486570a261b343f74131806a094c17481308c8705ec1b1836d02f201a403181eb0c8529d60bd817706c60db410f801b012529c65558417166518ae315851894df08c41b94a6d85a20ae2535c4ad0f4d29a6512879f074d299e07983848a47148c787473180160ee41de83bf094e207a395c7310e550d56073855302ca0d541ab834106760a6c13b46e18dc211aa532c2ed04011dfe1e2877e827f0b6c277813e94c707c40fb82d303592986291809a94bb046c52dc54f02c9296616e862f0a3128ee13180e4944b05fc00149cd8776114c1de49978bba189a4a6cf51074924fe2e7873a821b0f5c086493b8aaa137249bc51f022a11645124239852e1902116c239045a0dca495c337033e273451d491587020fd41d349138922155a487c48108d504561ba8114920f183c39f49018026398a47ac59d0ef11dde01580bc85d70c9c175877702b9172e2cf83d50b1e172a476ceb10f792376103818491b705ec0ba892280db2b340368aaa91b31aec78e48d3852e28ea468c06900c600540f748c7823a048401784cc9183009c05e47ab837617323b9c57902f615f40bc806100d2005c1f3472f834a2c82396c3bf00c51ca6142862686cb1aa414283648ddb2c9c1e38a868a37146c338c0711599146e0bd817502ee146c11e80bb000a024c0378aaa8a3705ec0ba851b0c6b08f405d453f82ea05e4074853e8a37103c27b80050052007c01580270a36150611e82028a370da40bd817502ee0db40378b0315562c845438b27012215640fc81ed16362ccc06081c10baa10ac46887ab080d1456339863a87631aa43e7436b86d20db40fb802303dd0c360088b0301df0084543409f8af205ec0bb857302f2296455580190026027c46388c115d603bc07688d911a6129431786350c2e236c46e82cf09c20c3428d8147164a2a1c58d872d14ba3be40e4867085d31bb41d8409f95d6296c555801916362aac0098a8702f205d449588f514b22aac1b5809f000a05ec56682e90a2a0e0c3c585bf008607044808b208a2b00140bd817502f224ac47a817711da2964555836b013e2b3405d80bd0a2a15040a3830903f2241a2a0c1790e5e2ce404485f312250ba60bc817511ea05dc4768007121e0c9c17f893708fa1454240814716561ca423b8a9f0ee609f40ae82e90a821a1430f8914926f0e0c3c9867d01ee09fc13d436b80322c940bc817711da2c6c41e893701e60daa49bc83d0daa39f40bd81770f8e06242078205012d24ae555801300322964003800502ea05e44958a8f025600d4585811f023a0a7449a84a7151e04ac585857906d205dc2b9836d16b207b41a5893716de03bc262849d132d24ae002800715560064009892b006a2a1a385cef90e1524ae58d883d06d205d40bb836d02f22974530892b126e) (ReplayFast.packedGroup 6 0x12b437a43fb8ac2054c3c887dd070a0fec00144eb850a23f465442eb98fe22dc48c82eb09d624a4431892d089211f42468733125611dc2628c4a8e6703ac23b8479094e13dc484817d1cfe15840a9820d0f5e1ba4399842b18fa251620984069277070c4164919923222da49bc81d195124d60be87f90de924c640e8ca2905b0a7c0d3882d063124be570848d15891126224884d1955112623f8448925b32942468c528e67161439949138dd6119a275c8b702fa0bac48c847d10c6213449484eb1956244c498892e9227175465944eb88fa1234496848d02fa3154484848d0ac213ac3ce83a9078e312c4898bac9267150c26a4931894e12d423b80e918d524be2c28e7f0ac2054c106879d0dd20eac1d4842b078e2ee4489873318d524b625384b518aa11dc495c0e9189524a665b848d18b9249e1e283831e9e208a492c97d0705244e074891292370be43f24919903a31f2489c5871223004c74948fb802601123fcc17d0ff211a2477c1c10f120694467c20513a5216e40e8c968beb0f142fa44eb853e05fc2c2856102a613ac3ce86e90d6e0eac42d878490c7218c64c48518a3a0eba096c17d019e04b43ee47f98f7639b437083848d2b207465944a3804a0f7c1dd42eb85d6128c63f848d1899128e63f84a30fe6233c46488510ff2161420986fb0d521e343c7860d105218642f68621040a199c10082e50d2a1adc63c8e6918ed20de1c283fb08d5128e46784a30df631f2251c78f1d2211ac27d8c828943128c2b684a08bcf0a1473e85b10ab6179c41b48b7990a23bc6464841830e18742de43ed878a26d41f6838285d722dc1758cab15c21fcc42042eb916e0bac47d481d8baa104c06742eb8fe60bac2468ac5103924262ea8c58903b050413c881d04f50bae3f9890905d62322484c0cf08261fe66548add1081177e47e85db070a1e4c3c787430c32265c0c445db8bbe176c0c487f90c4d23f60be8e7f02a6033c30c87430c4e179c0c442eb85e20baa47dcc8511df322c0bf85d50ac21e4443386fa91d328940a948df990a322c0bf88c4916f22dc467c2f10fe60baa370c3f907fa1b823fcc6190e7d0bae35d82f90ff20bac35047f99d9e0be411d87f904ed23162ea841313d922de45b8c99197205fc27d85d7118a104c65948c58ac21ebc3c88e7f1d22101c51b8380916f231445b48cd878a2682462c47f11920c940be85610f220e0c73f8e9113722312464c5d70baa32d2462c17d0ac2033c3ce83ab095e104c63448b788fe3214648889982fe21ae27d85d70fb921a60e183c502a9219e2468c4e90c71234628485d878e07040aa42f184320bc242dc42b044218120c8c1910c4911262468c54828303ac62a848d195503e624682851cfe054c067860f0e86103c07c855b02821122428ccaf15ca2102426c47f0902316a420c0eb0fca09e440ec2f305da1fe615483728fe7084c3f8c22f03fd1bc603886f08a1300b4284473580e21cd23e6c02b140d122e0b9848a8efb17543be47b986ea24da3adc59512551d5e19c8a088e5f01c43ad445388a2114a368ca3b0da11c764db89488ddf08ac49c46cd88c627aa09ec013027919b62c987cc88e71674239423980521c720f9c595047107c60f9836703e10f8e1f1891289c31384336404781d2011a35ac9db04811a4607389348d1f05d44d8468b846e278a1ecc5a507b106be01281ae864b039c192468586822972337c4ed14b114fe017853e8cb716b445b44d78b3e135a32cc3491275195e2d689c489cf139c32c457788c615da319c0eb08ed15a61718568867b0cf45194607805a1ee206ac52f01a917e637785bc8beb11fc41184ad0ead17be27b84a708f517461e583828b9305fc1e281a70e9639543ce87911d860e9c1fa837e83ab06dc0dc81d703aa207229bc2ed052609da09dc2df0275144618f850b8a4e136a284c2b10a12295426c45098562039c26c827d061e0a6a229c56f0aea114c1cd83990b26127a26fc49908ee001c78044d981ce09e2204c50b0ac614221f5c4830fb90df611881b886a712d41d44325856a09e2186c52109b10b1e0b882c71e090bae1b185730a650ba611e80c0859f05d40bc8005000e047a164c6bb0d4905ae5978b25028f166c3bc4131898611ea07fc57d0ae60dd420f40a3852e127a03ecb250af215f437683e9013d01de192817716661754088807702f604c458d8559155601bc07f8147167e1a8c35385ed0fda1fc472a866f0f5e102403e842b02ea028c2e88acd05921cba0a3c2cf02220da41b1836d06b605ac1bc8147113105ae088813116362ccc2ea883d0f9e1a141678111166615ac1ad86a907d62cdc26e85951da503fe0bb817b0ab22aac03782cf16661754088807706c615cc0bc82e901fe244448c884d11de14dc0b582ff167e0bac35286a3014214cc48485f71d8d03fe07f8035002a2a1a174c83d0bf105ae1b1857302f21a1434784db123503fe0dd817b02f200d454380610016003400f8025061a2b3459380ff0eb504c6167817716661754088807714e605ec0b583630ae605e40c082e90a662cdc3518b3f0d5217b4502894511be246c4e187f10fe60c9c17f8a750f221d0c59283810ab6061426f82cb02610ba60c082cf02220ba43518b3f06a62c9453a89c113861a3c4de435385d21a8c59f82cf16661754088835306fa)) (q (ReplayFast.packedGroup 6 0xf1c42e81551a5606ec4c1415d82fa05745df81c50b1e334c66a83c90baa235434c41c5999a054466b415d82ba0e940e2858f020a36620e2c0c5074a35ea0aec4af02fa218a0a8c3c7027b11fc39e4105879224844c48698818b0f1c240873c807b039c5e88d29199212bc005812b027a10b46ae8b1d1632120c23487bd0f7616fc38c8713020a041c07b8151065a0a741408283017a057412080c5153e354401e81c5086104f609e8d5c827717ac2b185670aca106c4ec806b81ae002c003813a807f039c075842b007e01ac2c6859301720d543df8d8d07920e9c3ca893d1cda33fc40d8d16927b24dc69847bf980630043df8c0480d700fc21580e701d601ac1aa89311a6203ac66880eb126e24f42c78d8c926b0a1449a493d825603ac6c78d911aea104c49749378792262c4904935878e290a498c0eb17b124b617c820086ab03ac6ab406b86aa24c201fc03f0856039c035858d0b2602e449a892d126e334c6668cd50f7f104c3df4937895e24dc6bb83c70902253249acbc901f32efc2578bd517b612041e2894c80d700fc21580e706aa24c407c858f126a24f40be8d351a6617541e4806a927b05f449e8cd50baa235448c493d874a366449bc9211312246249acbc902fa2efc257886397ba218c5ef413d890623b207cc0e701f204f4496cd2d078e32ec2408924827b04f46bd8ccd074b04ac2418285148e24f407b413d895e0f1c4a6847f0902335a07cc13d02fa001c5e68bcb179e2ef42ea80f8827b2f542578bdd11462efa01fc42b01ce00fc2c980b917a204f469f8cbd090224b209ec4af1aa624b41e38481074a339c3ca84131cda27f205cc9310aa6059419d80b9040500fe49a83551262354c2c780e708562f441aa800b0b0a08f43f980bb14c6031411c8d2912321e5437b8d59079200fc020812b038e337209dc13d0276019249ac35506f61cac215892d17a224c600580d70c6924be142848d01ee29041c242f18392248417889b2925b0f1c49248fd8902072409583cb0ba219ec02145eb801623f22dac5b50bd523662c286bb14522362490c3c9039227e248cc4af0755242611e81fe91db12bc4768a4691fb035c73b80bd068a059246fc23d1ced219e11e8ece825b03ac63c812d10ce164c63a486798ee31c40738c6102fa12bc63e8c7f189a218e2ea84830de904b60758c7918e2039c096481990321e32096c12d0b1a05f44338863194624a4629486792a61204625486382fa218c25789350efe1204484486398ae24a4658485b89021f8e1e2873d87061aae7a7869887db0f140e183ed119e1f8a34cc4af075114260058585046e142434bc2a503711a5611d83728a2f0a1428b466b85e60dca04ac21914c9024604880950a5a3c3a2f6c3731e1215e426744878a8a252a242c587131d109e2ea8f2682830bcc13e833f040504b60a08427025911260bb817b0121109e1bd85990b0a21dc11b829b03be0a940d9432f8c32189a18bc47908f6138c25242f18cd61d020dfc2b3036506f618b8426825b05040968449125a31fc43180eb10ce0bc42438485091a05fc23e847909ee11dc253827f1192279c73f81530ac239f40e886e90f3a06240c383a9040a06f40df83c107562324197453d8d521a5a221c1890bda183439e432f840207fc17282211ca2317c34c86970d521b1429e832f0d562b6c2214449889224c46434449825a050446f827f0d2a216c42e85df176e112446482f185e20a6c17c82d11ccd11262ef817d002603e462c412d889204b2175c33f006d04b60a088df126e09fc498885b10ba20742c38bb7002604b402289190ff1084e4d3838482830bac0a08212909b1e7c1d445098016161443b82370fe606e4101833706e50506224884d125e050447e44eb8b0a2522189c3131e1d084e28484eb05d603ac3f28279054a2484156883d0425252625b821d08ed0aae01682ab13f606da499c5630aca1292284c2eb0a1213aa495c477129211ea284c50906f603ac3f28279054a254419b857904251426284857901d623f63f28279054a0cdc109450986f6161428485db126623f2490c37b0b321614284837b125624844a8c63300a6252628e84a4924303ac2c380310022004c13c829d0fca0cdc15282130ae615f4490492b896e0f7432b492186f6129c25e84b7094a0ebc23c8ac914fe2b1428d871a91fb03ac029847909c612942b184d484270bb453782128bcf10fc2a2854b00a5084e17681ff04260dca2edc0eb125513ae17588fd12a2179c6558c550bb613aa38ec6190c49179e47e869511fa0dec25085e68cfb08dc38e45e786f616642c2850912a6161462682850bce1e4c3c7867d1d2203dc234812b094e12c44a484a31775179e1428031070a0e0c1df8657094e11a43dd87130bce03dc00981e11241179e389828501ee179c0958bb692a30bac47e8955126d176e1428ca90bb60e143c9874312a1255617588fd1262161449a850912a720746344935895e24d24a8c55b040a27ba32fc6bb0cbd25261598277139e3b6408189589233328c2578c6891fb246464485851292142447e494986f61662495c2b304f123f66318c4f1916104c38484a7096223f464749199912321c2c28c4f1232142463149298baa3c9c3924919895e1c242098c8a91fb161432b85c10566198a433c867191922de07582788e67) (ReplayFast.packedGroup 6 0x12ec000870e897712ec19dc33b00d6201c0bf881286770dec19d806b007a050c403c071100d216e1528372906b1d2c0d344bb80d612ec2b0414382fe05f46d6406b81f601ac0a188348e1f104c36b41438baa165466b8143027a31320a1c47f0b0a002c209870e80d733242ea817d082620d4401885b06f603ec2c2800b12a231342da88010f2201bc40d8381181e2efc1df814300d5216e2ea841310b6335c23f80cf1991216e30b896a906b00f46674753925a0be435182050ea5204e01e88d51ac91c3e03886d78e1e129c1dd83bd077e10ac36b48038b0a002c03888008bbb1f0c40944718b0a002c3e2879308e112ee240858500161e443e1847190060e0a19dc00712fe20d442e413d801610ec2a08429047a030c19d8a5a818b12ec1dd403d818a00f42cb813d12a905460738cc0827b03144ae80e7018a34d401e80c501ce32ec2c885d508261c943c88d33078a1584238817f12690316062803d0b2e04f44ad414f879204ac0e38042828715b42ba841f083504f606285dd01d604f420985d5018a03ec01e85950b2216140058d911b1a12341e2892508e210ac63c8541047a0bcc06189af02c904f606280eb19a1031601e8181018a2534062803d0b2e12bc09e8143090623b42ea842f0dea05fc4974143818a00f42ca893c827b00f42cb8ccc818b00f42ca85910302053c489813d10b625e40628142827b347409e8d24829f00f42ca8591029e12bc451414f99ae04f4669403f81d6258a01ec14f007a00fc0738d42829f00f401f814f01d637320a7c03d007e2534673885b090225e40a881438286105446f403d807e00f40738d34807b00f40a745dd81d6363a0a7c0eb007e363a01ec17d007e00f40a785dd1af21fe62c98d9e8bbb120c43b840111da1f142018002829f00fc66a403d807a05f44bb403d807e053c2ee817d0742335443b87bb0f8a39f4001855b00e201bc102803d03fe08f4604414f895e05f466a895709061fe4200403f807e039c0a78d288fc3120c235414f8baa03ac01f8d57199212bc0a7885b12ca357424188ed0dea10bc0bf8920829f35642c788a31aa500fe4a9895d0fc2164c4a980e702fa34dc65d8285090617540a7803f040a13ec4968d3a92a70e844b385d512a6044a4b0c2d70a31246619d81648fc324643f089548ff7070c3fd495581ce34b23f0c7e112aa2576075895c92ab05f44b847e181ce104c2ea8961078a1f8423887910b6a24d248cc5d5123203ac4aa8d74923324640be83a10826050c0758cd1091a3a6c4a9c07100de00f44a94143895e050a48cc91901d6259c6ba4783885e1e0c35949678baa25560be8401895e100248cc17d12ce03ac4b78954880315843ce87c3123211b420086e4930735d40748d2c8bbb17742c9858f1c9126060f0898292ff142442e497d92fe16444be497f9ab216346ae497d8b2a36624bdc9ff01211a661e2869891bf23b4215842f11be16443f1897a91bf30c45f788df191525ee6038c4911be32c24bcc9790b22165472449799bb216346ea43ff88d60ffc1d34977878a12bc1788975080a1dfa4bace5f0d3125c623f88c492df24a44b5ccd30b1a335a4b4c79d0b69259e2ea841312e525364a68d5a92cb16542c98d5292c7039c6a049619a6e1634699495d81ce34c24adc0eb1ae925662a9816492af365c2c68d9e92ab36342c68d9092a703ac60f4951989a1aac665494d8b2e35e24a4cd5d127b165c6bd493581ce31843558d2a92631a6474f8a46827b0f1409e48d58b0a002c46a40ad80c202b4033485d8b0a002c42e492f9ac61aac63a49219aa21aac6384913890211fc69243a589020e92483c2651e0d23f6240847f1825235611b81ff031e06d243bc483148d218e23f89f490bb08dc43b81ff036a098410f48418e9639423dfc48d050a177a39ec993030d110e35384428e33199c2de46ab80160a022f5c1c3030d1776715858d1c4516d60e187410e9606160c288cf13690fb606b8060874b11fc68f43558d7617fa196c27f030d0bc62578ea10d3104a609480f6850324342c28235035a08e44ea808a84830f145f64193836a06e416981f682bb070c4d9413b83922102096c5610fb6279c3c8860d1cfa16d41c04105863e136a05cc2850906041201fc46b0fba064c3dd85dd139500f6075812d007a00fc05c858d0b2636046aa8bd7199e039c6b98d2f11fa360a05cc0eb1b02039c01f80b90b1e35545eb8ccf027634ba0aac71f136504ee0958d871b060a1424181c9020b03dc48389b2817335545eb8ccf1ae6361c697812b125e104c6c2403f81ce02e409d403d825a039c075803f027600f4082858d0b260d545ec8d8d19a205f449e81550b7e248469841558f161b641fb89fd1ae9041607580e71a6203ac1aa8931020a163c6688d9105e23632082ccd11aea04ac49a8d9081f30f1c4b6403d81ce04b401f813b007a16342c9815501f234b465d80e709022c0c69983ed0d6a34aa07cc58d0b2603e40828ccd078e334c0ae8cd4820b164c2c680c5020a35da07cc5930b1a03e45df84af0b262f540be848117ba201c20984011225055669481551782339466f8ce707920576355881a82ab12bc0aa80c51aa505565f388a317dd00f6073803d02ba32ec0be80e7179205542c78d371a6634d40e485d502a607163a189b282ab34dc69682850906))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb342d588910aba22c20d8c0350916213a0afc22f110205fc121886501420cc4111837102e60d8410888750dde2b4c0af8889057e1114218415f90ea08bc440817f04862194050833104460dc40b98ad302be09b44428303058a10c20afc22f03f5045e0dd822f11020d84121817d02fe057c0d88c85042221d4068886515a6045a0d8c22f11020284068886482bf00b415881b0822f111408b40d1845e22041ac81691086059c45a85310aa6153c21988a5115a034442a411781f605cc0bf80a10662088c165876506e2213c340843102be0afc29d8889022e22b2245c03300723b74448444586160c2417ec8b310fe2152165c17d02fe00d4165848b03960c0c17e874f110a2234742826d05422222219c56306c23c3a068c445048605f40bf80a5066608943b2866100aa1a0c41c80d108661ae403a84ad10ea08446444859929236ba2a8c35902cd14e645685390aa205fc6b7455182fe08dc347888110ca092419880a10a76089c330880910723b3445a8551121914e6456805302fe229429c8953046e1a3c32d888110b221941248ca7195a089c25787650d0229424a9cc9b085e326c6f98c3b018e3c640128bfc929312b40a14931882636aa42dc2f305da20f44f8885b0c11243617982f909b9236e0058005052e09e43adc75b04f523360058477000a164c05b44e989e213a239cc5a508721ce2465c17d1199229e3e88ed31da20b5c2c785189147126423b40b7816e3c0244ac4fb0bae1a4a401c2d105ae18ea05bc39f016e11e2361cf010736138c5004427884e1b0a3c1c0710f05122e129848a87bb167c1ee47dd92ca25223dcc7b90df914562c685148fb316343ee46098b4e182226fc59309bd1b9e00b86e68947167c25146b591b61ad2348c02d0d21019600980d7003e0192393c5d50fb11c962408cce8dd728f42ff46ab845e0dca34cc6ab0d41168613486148b03013c0c943fd8c3e1c9a1fcc21713dd0ec60e18994827b006409e41e183c20ec2140c0290501022e01485a1011507ae0f5801503390bc617886d70902204c3c68001001e232c17b83c507061e3c7488ed3126a23121fac0e71a550bde0738d3283bf11fc3ac408b921a08d4045823903fe0bdc0ef898685e30fe425782f109020fd42c086e10e110fd61fc82f1090224c41e38a470f7a396c34c84af01f6204c000846506f60fd426986f5000e05fc0be88a709421bac5ed8d59100635a21fac0010dea003c0bf85c3149635a2178c3f900020fd42c086eb19a60f144ba840505e10fd61fc84af01f60fd4409846506f60ff4269840102fa332417c8cd5108e104c211889487fb0fe42578001001e170c52588a30efe334a1fcc813199e1c942c083fd07f11c964098ccf0902254c6c484b108d21eec73687251b09254e4098ccf090200040078953149635924a9c17f07f5232e00086eb801e232a1fec481080a0ff437549518cce1732479c4fb11e524f620c8c3891e723cc37d4935895a11a23eec6730c7114f62e9853c87eb00040078ed307ea00040078ede87eb0fd466586d702fe204c66d8ccf0bae10021fac3f5126a23140bf84811026362425787dc926b05fc24080e7102624d449e84ad0fb924f64358d4e926b05fc24084b10fbb1c2437086f487eb35bc073893508ca120440984d307ea119420480e71a96351427d85d7095a22b43ee43f58902204c25884690f7a396c49e848108d23a44232840907ea0fcc4568e7e927b02ac6b249358e1235bc2588d2a905b12c4416492f82fe05f46d943f9800612043e2879302a6243c1fc8384924b05fc0be8d50855f0abc3694921891a1d72375c6eb121d244e20a8c3691db175c6e944bb8b5212ea46fc07118fd1c6613f87190c7d235623f87dc8cef1ba43a1818487db002c00383ec87bb0f7433b85c6888709fc22148c581ce34e2451c17f199521760378c18906f039c69d467b8ce618fa07bc12b04fe03da2e8c3cb038e174433d89f89033085c0cf46cf8ce61972288c63f0a2218ea09eca13042e112208cc11902790b76320863905ba1b3a409c5a50002201e007858a90070764469408f8b52162a000c03d011e00043c6c0e71a5d1d4e2d8875c811f000404786d781ce32ea047c00101ce34d4073800112ba12042c285d508261c943c6878f0f5a1834748808f09ee13ec3a98d3a8a13039c694411980160462096c419040e04b208cc43b047a10a408c80c2800303ac0008cd10a1200046ab80011b1e165436b817f0002364424688c48eeb0f2c3e346d78002359c36b88d50a1200045a3867c8daf000401e8deb000200f428488d51b8d142600086d701d631e428480eb0ee91b5e00080eb10061b5c6c7480381d600043bac03d1b011be620985d50df11cc609580f68e1f130c1de46f98f221ebc37c83808daf05f42ea841310051aae290850288e31e443e18836867720641c24001800211c419d86ab0b0a1cc421d8c7c8a1303ec09e447180020cec36b859500e21614489873108e210ac001877502fe20f461185091ad51b5e19d807100021aac238800302fa356a355c0010902335225dc4c913b90cee000803d1b0906160e1818480031754000408f8016023c203406b925a3b3c10282211321000619d806b090200f42c2800b097605fc00084130dae31dc3558d64897724a4035433b80d6120419d85850016) (ReplayFast.packedGroup 6 0x15602c82d310de020c440824705aa213c0b882d711621b2415d826d110a0be401a809d02fe088c04d8371116610c406a830510a9013601a823d00b20134136888505e60bb401a809d107a038415a82a906e607fc121883d02fa05fc4c3826304ca21bc42488af058a06c422781cb01a601543aa40e191020164026826d110a0bcc17680e1006a027441e817d02fe36dc0ff80ed06e60ae413180490236014c456842910b103b60be817f05760a9c16b82d505a634f4458884f10de091c113876109121da40e581cd025619a414540e3806e0802070c6b50069016601a86b500b22492068c43b0185020e11e803480f30bcc1014059911200d404e883d02fa05fc02c8293051e0a5c11688811d9e0cac03c82230ec21224323808310de0afc0e581cd05420a8c01985af01f6191409b84f9109e22c407e80e0819303444324083806a20f4149828f045a062c0ff4079848e0914437818b10e90166444807900b21d84041405980b2213c444804d00f20be444282bd02fe191c151864501920b8c08288b101c3219432480d18cb222d2064c889009a01e40bf8885057a191c15080fb00b2213c1798537107a0dcc10880c903c604da02cc889009a01e41798885057a14dc01a809d107a05fc0b88059045a0dcc44082430422088c43a80c906e20c0c13484310d9622ba02cc889009a01e444282bd00b21dc43308083806a02740bf823d0452220203cc035065608f4440405985e605fc08282a110ca03ec08081650a9e22b2026c541006b020c01a8537006a22240418059009a01e441e817f01a2223419180e1051e0dcc1a2834710ca22d40b686c501c6213c16080fd01da0a82071c6c502da2224446832302fe038c45882c30c920a8c076c76d1d0a18c4218811706020bf2071c6c10ad1038601a827701a300d4041804d00f220f417981f906e60a3c06481d705be213c03c883d05e60dcc0418035009a07e414780c905c222c40f3888510ea0be40bf80d10eae037c424814b10aa01d40768c1081a322140bf85950b2e09e425980011166186c6f240c9832e02860038278806b020c0268079107a05fc19f80a506e60a9414782d705aa0b4c44288b1109e21bc050888d05f207e40cc81970b2a006400a84b301be22cc424861b006a2fea050c079009a0cfc41e8083014a0dcc16b88b10d920a9c0508865051e0b54427888500b20bec19382c70c620b9a052c2ed1135028619f8160813705f4183861b050e3c12041c925046e013202cc04d04760164424825310de093c43a8083013601e441e8373043205f463880c9182d026e0be835f05be0b644278885199203b40788855115214a47874083809a0164424824f10ea07e412b88af04a621bc03c883b0316063c10b87e501060b4c17081e9111209d44588f070be23b4c07385670aea22d426886490a71020e02c8849049e21d410a804d00f220f434a4059809a01e441d883d02fe020c457825104aa21d443780a1042a062c0c68217110a038406f856f0ace016402281e703b2213c0b183730136219419f8855111203b407e8cbe814301340fc883d124a06ac11983b504ed020e026807902fa05fc087846301c2020c78382370be6135c42388a5028610bc6424083821e20ec03c846301c2004c022804d107a05f40bf82ed05e607e476c837310ea2194126886f00b20b4c0ee81e7109e222407e8d3c809b2204026824b049222bc0418848809b22040688079107a05f40bf804d1092029443280a104461d84244864701c60bb417983730576041444482d305aa21bc42780350395041615d817f05420a8c08180fd0c8a22b442782e31162192445a854d1219038e440817f01a2013442480a510ca0284111875f0c620dc40b980791d9e20f4446811710aa041406a88b30d8e0c0421882bb01c60dca082c31d03f9038e44080d1014a21940bf804d10920284111875f0c62223408b885506e205cc76780e311121b0444680d511661b1c180843105860b044588569109d038e44080d1009a21240528865014205fc1568c72814b2204068804d1092080c0688079107a05fc17682f31db20dcc0b380fb05760a9c2a98889114a0a8405287710cc2088a068c333066222d44218864809b22040bf804d0449020e03c8ecf107605f40bf84630d9a0384783859b13e607fc3d282171b6a12cc6dc892f0d5222ca026cecf06e21fdc03c81ff01a203840438083042e086444b8855009a0414457404d81c605f40bf86cd1e0e24bc0268930820b0dc43fb875f0c6220f436584470c16178445984b3020a19ac446811785fe0b9a082c16f05760a442188305110903462b7844108ba118c44b88af0c16178408288b280f3090c1b0822f00f22124135826304ce21bc06888650aa2210c2a9860281a321d4440817d02fe05b419882250ebe03443db8073041224b418583091166035442a40d1915e1b2c43a817d0ebe0dc43db80d110aa0c24218820904160b14166807b0bc622144588897116618a429a40d190ea05f404d852d0a5e22cc2f2830b041501e6117888106c2090c0bf811710de09841348875115e034443280a10662088c3b28055011201cc03a807910aa284444b411786b2045c0b08367022e06c40dd822f1102090c0be817f10ca028419882230eca1d8402a848902be32145d880d3039e072c4c2844d0b5e)) (q (ReplayFast.packedGroup 6 0x3b3c49280d5051e09ea03dc23700f50266026803509ee0be408786a280f73b3c026c035107a05f4026807b024a038445b8e6705e6050c04d80988287169c03d40e182fa00d4026812509ee03ac23d861f00f60acc15882ad054a029c271883d01361a2c070854b06e60bb435681fc81c3169c07041259ac213ec6ab40ed855a0ac40b240e193e217fa04dc23700f502660d983b503fd01ee492804d809a0a3c03d8099148a0b8416b80a105310266026809b051e00d40bf809901a60b4c45b80de8133013404d8099006a13dc0bf80df01d60c5a069c01d10c1026e06980ec813301ec026828f05760d7c01a84f702fe02640708217024a03ac23d80a70fca22dc27f84e70c3e052c24a81f905a61a1404d88311ad5049601a817f01bd0386070807b809a0d7c259804d051e0d7c26d81250e9a0a94050404d907a013403d82ed05e60dcc37784db024b00d427b817f0a4e050a03dc04d024a01ea0a1c0a701bd01ee44d84b2809b0584026883d147d013601a817f01be05840a1807b0ace00d427b80eb08f6399c2a5854d02be0d6419f804c82c3050c03d8035107a05fc17682f306e61bbc06f80eb006a13dc05382f3107a0bb41b982110aca158c23d854b0a9a0584252415f88f6130425f82b8828720f409282ed05e605ba092c2030b2a0a5c41e8125028609ec44d800706e608440cf4143824a20f417681f906e6096c09f412585e60cfc369407b907a01ec108821506e608ec03c407b814a01ec41e86ef06e60bcc4d5407b806a13dc41e817f0132037c075847b014e038427183af00f611747878559084600742cb817f006a037c0758379107a2854008407b81c23c3c0bf826f00f6382461e85e5082e118c09240e1806a13dc0bf80df014e03ac27f852904de35c403dc17f1ad63064354807a81bf359c27d8d70814f03ac23c409982fe35b201ac83d02fe00d407082ed05e60be40a1816702e20264530815f01be05cc05383730422062c0c68c391c0e379420c85e504d604920c6c16701c20bcc176883d014e05be1b9821102dd062e0b380e105e60bb441e80a706e6084417c8035061a05be50b813e814f038417c82ed006a20fc0b3828f006a038417c814302e6057c06f82ed013229840b8817f031605bc45b81f905a604fc0538e0682e705c44a586fc82df0a3c15d817f031605cc45b833d05a60b5c153872101362914703893d1bc9026e44f8853110621f4450886d113a217c363816f066a091c04d418b82fe141428e81f31872381c6f2841901c6224a06fc0e105f20bb401a8617061a0264530814302e205fc0c580df031a063c03dc857113e01ec43d418d81be059c01a80e105f2050c1768617061a0bcc41e821106e60a3c4a58409116e066416b88871156187445d418b813205fc60c40a7806a038417c8143014e05c450d85e4813300d407082f9028605c40b382ed042e00642918098824b21cc422885281bf05fc6b540a782ce038417c82f305da00d441e817f0812062c1b9828f116e0a946b5816701c20bcc176883d03160dcc01a82f908120a3c45b82d3014e07e40cb8019027e0c3409282d7054a06340bf80df187630f461a8a351871037e07082ed006a059c179883d03160dcc17c8409051e22dc16980a703f204fc152817f1ada0384176803502ce0bcc41e818b06e60be4204828f116e0b4c05381f9032e00645308015027e0c3416b82a501be066442b884b00f61b4422e889e833305fc0c7c6a91ae1037e43888790c3621ea053c0e105e60bb441e818b06e600d417c840902ce0a3c45b82d3031a0cf4053819d0b0a1812053c0e105da00d417c816705e620f40c58373051e102445b81ff042e0a9c39082a502fe001400a80c301be029c639418b8316059a0c6c16701c20bcc176883d006a0be4204817306e6062e10887f082e70a3c15488b682e3147c283413f852e16540cc412781d618dc26382b5064a049c09f812082cf24940afc16701c20bcc01a883d067a08dc2d382b3036606e4005815f1335059e11b816682db004c4e4416781c20bcc176883d0b4e17fc42d89f100160dcc15281b302bf0b6413c4143806a15142a3868b01c200d42a285470a86050c49280eb0aca0bcc176883d02be0a3c14b8373125608440b0c01d0b2e059c0cd415f81d6159417982ed107a22dc0af816105a60dcc0b3c25b04d2180a0b0c1990b2a165c495415f8ace07e4108804c81a70bcc176883d0dde0dcc15282f305da20f4377837303ae0a3c069858504f2001c0ce40d3907a0bb40ea800b05e609e414780d28287038417c84090069046e7338a6d0fc9045e01b892c81c3202401a820301c22492087c31f14c904166ad86a91ab9038641e80e1046608ac07680a506e503b614782a504ed038607080ed01d61022076c27b107a0a3c100823b006d038e0718de11bca120c67640e381c620cc67840e3891a12046fd40e1907a035413d827d051e0cfc07140d5907a226c496821101aa0a3c14b87f5068e0dca06ac007107a05fc13b833f06e60b4c0ce8597010700046b14059854e0b6c08e405589a6134427283b8809b1814301859b1e0d00d601a8541009a016401a808300a9034e377837281070bcc176883d0552020a064c0bb12b202fa02ac2f305da013401a883d00aa020e116893906e5015617c80831102015419983310191) (ReplayFast.packedGroup 6 0x31e03781d6815301bc2ea86da814715e42be83ef11ea0fa204fc2f904f9027617c8e66809305ec0ba8634807315ac2b98506806b00e40778035077e012404e809f05aa004c552409f80722a0a04ec17502f2039c08e829d00722a1c1a38035077e1a441b4817b06c60db41ad817905aa01a418f8009002600540dd859b0f4a2ac40d38abf0e8a01ce73e89b2809305d40bc80e7023a0a741a38035077e1a440bd8073009201a418f81bb034e1d2c32181ff047a01b40eb4049950e00e63488b21006a15e40bd857302f202745958049037600e401d81c116362bac04f8b25093a1204461409f806a0efc2bc857301a6028c08a409d806600d429f8b270dda0f240b54049806600d407385790ad605d40bc809f164e1bb41e48b25165e0dd42c7809d0092170c463404996560a7415a81a716761d2c25687c30091027604e8b2a813f2cac073817502f200bc08f811d094e0a740d3874b0f86012404ec4f700ee0be427d8b3e809311b45954035806a2b340ac802f06ee02a40738049002100d60ba817901ce0564017811d053a047c25382fd0a7e02a404f8691013a01b45908b2b16762aac5758a2506621f1440a803509ee11a432981c100ee11f424084830cce09b459b87dd0c7d02a60548b2701ce0ddc0178011003605e40ba811f094e14fc0908b2a813f02a407f80c7059e004c00d84a715262a0c547853f013e2a5a07fc0ff02b302a459340ff81ce05ec0ba81790a7e00bc08f84a701fe01240368a870dce04845b98ab7082a0762090caeb164a027e240881e809305d40bc80e7005e047c29f837702f615f42b9820b00920eb41d9809f060207e403a858b0726108207fc0e7005e0c1a063c0e702f605dc04980ff002201140178a92817b11f431940a98d22039c0ba8179164202a4543802102e6047c14e84a703ea0ea41828b250f2a004c7368aab0702106459940a982b22cac1bc80e702ea05e405484a70242047c14e8027159a02f43a5879d059502f63488b210faa02f40d340a981521a4459083a90f3e1ba40ac8b2b06f20d2c3ea80bd83822cbc4708b1a81531a4459080bd159a0ea412487990e0a1e5473e86f702b22cac073817502f20a7445b811d04fe00140c18aab018e01040d1842f015102f6073817502f202f2124c6911642039c0ba817904922b3405ec027017a0a7408e42498f3e1ba43ca8e7d0d222c840bd8177013a01b42ac88ef1635056612483a101ce1a442bc856b02f605d40bb817908ca1334463811f053a009c0108b21150e2b3459d84ad10460d2c3cf81c10dd22c6c728855902b201b4534424981ce05d40bc82b502e60924543433d8382061a124c0e7067a0d1c3ca8e7d1cb60bf40138005064a09fc0c1806d0491060e0bd81770ab2112458d820503050d1e3488b20867b05d415a81790fbe04820d2c33d03490d0e0bd81770026024a0eec34303ba2d7a1a2c79b041a0c62191cb5b06462a2a1a1c1c1038e2d2219ec1d70e95060e0e08182866b3a4411f427183ae210205ec02702f605d4024827101790cce72d822886630c2423642d582f605e416a432b813e01d60bd81770af6250c46b8075137d0c9e1c8847886470f245af431f86d205ec1b681790042234218ec98d04910c5e2c9831386ea3b4a186c3d50aad0c2e2c787aa8613000c3e2430786ee0042182c17b02f2018403181bb077e0d2a0fac17b02f2005c030806307ca07d2181c00310990c062b585730a0601da0a5c41502950bf60ba817905f9088e20b822285ff12bc25a8b9085fb0ad408e41f586d205ec1b68179037607d4396834a85f70c64175c20d047d09c6110827085cf0e9c001879e85ab008403142cd82f605d421d8776859710bc1d3414b891a075201ac0350295026e01a809a858f00d421342c5806a1cca161c03507f50b0601a88e8857f00d443542bd806a1dd215dc03511a90ade01a87fa825b00d409642a3806a1002150c03512e50a6601a8928851b00d43bf428b806a0faa143c035051909be01a86e084d700d43e74265806a1b92131c0350e69095e01a8e5884ab00d44e34253806a1bd2128c0350dbd093e01a8800849b00d44e8424b806a1df2124c0350db1091e01a86d4848b00d436e4243806a3ab20a9c03502a508fe01a8e7e847700d44f3422f806a1f6a116c0350ac108a601a8ec2800700d40014227806a3982112c035070d088e01a8e7a841705ec0ba88c084130dec0f5c57d0ae6107a0f3c2f900ed07760e481c71685046e047811a83b300d43e341d7806a1b8a0eac0351d35073e2c881ea839b09840fa41cb89de04e20dfc525093d02860eb828f014206742c281b7001609e20d9c3c90b7a22fc1d441b18a520c4a0d5c2970b2a18fa0ccc5ab037d063e259853309fa149c053418d806208c40da82691431062e18a817f896620fc08b84da82fb17fc21c84dc81cb099c0724173804204720b7cd8109f6362a0b3c3370571058610b81fa82bf08440f1819a82970d7441a4143852e1d6a08bc49708f1043e168892d05d63b3a07bc23f056d038608c801081ab167c2c5409b81d61c6c756829d0c1e03dc13c40998a3a151c1d7407b84761aaa026cd7f09f635d201ac099009a00d427b82f90d4a20f403d809b04ee0d0c1008a4d0405026e0268ecf00f6013401a84f705f21a9441e8347022d01ee03d804d05f2))) (q (q (ReplayFast.packedGroup 6 0x67c0ce82d301f90d1e2ce86ce86130c2423442d18b460d52100c5d3047e074429e403785f209ec13e82d1040600dc10043439312010a19dc3c717b90ce619c83c510490ce63b18d828657129c471838282e711dc27b817281b3175420982a08127036404943278d52203a183c4c5060d0c8e31283218b6208ea03ec07d08f50c7e11b83fd0c110c1e23d802f00f905a60b48126860b105c143416586920592134c26906030b4c04342ff8b261f2217ec58f061a3a3c2e5800505c21dec3c042e9866e03f201ac03510210b56038825682cb15540b2407788ba01da167c30f0672021a166c333104505e624c81788583115c07242bd934608fa120cbe904822f9a15ccd451a9212b46a342b786660e9a139c2291cb60b041fb83a684e310d4046426d897a023209bc2db026d00de19f8036849316b432d89cd0a8a0232113c03d0b15086e2a4854f00a5082629783211e1d07be22883e1073507b62a5839b08a205ea0f3c477090e11ea0eec4fb04ad076e1e2837e830701c42178182816f02dc23b40098012162a0a1c1c714a500d601a814283b300d446d40b7806a02da03dc03500f505ee01a86c282f300d4466410f806a043a0bbc0350cf905d601a821a823f00d43dc411b806a076a088c035133503f601a8986806f00d401b40a3806a12aa04cc0350799025e01a83b4811b00d41d74087806a0dca02bc0350a3a16141d780990a8a199402b83b705ae1704315407d806a16141de8545139a11dc275885080ef021c51d4075870a01b6736823a80b710bc78f40578b52197201cc597071900d602b8b27023e15ac2b9805b0a0e00e42bc803500ae1354029817b02ea0bfc59f8b3b165613ec144833108560ba4338405b80fa016c00d8097081e219c02b8039023e2cec5938b33159a12d42ea872e80b7015c01c811f00da2cec59384b5044e10bc03a405780fa0dd402b85971da9015e0bc807d02f61b9c01c80350af215ac1b4836d06b6016c268808d057207b402b80a300ee047a046c56b006a15e401c805b09a205e403e817b0dce0db42d680310f42023202bc56b006a15e4268817900fa05ec373836906da0d6c15c81ed00ae028e051858f0b3e0f543c082090b9a0014005830d0c5e09e2051c1dd15322a240e18a8a80af047c0ba817900ad01de03b810302023b8203bc11f02ea05e448180fd129d016e03b80eb00fa15ac1b483630ae6016c14d84990e05016e03e805b02f205ec3738039006a0da41b6835b116e0ae42d68031011b08dc0c9407783ce01f401c836906c601dc0ad829b123501de2bc836900fa016c2898375006a0d8c1ad85850b5a046c15c869b116e3a0414d405b8b3e1de201cc07d0af20da41b1803900b603ac03b85a90986014c451808d05361f9434e88f503b1023603e83750b521fba03bc03900fa23d402d807700fa0dd42be88d91da501de2be88670bcd01d64338acc80db219c03640638ede119a02dc0390ad615cc28181e680930dd42c5403980fa0dd4769856b0ae6141c024807d0b2e163c01c836b001600142c9836902f605dc1b180a700a60a6c1c7838b098609e42ed809314ea018c14e805b04e201d41248322809315ac2b9850700ee01f42cb858f00720dac00580050af20da42c985190b0a0dd401a817b02ea0d8c1b6835b0092248c0158e630bda028c331829d04da08f424f81ff07320814207808d169a2d541438b4e811b0d8c2b9853306d205dc1b6835b02f202341d88b6316ca2dac1b28aec811b05dc0bc8b9715322bdc0ee8516809319c400187b1167e2cac59981110baa13ec205403980fa163c2bc83690b2614642cb8585006a15ac01c80770092001c07582730cc6133c16686091642023422482050ce2075c3a08b1b00fa163c2c982b7172e156c57b408d964201f42cb8b1b00da075c2da82708093012403e8375003611240468096809301f42c783690b2e0db42c98363053609e415981ef053a05ec0bc80490dce016c1388b21049301f42cb8249163509c603e858f165d092603e859706d2164c1b1829b023e05e41d881c3040e092457d8b9f02560a1447f405b80fa163c1b4859706da07bc2c983630536047c0bc805a809301f42cb836306da163c1b48593053609e415981ef053a00e43b980a3057a012202dcaa515722acc5578abf14f60a140e1812b11fd01262b9807d0b2615e424f858f06d2165c1b681ef0ee60d8c10f857d00b6109419581ff00920c8c110806d04e10af603e8375014e0e54008424994f6081c54e420b800e0c9a031c17b02f201a41b580628413167c01a85790ad60da41b6850f09a21734251865703d907ae253805280fb07ac03e41598ba608b203ec07d1649025e0bd8177012501f604b82091556219c566815906862ccc0888071000a01f42ea85a5049d08260378415012e000c3d881e709ee102c2ea8b3283b3146432e416b8e860cb204bc1d9164a025c5558b3f02b205ac2eb8111000a2a1c03e82bd049e167c59740978a3601dc0bd817502ee2aac04b815900e207e400280bb159907660378b25082a0da41b1836d06b6076459f88b90bae07d627d825083b315ac2b98507014e11f40ea41a389620cc20c1c5d713c105ce23e833a82b305ec0bb815882d708241a141598412024a090c4a70c65047e01a8b02822b395411440ff8826093a077c1d70b69) (ReplayFast.packedGroup 6 0x12d41a2876a86b3070c126839c82d705ac13c413b8b0639f41e581c90276294a1a7c23b02a639f43748187034e09fc14e88b6865711341a78766863700043ce879106560ea2177c383017b129c05e41b3839206ca175c5d705790b9e38085dd0631015635b8054859301c421782e685670efc1f7426980020baa118c5b50cee1e743c882c8807b0fec01e41998baa1bec2098706831f03ac0c7831b05dd003615981991da6003430441b58c3e0d620bec585010e063411881b504d205f20ccc23700020acc0cc827904fa0b64179811086b328bc1de4309895a120c1844289885e0a22175c4c300f9093e2c2824e85d301c4000826311ca0752164c91502a50a0e01682b10485097612280030f5a1e4c3934243800216140d7c25d04f1058e01380c282330b4c16c88b681eb0d640b1409783fa025c13d40838b26163c46c85750891015633482eb0ca100f61778279054a021a000c00100aa020c2cb8508800301540d780010106165c6644001807a015404185930b2e16140758d5d1aae120c00082c917a10006041859700aa164c6ae80eb1aae120c22e812b0066020c2cb80550b2635740758d5709062c7401e80fb0002161400583bb077a10a41c483d3071610ac08c8c71027223dc038891f122e091c12184690952104420b871305061abc07a42c988ba043212fc3d3096e0eea01ec0550106165c01e8d54835f1754000c0550002253202ac055007a333c02a80830b1e00f46c1803d00aa020c2c98d8704be070c0d7425f81d63604142878d084202e408083b1035f0ba46b24129821a129c094416384ce032202ac00b010611142c7858501ce03ac0b18ecf05f2097c164873908c201541de41638106163c17480eb02c6359c6c681af01d6115c668416385d2001c00780e101d6020c2c7848702c63674244849d091219dc0a980711191058e24382e9000e003c07080eb02c6122424e84ab8cee12962eb8152893b01c4639448981de000c06f87c50fc2332a0b1c163000e003c07080830b1e334c63d82f717b60a1424180710485121e04185931b4e001c00780e10106164c46f84738bae0992230cecf05f217ec34c86a482c70ba40b180eb19a206bc0758d6701d6020c2c78d8d08af070c4d98e7d047609562eb85d500d639120d7c0eb0106164c6c841638b0a002c04183d7077210ac08684a7000e003c07082e908ae04a4041858f0b26366422b81631ad904a624182850f4e10843dd81bb0e2604a40d7416383861084041859304aa237c0b1445799aa31340388162884326cc38f87a6818b0f4c06242df85be295a12ac7f90105058e2ea8083000e094c386825482331ffc4ee8162810703ac0008d7508ae020c230800105d2358c2108d79090e16342448d7a8107020c24e85d5023211cc038800101de253224ec11908e6123e038826481070ba404141198232121a245c5d508c512262ea81530e86000424189b304a6070425384a317a905560aa87e0890f000401e8d7288e7000463a44698f461f82231c67702a5118621085910002354a22ec4a704a5115e0008ccc884f001c4bd42438486183c39842c989761aec34c82c8884300046bb439589f6109a1a8c4130df60e0423e83bf08410d3631d864109da257a12ec39504f909661e481c70b9e17e205ac55f06a20d3405a424984b20974048421d8a3a0874124445588a61e5a227c3c503b623941d4444d8392061a224c375114d0d6e10a835a81c300ac07044478baa2512124c031049101660738058831b169c0c6426185b209821c2c58707090e36010838c85ff126417f4227801e089a222c5a50ff9057e00a815e8883163433d43ef88760fba1aec51f06b90c1e074830681ef169c07b44398d6a1a3a1a1c3c9038e0d0c3b344358016001c0f7c59f03dd0ba62d3800b0c1208dc4f781b50d2e0ba41014433840e1e220fac5d3082e01bc0fa44318a9615343024427866a11b2212c4550c090ae615c84251be612bc6fe4425896212d46f54099813211ea08ac115073909861308efe88431f6437f8472883f16a426183b688331ed4116440f916e18cc76086650b3a19ba200c54309aa15b428343fd80f6080a04ec09d021e246a047c377011d0fee1488295010d078e01585a90e1d05d6043817503c6065a1f7c02b11790f7600f80d701910936065818681cb01bc20a824c80ef01dc072846107350bf62cf83d50b1e171c1ee867509da0bf20f7c3d503dd0fae27d822487d30fa4662848d1a990fa6241847f19810f8636287ca85c713d41718512879b03a401682b1075f0ebc13c425180de09420e2c2850eba070c0e2880a876b01bc13243b3878a25b21d8c1c30e790ebe1ca8e66875b126423c43999022257c0d5439586fa06e452a82ce872712f41c8c49501190c86190875c861b0074186438f8b0a18fa1aac5850cc618b413c41ef8b1e0eec1dc81ef0b1e0d52105c59309320e5c1058f00871b03a425c813502450e1e2ea8782870b00f40084271887209c20eec5d7085e07721bfc47f057d0dce2098bdc86e3150c28342b7878a0ada1b6c3c510450dae075803481430a94050436980e2075a1b2c47b06c711dc1afc3bd139a151428e821d01190d762a2845101190d6e1088a31010d0d562a5817a8693163c00b84a30f0e123c26b84e30a4a152c0f7808c81ab0ddc06a4337866e)) (q (ReplayFast.packedGroup 6 0xde445b80eb04fe033c2f5833d1842360c6cb8bdb1202104c02d8c7a81a3149c0a98743116e03ac13f80cf0bd60cf4610852517b502f61ce8bda815f35646b085d706f222dc13f858b08e60c1c6aa8d5d0a1e0bec05e832080b313ac06880591b2a175c2528229047608b43a186e91cb639b43d780691b02363c209838113fa016c1df8bd918f202bc6c08d3109a612d414f80ab0f0a279421582211cee108a057c0e704f205ac13f81bb031201941038c1e80d3175c0578d31053e090c5ec84d7062610ac0098068815f175c6c78813094a1ba43a1822d005e1be40388c7906ee23bc5ec84d7120210ac034c0e5183d016629380d10a460162033c3c7058d016611687af047639b40a987430452396c45b80eb04fe0cf40c4820500b2019c03887271b0a34d425a86b280cf03ac067851680b3054c3a188b704fe0cf407580cf045a1ebc11d8e6d06f201640388727184623ec5ee405982a61d0c45b827f030e06ec19e80eb019e08b41bc850301d60c3c45b83790f4a162c18d83bf0a5600841c6892b05361304099805900ce02bc034452b97ba14a65ef87bf177d148e29185278bae17546d14523845a054c3a188b704fe0cf40c4820506d203ac06780470a2f0de429185168a4b004c1894523845239544e987848a2f318460a8901179103466ab8d610bae08ec1168e6d0f5e03446aa8d5b0826016c28b44119ab60de420845179ab60de407584118a2e305c037872681a335846ad88130bae08b43d7823b1cda129437480471cce34a4208878504420344638851f80e21c9a068c02b01a1147625382fa8a3704546c6451980561c5a28bcd551ab631c4209890113fa2f42287c29f008e34a20f5c4f703d50ec614e82f904f609fc1d844eb89d6142e28284f509d5033e20a8251123a033a282c807021d140e63b8bd71202307227fcd9f09fb11fc0ea44f58002043a278cd910f7e3342087c2f9021e09ea161c47d09ee029a137c1d5090233620eac2c304de0754202890a83bf354c6ac8d55095a077a277c0d91b1d13ae267800f013d139e183858a89cb240460d44cf813e1326000858a856701c41598c728487070406641238486162a08ec11d1442048a262c3c9059911567488934889b005c13ec4ad04f900f6776803c837f054c11d89a90e86160c23e8719030d04d609a81be816707040a980cd0e860a74059844c82f716a4003800b07761154264817a896312b41e489f70ecd108624182851366108439e873f0c961c720b5c0cd02a60a740b5446b93ae1f9c4454451838208a411d8e551cfa069c065833c81f301b407c440f80a618cc20785470d76252a093c0530c660ad40938ed109610ffe04e894a877b222c49f818686bb0de40bc87d6868704ac1a1425f8b1a06a2106c23f069e08340dd89510ca502360bc84510cda097c1ae83bc800b130c25e84b70b26126416e800501190d8e4178086808f03ac262802f06c6011a1c2c93312950dbe2c880d4866f22dc19b87e486270ddc409899e83bf0a342ea8d5a8107185c2d780830bae17546b085a30d760c4c1e2847f07fe3b4c0ef84a7099e1f4425484f1111d0c4e6a9894d0625020e11f8e9101061e9c6644083845a1e4430b8465095e34a466483b30516354c092836f08d6354c1ba82291cb60e9c16683a90856357c25380831da50dbe1df83c917a2075c1b48017004201bc6388385182e0dbc0df43ff860e35741e2847f08d613943c5878f1cb63a441ff44e5860e13946ae4473860e35746b085d708e6355c09282ba88e7175c15b822d0f2208a472d8001089e0fdc23944e587663322235c22d0f2208fc748847f08d6076c1f982b6899b240460b43079ab6185c4be8965060e03646aa4457894e10621edc4fd022d0e26012808d04e20f6c45e43079ab6259420985d5060e31c4038861712fa08b412587910856206c5e880250e29093e0188071049d0c1e6ad8965082617541f783bf08ad09a6000838908c20c1c261813117a23544694847708fa09a426685af000211dc2c284cf1296079c2b386bf145509a6134802b18e200046ac858f1aa6356c2ea8071082605ca271c4a7095e11dc6ab44d58baa08fa268ce6318e10e1e6a98017094e1344005801f08f202dc63884f7070e2532268cd53002e0dd43eb426185f224b41308276899f168c35d87d109da12a2266c8a3199217446a944bb9d6a069a25cc42f190112ce1df89a88963086c4a544a98cba2584332449f97ea300c0e18bea89130c542854487800201f210ec0eb043911d62b18565093d0ede1c9809903ce0eda22cc597027902be057894688a3126423a439188b20f9a17fc4e307210b762c982dd0a56148417f43d180020042002c3d11e020e5c00284510f2d11ee00380011e0111a623e827f01e603c431f86410afe1d1c475427d84a61dbc166405585f209f413d87f5053a01520b9c4c302e604c210ec5ad08ee087423d44618b5604c4261821d08ed11762e285a0861f09f4187827888af01b41c04443891a01d2220c44108861f620b3c2970356204413d84410cf2059a0dfcf01037e0e6a224c2f3010d10a625686b28823086c48c43fb80e230221e9c001145a243413e4389804a09a2033c067071201a21c5c1c3069d0e2622581fe812f00041768096845708ac1768086832311fc0c88700843b00c410e4345853e) (ReplayFast.packedGroup 6 0x175c25284fb047e090c3a18e91053a0a7c0c3838904fe039c017827504a20b9427482bd0c9226b2031c5930a4e08fc748808505b6043427d830f002e08fc748859302d612b4031841882d708a472a8d830386239c3c6816a861f0c1c5eb410d8b260c3a042c52702a61d0c1148e550b2604340f8808517b62f8c5df81c311ce061c15f8bc904fe11f423480e704f218fc24d895e810b054c3a182291caa164c0e0845104861e244738187000e1b5c14e8205106e09fc15f827708fa11a407980f10c7e0e7c21380850afe23aa1a4cda70842336a14dc03b0b1e02b4082826f0a4e0a6c11f8e9105b60c3c15f899d08fa12b43c38bd6861f2f8c2268d8a85b708a472a81c108a2239c003827d0f190a6e293834907aa10d411f822d08a23a445f1825100560da45d740ad820a00ec137877906e602b46ca8d8d1b2212940e18370815b0dd407585270452054c2288e550e86057400b80ad073a046600b822d06ea398c1b48c7a815b03ac14e829f116e0c3c1c4829b06ce046416d80211cc623ec056415d97b62f7c0ae8bbe871334cc69b815d19750dce0ad803a841703ac16e41718932082c26f83970a8605c21b8c743067b26cc668410584de00ec6b0810509f6175c0ad82fd9aba0a2c66441098b96042417e87d2820b09bc01d8d57063635646b085d701d60b746ae8669047e1864082880f0c4209fc23e88b70c660a7428e42dd8932228c1d682dd06e10c6e3bc803a8627054c3a189b319b109be01d826b86ea07b62c5811789ea133a086c017004a04341eb81ed077103462288bda811b005c1ba8025021a0f5c1dc83d103d901562c5800100a90016002808c807713ac01d8d7d1afe354c6b185d701a2045c6bb823f1d2209bc2eb823b1cfa0ddc0e184a50dd2239c6968d7911ba306c47d88ef17a9045e6bf8d7d0bae08ec252823f1cfa1ba4748811717aa09ac137c3071ae5045e0e08243030e239c14e827f12aa09e2068c03b1afa358c2758d7f0bae354c6ba80d11ae6045c6bb81c3094a03343a1829d065a22da08bcd7506f235fc2eb82291cb635e408b84f700a6129c1d586b3085631d411e858b0c0a10c41e94117844a31d42a087a505ca08046bd40d19afe03446bb81c3094a1ba447380471a5903466bf85d701d6011c696829f01a213dc053805308fa129c25b84bd045208fc121880d0c322f5432a83890d12045c6bd8729199903460238d2d053e35fc2eb824317aa0f7c26b842b04ae01c41f78c74807700ec13784eb007611940688d7101be175c11f8e91121e332a068c4eb007603440d384fb0bae08fc748890f199e04862eb8120860f12b44ce41a799b6041e24081d481a3041c275803b034e03442eb84fb047e3a44487823b1cda0bc42288bbf004a09441df838108263352128c25107750ace0e1816a84e7192432689ad14922692068cd9d0a4e368c11d8413025a39b450580d0834f069c27d85d7047e3a44487826b177e129437485d7047639f4477426b89460946253899c834f0ddc27e87a51b4d041e275803b08ca04940834121895a0e52083cd610bae08fc748890f199100ee275803b1b52357c6c98107024236220b1c3c504e60a82090cd5f1b42104c6c985d7047608b473687af13fa016c5f08c81024203ac6c9412186f2033c4808c26820f36a42eb8d6f020e0e2c6cd41079b52175c6d08813082608ec116881d1cda1ebc23e872708f201c427b8107190100ee01d80599ace13ac6b885d71aa235ac20980591aca08b43c887af13fa016c5e9812118e501a61bc806882430de407580699202033c60c405989d635ac6b888130826175c11d822d1cda1ebc1c082b30e4d00ee2758059053a00ec6ab8d950bae146c2eb824317b208b43d7823b1cda08a440684a50dd201a46c081a70376363c209805b070231e41df8065183e03941288207074609ac3448654807713ac075803b0242149c0b180eb053a149c1148243019e395405e8313019a004c0e18c208313240463d412189d6149c275803b01d604840b1c22d0f5e08ec73682291caa396c14e824306f2033c0c482c31ca208840b182c7103a11f417dc0a7080218ca163cc231a6a240425a86b318f9058e067822d0f5e08ec736837911f6308c209881d0e4e11f41fd80a70c6613dc342816285870de46c2851f0a0508366c58da31852104c480805b1905062611687af047639b41148e55053a090c5eb8bdd06e6394402d881d07020884415847d014e18cc27b86850802058e203842b02c5048614e80eb045a1ebc12180cf0242135c2158189103a0b0c22341898946129c1ef8c23090a0832090c22d0f5e08ec7368bdd06e62074393847d00e2029c5d784f7020f266428c40d197c61494614403b853a35842eb84a504521ba472d803b1ab21f545e880d11aaa0f1472882b706a60b2c110842b1a5231c430280210cb2030a068c4a50dd20a743ea8bd10bae03ac1bc80250b1601f6183807d0a3a357201dcd610bae08b43d7823b1cda03ac01d80af9aaa356c17d84108077175c11687af047639b4252867f053a356c20980af17a20334023803b1a5102be2eb83df09ae10ac78f83ef18e100ee16386fb007611f4090810680b313ac02c80af1aae36346ca81c3094a1d0c37485eb11ce34c413f84d8815f02bc068852703110bee209805a831308b43d781530e86)))) (q (q (q (ReplayFast.packedGroup 6 0x10630b81c30c8a08a411682650b7e173c1b4806f008601042dd85bd09c21c2c044407397b607046cb85d502b6366411d807319a503a62328d5917a2071c0748409024a149c17e8bd10b26023c6948cc9025624142bf8137039618fa074c3751ab6175408780cc800b0014261813108ee12440a7894a81bf015c02a802f01be04140ad81171b1a36446c081c3024e0dd4074411780ae0154075809d0a4e045c1c58118829f151c2544117813a149c075805701a202cc11d8e7d02b90416017805500ae037c18b81051b1a36440e18117024f149c11d8e7d0679045e1ba8126820b03ac26181310c661244254854707fd037e1ba8d571ab203ac0828d29022e355406f85270452396c2df8d5b1992053c5e880171cc631c411281eb0d65037e07581051a52058c35d80de82c70dec24c88a3070e138c664834317a1045e1ba82690b15040e6c58cdb1a7621dc6d340d5933a336a02bc02f11ea015606a805500ae1194204802f022e354c0268d7f1aee175c0e1823b1cfa040c19683248207175c11f8e9104523954696839d133a0a740808103094e199433181650ad223e2047c0e7011d045e06a818f00ad035602a805708ca00bc06a804d1afe175c08b80f181e235ea08bc1171afd03c61458ccc81ab015402b802f02c6035427d85d7045a1f0c48780f082c7069c08bc5d7045a08bc3e18829057e267423e84a70fb20d1c35386b7112903c615d8cd681ab13f46d340b580e2077202bc0b5005e01546a980571aee070c6bf85d7069e35d202bcd751aa635e46bf80571ae603ac2eb837908a208bc1168bd50f5a1e74769858d1af6035420b8c1b120203c463a82a90d66129c20740d58bae0a1c02d820709ca31d202bc0eb06f2130c098863303ce252c4a0856700ae3b4a05ac0550a4e02d406a8d571b1a363c0b1881308a204b45ec8525183d035605a8055005e045c06a8187033107462098379045a033c06c87910f5e30844fe805b03122f6a0ccc4130a4e03ac1bc822d069e114406787910f5e070c5ed8c210586016c0c440d58a4e03540cc411786f2061c08b8ed2830f204c01240b580aa149c01780b51aae363c116823b0f221fac1a884f081e31fcc04a80bd8282021a05ac055005e02f407885270332104c07583790b5e1914116823b08a208fc40e80cf0f3a1e443d787eb03a211f40c382c307021c9c1a8847708f20f041e184a7097e13dc1d58507085a143429481e304021aa434985e9016a0ca41f041e3984a240446f419981d60de46c2822d08a2033c3ce87af17ba308c4808c7d00e210bc35981eb081903c6261852701d603c205ec3790a4e356c05e80af00023b4a057c23b045e39b43d680ae817b02f4261881300e2079c0f18c70830f149c1068be282c7058c6c041179aaa11cc6ac40258986009206ac4c301a903c631981e708fa12cc20f40d581d60096029863303ce252c1af841f1282159c01283f080ab00bc078818700aa035408b8d73044e05ac6bb411786ee07b206ac0d501e635ca06ac377022e035202ac05501e2063e0178187031e122c0cc418f9b2e1d4440e408f89960ad41aa808e82e7070c2f580cb0199015601780f1030e015427f8173031d015633980550333041c66a418f8532335a0c3cd53030e35646ad84130baa05cc6ae818f054235520c7c37709cd061e6ad85d5045e08b430687910baa05cc1a88d5c82e7175423f806d0df505c61e2823082d70ec404f41278b1600041bb8d8d0762133a087c29d099d0416263812681e302746ba80f11b0203ce079858701d3089c07440f3844e00ea078c81306ee03a608784ce81bf063c74b40bd88261754409817280ab015410281ff044202f472a8e51053a197a05ec5d50f161fb41a8405588261754220847d0332084c353827f0a2900ee282809e805f00ec01780551ace09bc6b880df0bae056c6b680ad8516332a031ca6b19950156017831b1aa200ec02a80ad1aca018c042cd6d1ad235bc6b885d7047e186404240639ade164c03140ad9ad235bc6b885d7047e18640028d6d010b332c14283271ad501566b78d6906ea35ac2ea815b00aa35b2031cd710bae08b43ce8171077e10641a984a71a5603a4451402f84de00bc6d485d71abe00ec0318da5010a366c0e18312810b175c0428d93015a13ec0e0815519b1021666c8285010a2f841f2878708fa054c19187430cce0c2c0c3408581d61142031cda90bae164c0318d93081213ec0428d9b19b2070c15f815308fa1d0c0c3827f01e603c431f864105c608244784085810a02b65f0878708fa2262042c5d7010a362422882a3118902162eb843508a1018e2c980eb09320d740b8820b075a228c3c3801b077e0f542008be1184e36240e087b30e7610cc6d040458bae0e52017c26f015a1194204810500760dd414d8063005e021409485d7094a13ec114823f0e861ba44068e91017a005c0b581c311ce01141c4416b99a6360c5358d98817b07c45eb8bdf017a2f6c25681c304e6193a094cd9d03860d22042c033038207c404285d7094a13ec1218743053a0a7c0c3827f04e60af417282750cee0bda042cda71b1612c46ce402f820a0a6c01d826f015a018c01781290bae129411f87431d2202140ae412997c6369c0948cda810b0f5c0128250805f041414d803b04de02b4232840900c600cc0e081f10692) (ReplayFast.packedGroup 6 0x12bc1318c72805b010c0358037001a00a402b8ecf04420be46ab8d550a1212bc016804f8b46357a016c29f0f0a00b43a4404380ae00dc01480231b1a360c17b84af04c6219c63d402d9d221ac2014c0290b460032014c00d013a010c0168029005f169c6b7402d8bae169c6b8402980ae03ac021805500520034016802f013a008c1058043005200342d38084805f169c6b1402d847616140168d65009e0f2c0e4813b005d013e0678c1d0b12013a021c05500520274293838a8053003402180571aaa03ac04e8d611abe175c02a800d0b1216140148d53045e08b411487ad0f3a09645e880170de21342014c5d7056e08b4114842f0f3a1e4412c8c71005213345e840578b4a003202ac023001a012404e80231b3a01546bb85d71ab203ac08c80d080ab02740118d9d0bae356400685a51b0603ac0e88d96809f05b45eb40498b4e35a2021c5a71aa101062d385a51ac900be0df8d86805b0f1411688cb0f3a11f41658477094e1d9c2d38bd300d231ca014c415089d008e2cd800d805e0034045808f010601040178023005200b402480431b110126016809b0a4e025a016c02d05060ac407381b9036e0df4119811d05be08ac0fb80870ae2005c02f8134805300a411c8281035a08d415882ad01ea03240c9804f00ba035c06d839b10423c02011c02f00820dd402a802300910156017804106ea023c04483cd0116023402a8d891a72366c25c8cd9126e2f8202ac08f0082020c105808b005e0f341ba8089011a016c23e80550a4e054c3a189ef040a156c02b8cba811b2f446aa8c71011a3562044c0eb005206b4044821b01d9022e047802f0106022a021cc811b5234e40218d92812f08a472d809f085e025c359409f98c20a8c63c409b9b1205bc6c08c7700e2068c697802d0562182204bc0ab095a34c2047c779008101566d288df00a902361e482c8810709ac020407d80e2044a02bcccf189a12d43e0822c80ab361c5ef8d3719ae12d404d4049802e1f5a021c4af03050106017800d0082119402180491afa12b402a804d1afe11b42eb833480ab03cc0214049809200bc02a8da909f6175c35a8c8109720b5202ac4ad04c601542eb86b519050156256822d058a1f0c24080d4808701040218d7300aa362c39282be80ab0bc4285809e80830104006802e808300bc02080551aea355c6c680571b2a175c11687911b1e0364096881b1b02307c5ec83770062204c107405780ae13bc6c0405780620ddc09184f50b150156020802f013a01546af8d7d1b36015c6c48da90bae232c23e805b879a0bea02bc02f006203ac1d7837900b5015604e8041005e149c02a822d0f3a01f46b980571a5a260c016843913be03dc11b82ab022101f6045802e80ab0274020802f00aa023429380eb079a020c23e807d103a232c6c2408d805e010404e808b80620c7c4ef8609046e195c22e81b50bfd022649182350472099c2c0801080ab149c6ad84131ab208b43c8881b17a2356411687910f3a03ac02a844f1aa9015601180eb075e0a741bc80550b15020e23c840108ed01f66ce85d706f234cc6c184b51ea608b419c80cf0f3a3084359818880e70ebc02dc58b055a0a94018823713be025c0be405984e2063202ac00100fa3562020c02f00aa010c0208d751b0236542eb822d0f5e363c20986b500e501060218055005e01046be8d731afe175c1148e5b00ae34b40168607046e03dc08889de80af12d435986b518e901060218055008200bc02b8d891b52175c6d084130d6a320402d87a91cda27f40f08be080af149c1bc80eb079a0bec23e8057045a207406789a90f3a0b1c19d4057903a361202ac02f00aa01646ba80571b0101ce02d8c7880b3015401780591af21754116808b06d231d202cc02f011606a402c85d51b0a31f411b82c913d20cea02cc059082608dc4f48073045a1e4417489fd175d01ce0008c7700e2097202cc48f18f9015e6c78057085e1ad463c4057811631e4038824a80ab00bc018809d1aea363c2ea808b18f201c407f4041805e354c6ab80411ac2175c0218d55045a1e443d78d5b082627f402d8bd1130231c2021c177005d01066a9802f1ab617540d48001015e022c63881a91aa6356c20985d5049d00be01780410086015402b83171ae235b427d85d70159015e02a8041008635c42eb8d51005e23d46b480571ada01646b28229045a08fc0a9822f1cb618643a1860d1ad61aa466582851366188c2db85b3074e17a41fb81d680b3010401780550086359c47a80eb0009015e0ad80558082010c02a8d631ae235ac47984811995015602080591ac5010e13580430082358c024c2f1006d010e020809d1acd010606f805700aa0dec1ba802f0082005c021826b0a4e012400082290476395473e8e6301060d6403940839b0636746cb83eb18f501ce6aa80830fb9010e02a808d008300bc06f805700aa07c4020804300e6056c0448527047639f40ae823f1d2208ec73e81c30166090c0738103071226741518101199e02e46c3408986ea13240b540739b062f6c0ad8d991b2e175426a84511d22334c43b82f680870dec1ba8d591aaa020c3ee858a80831194074807304d610242938041045208ec72a8e7d02ba02c446787228083149c0e184650b26023c159800b02f603141df813900822f8c5df84fb04760afc4828e7d14bd)) (q (ReplayFast.packedGroup 6 0xa3c06e82ce808f013402c80f1008d00e6005806d0072029403d40479882040470d4039814a045c0ff40198032085c052813d0002025c0ff8109015a01c2005c0ab00160164012804d01e1002e2cb813d003a165c00580390de6283c149804703ca021c03d82f303f9011e00586f30072068440b825b01bd002e10a801d0016012c03d801d0016012c03c400b804a165c00e81a1018a034c059807708b60d5c169800b03f209da005c04706ea3b4c26e82790bfe002c07385a5019101e6108821500f1031610880a5051e0472055c025019a38746008e1b1c420164082810f044204bc05581bb018a3862087c16105ca013410041059c4205640638c40819b116401280cd020a1bcc10281190056043a08ec08705e60ff208cce331c6a310c1828e3881bf037c0fe4117842201e603c8086821f026c0878264819b051c00e8597004a068408280a301a61bcc0598047037601dc22d835705a60e841ba8ed309ba09e400580e70192088411e809b0349032630180c901990416147829300f6080c06fc28f052601ec1798939010d0336229843e816f15b427684db03e501b61478a0c8097164414781e90339011e23a804b073d009604e80250b2e007419b827f06d604640238527076a3092023c0eb016e11f41bc8527028e3b4c0238d9706423682023c117064636a43348d9c804b03ac01b8005004a333c6b98119183a362c0368bd7008e361c20a85d7088501b601280051b1635cc08c8c1d082a175c066806d1b05033601280051b16175c6b98119183a105466780eb0b22110c6c38811052e1f9405282f3017a021c0bf8802817b08440f2813e804b027408c80eb06f2037c00a8e63008e02f4012810480e30a3c0434025804a03341e28d98804b03ac01283c51b3a01c463d410581d635fc0388c7481bf0014082811d067203ac29380de819b309403780cc804b185c01284a707521e54736896d1446303a082c0eb17aa04746bb83c9024635ec4088297053a02940bf8105079d048e6bf86170bae115c01240bd81d616440e7815f05260a3c05e411d86f2238208cc01901d6042410b81ff037a0a3c03d41178d520cbc26a411383ea3272088cc470ba63112087cd950ba6363a054cc1f1b1e02a46c040f3981a2ed40798ca0821b08440cd825b03f504260518217012a16440cb850103fe09e41698175149d04163338a4482070fcc0ed406980d21a92049c41d012501ae47a82d100d6241a080c06f0445030e1bd80c281ff03b424f405580aa31c207dc483057d0156016805481ef02742c983791da603ac0a382dc80e3175c03840a9885e02a2027c0030f3e013a07ac5d5011101c6217807081e70f1c511406d80da282a076c5a7001903a61e4841880e301c413185ef04ad03861e380df8452396c1d488e500e5036e00d827c81ab071c258409989220262027c7c5009d03464938cea81770aa405d40cf87920c0a066c247060639b417740c39062244a05dc29104f1001601580048157071c09740a38032206204fc0c3058202ea023c01506d5009602983850c65001604e8005013e00940b48c60804b0094002809f0b4a011c636802918d203ac0d080a318de312c63586a909aa056430c8791100a31942cb801d01560cdc633827f101d001604e80eb00521694002809f0052232407d80250342028c0668597028903361168791189a31f463f880518e9028e07580a2818b16444dd40b3833a07340cf409f813a027a002c0c50009028e0668811052e16541a6818b0fc9027e293848e80e701b41c140598baa175c7164055891e00f62ea85d71bb900c62ea85d71c950096012821d096e03ac02a8073006200f41ed8058806316b40758461006206bc10e84b712be0a9415681b5013e0d8414a86150fca0c5431e84970165027e230803102fe021c0be8639031a125c1384073804a00c42d680eb035e0a94156805506ee01cc2c5809f0b321cdc1b1407380e6009604e80a2800b001401240a381721274132409f835211140008487013e028a05cc5d50bae3822055c59f07aa007418680b902f20f8c1db861101550336075859f03b2059c24b849306ca0f6413640c586ee28e202ac36f00a902e600e81ee80ab16bc02a40b384e217f2058c06f029502be12d80f4815b0d8412440ab8b3e042204fc4910725026e03783fa812f00040a04081830200b2039c0eb06f216b4018846100e5014620a82a0805716941bb80e108760fbc11e802b0c0202fc0ff845f00a2020451d408f8c26087a046c3750299022e20284031d4902261998428810b19a40d94083896a24ea035c6bb0b46109416840698d421484299405d8386209a02bc07b03f9013e49a876f1045005e0068023005200b402e85d700ae0e842c48d571ab2049402781df051212b4638822d059a1f0c1df83c908ce2f4423e801708f6398a02ec057074216242c28d611b3a36540e185a31b5212b40d38d7f00ba01a441b829f11ce12ec3a5840303ad01a66b08da9095a36740348be3002e398c1318c8280d3070c1e4832b01960d2a02ecd6105b60434094405780ae017402f85d700d2070c11d82291cfa395447385a50f1a093406640698b4a360a02fc5a51b1500be2d1802e80bb168c2d28d8880b716946b940578b4a3552021c5a71acd00b6014800d005a015c01b8ecf0b4e359c6b283f5047a) (ReplayFast.packedGroup 6 0x23b4028403f8b46008c01080071ba2166c6e585a51b8e2fac12c802d11da08a201ec0071ba2372c02a8dc7007e06ec0e3803d01fd00fe003807f007d00f61f6806509e60e441f3856f0835008e01e80230042001c2d1859b008e375c06c8dda808f008401e80230b46166c0b881071a4100f601180210b4a168c2cd8e3b000e372404084ab1c79008e17880370b4a0084011859b05e2041c0038d0d19c2344c2eb82b28047008400a84ad008e0f141b687590f2a11f473e8583004617ac0e1827f0b7a199c1c7402380460084003803d0093001c016404785e200dc2cd8d9d0bae008e2568021000e16942cd8589051a008c04081211b39008e16683c705e20ed401140218082169c6b1859b0092169c06c8d6a802b16942d1859b0b4e16240238015000e0084026805700b23454672808100e10166003805d000e11fc02c80d119c1016623f81c300b234440a1882d178e23ec6614059838611fc17888690196172202bc00700ed0136003859b009a015c0838dcf010212ac72340579c820e940ea404d8b3612340268057050a177c0488e3e80af1234003859b03aa372a026c48d000e16942d18589009a01540488dd11b8e050c1a28beb007e2402026c48d0102021c14281c3038a21a40aa84fb1c7900862cd85a70b4616940238015000e16240108e111b7a386470f8cff1c3a020c0e181c507d226cc4c1873b04b2244460040218b36169c2d185a5002a001c01080791b7500862cd85a30b4e1694023801500ae001c2c4804d0e5601646808d0501aa020c1f48bc5004205441074059890635ea02bc0071a0e370c71780571c4d013600384ad009a337c6808d05010a24ec5e2815112223302026c007126a1ef43dd8e551cfa01346e081851c4901361628007009a36fc04085d71c51013649a87bb0b621ef440684ad000e015c3ae831904fe0a7414f84d91a7d00562c280e3009a37946f38ced1bbe37846f1801514d636ac3dd82850ea501360ea8deb1bfa37dc67880591bf5011e2d285a30b36169c2c2804d000e038c00a804719ee33c46778cf319f2218c22a878e808f16142d3859b0b4616940268015000e038c0238e011c1637ec4938df0808f16142d3859b0b4616940268015000e038c0238deb1bfa37dc02cc669078a0ecc039878b0f1e173c30c85b90c4217646fc40478b0a169c2cd85a30b4a013400a800701c6128402c8ded1be601a415c80071bda37cc3348589008e13e40e98ded02162fcc1e58a2680d319a417882e70196064202cc0070b46166c2d38059186a380c25684150e1101662d185a710c61e3c7488935000e35ba00ac00701c637946f38ced1bbe37846f1866914d612b43de87bb04a6396c40685b10ece0c64327875d0c422fc414e827f0d0e005450682771bd2067c0ce82f501f901362d285a30b36013403480591b76384403cce1319fa015c70b4069809a01a403c808f012312340ea408f80f212342d2859b011e372c6e383c500e600b4476408f8b4a168c2cd8d8d010f0a1424681c510d238da03cc1071b2101a62d285a30b3601a403bcd1f1a1e349c68c8ce912d20db2034c5a50b46166c0348d1500bb338c68d8d0b038619a41e280830b7a0ef466287e904fe1ba402e84d880d316942d1859b08fe01a467080d119c901a62cd808100d201c61bf8d2280d311fc2d285a3038601a468888690fc6172413f8cc7053a1362034c1c30b4a11ac1e28cce80b301342cd85a300b2337c6808d071a0a02040418d0902a20acc2e98d0280b335ec0268d750b4601646158dc300de0c2202cc4830b46166c04080571c4e38a42eb82c480af0a140408483038607144d981551c621cfc73e861904761a34313404d8b4a169c6b285a701c6166c2d18d63009a33dc6788cf30bea33e2026cd69078a0e0c3c78e910c32013470589351bf5013602682851aa101364908d6e80970adc1fb82a080771fcc484854104321122012c08f0c01008e02a837b078a09044808c2e8017008c6cd400780160be405280250b2a0a5c13d86d31d9e001c19f810d0602234a012c00b014a0be40128039000209ec147819500ad00e62c5800f0075009617c80a500d217dc7674019852e16544698019033d002e0058297004a073c05e85950146076401c8007014a234c02581bb010e0bcc369829d06820cfc18e809f013500e605e82970b2a204413d82f305da021c4018679091206aa012c00b052e165405181d9009a00e401282f1102209ec14e82f305da016419280bb010e084409f81bb015e026c18e4059852e09ec408859500e100960058595028a002c0268595052e028c01c802500ee0162038c34d0912136c2b6839880b3026c12282470f5a39b405480f2809b0a5c2ca801502be01b40cf82150a22021c05b82f3055e144a01cc00b0b2a05140058297034200e402c8025009a1654051840900e201dc04d82450f5a095c2058079085e385420b8c3e80f3327c0898c0a80ef0a5c2ca823d0a8202940ff82f30422144404382e105ae234c003881080e3042c2118e191802384470d8c410792105c50e40398b2a007437980d3003302cc17085108017009400580190a4e00e2023c28f054e136201cc039045a09941da88fd08e100e601c83b5183d00e62ea81111a2e02c4721400b801600e40128597008e000400a8217012a211c084809103fe))) (q (q (ReplayFast.packedGroup 5 0x30c005c2171b650006000800a80830004020404b80020232024c00102ad004600080108037006c0494035800200d200ac01503ad011e42e8016808b008c6394015802a012a021c01501d1010600a80e0807f005415b403d802a039201dc01500e900e600a82ba806f00541174031842e2422017c01502a500a600a80f8804700542474021802a0ed200fce7d002a08ea00cc0150459005e1328015802e175c00a85d51c12001e003800c802f03b44f7801701420d6a00bc0ed13de08dc101811b0b4e1bac345401387f203b2006c02900060032007c54105e608f400f803b0026035c1ee82a70266018416c84d8800303ac000800f0006162a00ac09d006e000c00080388017026423b40038032001c00b802f0032008401180150b46166c2c28081000e00c400187c500160c1c6ce4031800e01bc0058c210116036a017c0190102008401185a301de118c045803080470064011802f0102175c02f402f8b3616942318d82804700640038016803300fc00c85a700421694017803d0046325c05a802d1c11008e2d3859b0b461694010803f005e00f40118e0301ea3252011c5a70b46169400a8021007e00bc01e85850baa008c2478c9a80471754044844d004500f66f78c930baa01f2017c041005e169c01e85d50bae219c704403d8042006400a8585089a166c2d3858504fa006c016803c807f00642d3859b004200542d285a30b0a36b46d88db71b6612b42ea822d0f3a1d9c2268be4807b00fc256803d008a2ffa01ec4ad007900fe2568e05186a13ec0378330807b131404580ce804713145d940198082008c2d385a30b4a0054010859b0032169c2cd85a31ad200f45fe8bfb1786120c16285d517f100f62d185a7079235bc411879b1d22018c6b640198032161400e829711a602cc16982608033006401e803f1c1a3804705804317f500fe01f8cf919f633cc5e18043895a175c074403f89060afc707830901160b1201ecdf519de03ec6f84019803a0062011c0410b4e161401180b900da029403d8ece8047161400a8021003a09f42d385a300460ed461d40238b0a04f2010c043000e355c2cd8d8d04aa118a00ac5a30042001c00a8023007a36f470f80811c42175c25281150e860a7c4c18172807b00542d18d7d007a00540108007007e00b46e2403f807a00540408d7e807b00542eb823f1d222674256805a804700542cd8d76802b166c0118d8d007a00842d28023002a020401f84ab1c7100fe0e18585078a06fc1e286770f3e1e4c48a403d8046008400385a50b46166c2c48dc700aa372c1e2803f0092011c616803d1201011e01080070b36008c6e585a51b8e) (ReplayFast.packedGroup 3 0x3dc6b68d71005e1d0c00c879d006e20a40078045121208142a082e5047a00cc0a3801f07921c8c02184a700a613dc29e82eb00161adc0a480218c0615dc05f80c1004e1c8200fc20519e6156c6d88217186a0c146ff400f808a0de4484800f042e01240108baa801f003c5e18015001e2fc407b8d6d17ca2424102801f0ab5003e00a804b001e00846194015804631cc2a08909062208f41bc80150b36097c6b6802900762f0c024800f004a3044215803c807700bc3a18205091a156c026803a805300542cd825f1ada019c0148cf4802b01040118c73002a003c5fb80d917f1005600c80150032031c61a404d8826)) (q (ReplayFast.packedGroup 2 0xe4081803e8017060400640059aca00ac0224001800a359400080151ac500060078033008a002c00080a700a6004421b843d05fd00460538495047a24240358541062203dc1bc801b0d7a1f3400880bf003a112a00dc7110d3d000611e8541000211bc08f802c80031a7431980010362006c21b80208017) (q (ReplayFast.packedGroup 1 0x46b3800b1aa2001442e8031093900160088d6d000a00542c88d63001e35a200ac13d008d004600283750b2e00740278ed31add003e23f80190f22) (ReplayFast.packedGroup 0 0x380170002004c35a809a80030014000800d0b2a00d40018008800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29721 : (runProg 6 (evenMask 217) (s29721,get4 s29721 0) p29721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h37 h50 h51 h57 h69 h74 h77 h85 h89 h117 h118 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s29721 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3831,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5707,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1886 37),Z6841,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7620,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z285,Z4401,Z285,Z285⟩,⟨Z1323,Z5960,Z1323,Z1323⟩,⟨Z2145,(R (R Z7080 u13 13) u77 77),Z2145,Z2145⟩,Z3103⟩,⟨⟨Z522,Z4940,Z522,Z522⟩,⟨(R u32 Z1523 32),(R Z6228 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2342 u101 101),(R Z7251 u74 74),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3378⟩,⟨⟨Z883,Z5312,Z883,Z883⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6576,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2501 49),(R (R Z7454 u13 13) u77 77),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z5762,Z1148,Z1148⟩,⟨(R Z1972 u101 101),(R (R Z6940 u13 13) u77 77),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7753,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z308,Z4617,Z308,Z308⟩,⟨(R Z1381 u25 25),Z6020,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2186 u74 74),Z7138,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z561,Z5053,Z561,Z561⟩,⟨(R u96 Z1561 96),(R (R Z6298 u13 13) u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),(R Z7281 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3434⟩,⟨⟨Z936,Z5393,Z936,Z936⟩,⟨Z1765,(R Z6680 u118 118),Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R (R (R Z7481 u13 13) u77 77) u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3654⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3984,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u119 Z1193 119),Z5810,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2030,Z6994,Z2030,Z2030⟩,⟨(R Z2997 u121 121),Z7820,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z350 u69 69),Z4741,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1419 32),Z6092,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,(R Z7178 u74 74),Z2228,Z2228⟩,Z3260⟩,⟨⟨Z671,Z5137,Z671,Z671⟩,⟨(R u96 Z1604 96),(R (R Z6348 u13 13) u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),Z7313,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3495⟩,⟨⟨Z992,Z5476,Z992,Z992⟩,⟨Z1819,(R Z6750 u74 74),Z1819,Z1819⟩,⟨Z2668,Z7528,Z2668,Z2668⟩,Z3703⟩⟩,⟨⟨⟨Z188,Z4221,Z188,Z188⟩,⟨(R u96 Z1238 96),Z5862,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),(R (R Z7053 u13 13) u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3048 u121 121)⟩,⟨⟨Z403,Z4875,Z403,Z403⟩,⟨(R u96 Z1457 96),Z6158,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),(R Z7206 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3323⟩,⟨⟨(R Z771 u77 77),Z5259,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1649 96),Z6428,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),(R (R Z7410 u13 13) u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3539⟩,⟨⟨Z1025,Z5669,Z1025,Z1025⟩,⟨Z1856,(R (R Z6791 u13 13) u77 77),Z1856,Z1856⟩,⟨Z2748,Z7590,Z2748,Z2748⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1116 u21 21),Z5738,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 (R Z1894 u33 33) 37),(R (R Z6886 u13 13) u77 77),(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R Z2862 u55 55),(R Z7626 u118 118),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z290,Z4493,Z290,Z290⟩,⟨(R Z1330 u25 25),Z5974,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2154,Z7088,Z2154,Z2154⟩,Z3108⟩,⟨⟨Z539,Z4970,Z539,Z539⟩,⟨(R u32 Z1533 32),Z6244,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7256 u74 74),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3393⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5359,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1750,Z6596,Z1750,Z1750⟩,⟨(R u113 Z2513 113),(R (R Z7459 u13 13) u77 77),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3869,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5774,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R Z1976 u118 118),(R (R Z6945 u13 13) u77 77),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2985,Z7758,Z2985,Z2985⟩⟩,⟨⟨(R Z323 u3 3),Z4653,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 Z1390 89),Z6040,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2193,(R Z7153 u118 118),Z2193,Z2193⟩,Z3163⟩,⟨⟨Z565,Z5062,Z565,Z565⟩,⟨(R u32 Z1576 32),(R (R Z6316 u13 13) u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R (R Z7293 u13 13) u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3451⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5405,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6708,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2615 113),(R (R Z7488 u13 13) u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3661⟩⟩,⟨⟨⟨Z174,Z4029,Z174,Z174⟩,⟨(R u32 Z1209 32),Z5832,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),(R Z7022 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,(R Z7834 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z356,Z4759,Z356,Z356⟩,⟨(R u32 Z1426 32),Z6106,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,(R (R (R Z7188 u13 13) u74 74) u77 77),Z2232,Z2232⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z697,Z5189,Z697,Z697⟩,⟨(R u96 Z1608 96),Z6378,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2431 112),Z7330,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3503⟩,⟨⟨Z1005,Z5508,Z1005,Z1005⟩,⟨Z1828,(R (R Z6764 u13 13) u77 77),Z1828,Z1828⟩,⟨Z2676,Z7537,Z2676,Z2676⟩,Z3756⟩⟩,⟨⟨⟨Z192,Z4240,Z192,Z192⟩,⟨(R u96 Z1245 96),Z5868,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7063 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3054⟩,⟨⟨(R u65 Z447 65),Z4904,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1489 u13 13) u25 25),(R Z6172 u74 74),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u112 Z2275 112),(R Z7212 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3328⟩,⟨⟨Z775,Z5267,Z775,Z775⟩,⟨(R u96 Z1653 96),Z6444,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),(R (R Z7417 u13 13) u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3566⟩,⟨⟨Z1030,Z5686,Z1030,Z1030⟩,⟨Z1866,Z6797,Z1866,Z1866⟩,⟨(R Z2755 u50 50),Z7596,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3855,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 Z1122 85),Z5744,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1927 37),(R Z6904 u74 74),(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R u119 Z2872 119),Z7734,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R Z294 u69 69),Z4569,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u89 Z1337 89),Z5992,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2164,Z7094,Z2164,Z2164⟩,Z3121⟩,⟨⟨Z545,Z5003,Z545,Z545⟩,⟨(R u96 Z1547 96),Z6272,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),(R Z7263 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3399⟩,⟨⟨Z923,Z5371,Z923,Z923⟩,⟨Z1756,Z6646,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R (R Z7471 u13 13) u77 77),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u119 Z1181 119),Z5778,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1995,(R Z6954 u118 118),Z1995,Z1995⟩,⟨Z2989,Z7768,Z2989,Z2989⟩⟩,⟨⟨Z336,Z4697,Z336,Z336⟩,⟨(R u89 Z1400 89),Z6048,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2205,(R Z7158 u118 118),Z2205,Z2205⟩,Z3207⟩,⟨⟨Z591,Z5068,Z591,Z591⟩,⟨(R u32 Z1580 32),(R (R Z6328 u13 13) u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,(R (R Z7300 u13 13) u77 77),Z2401,Z2401⟩,Z3456⟩,⟨⟨(R Z983 u81 81),Z5411,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1800,Z6734,Z1800,Z1800⟩,⟨Z2645,Z7495,Z2645,Z2645⟩,Z3670⟩⟩,⟨⟨⟨Z180,Z4124,Z180,Z180⟩,⟨(R u32 Z1216 32),Z5849,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R Z7040 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z377,Z4803,Z377,Z377⟩,⟨(R u96 Z1440 96),Z6116,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2238,(R (R (R Z7195 u13 13) u74 74) u77 77),Z2238,Z2238⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z724,Z5224,Z724,Z724⟩,⟨(R u32 Z1639 32),Z6392,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2435 112),(R (R Z7398 u13 13) u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3510⟩,⟨⟨Z1014,Z5597,Z1014,Z1014⟩,⟨Z1845,(R (R Z6779 u13 13) u77 77),Z1845,Z1845⟩,⟨Z2680,Z7550,Z2680,Z2680⟩,Z3761⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4317,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u89 Z1286 89),Z5874,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2113,(R (R Z7068 u13 13) u77 77),Z2113,Z2113⟩,Z3078⟩,⟨⟨Z475,Z4916,Z475,Z475⟩,⟨(R u85 Z1501 85),(R Z6196 u74 74),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2285 112),(R Z7220 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3337⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5290,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z6536,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),(R (R Z7422 u13 13) u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3577⟩,⟨⟨Z1038,Z5694,Z1038,Z1038⟩,⟨Z1870,Z6808,Z1870,Z1870⟩,⟨(R u119 Z2822 119),Z7602,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1129 85),Z5751,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1943,(R (R Z6933 u13 13) u77 77),Z1943,Z1943⟩,⟨Z2958,Z7748,Z2958,Z2958⟩⟩,⟨⟨(R Z298 u69 69),Z4604,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1348,Z6006,Z1348,Z1348⟩,⟨Z2170,Z7104,Z2170,Z2170⟩,(R Z3131 u57 57)⟩,⟨⟨Z551,Z5024,Z551,Z551⟩,⟨(R u96 Z1557 96),(R (R Z6293 u13 13) u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),(R Z7275 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3424⟩,⟨⟨(R Z931 u81 81),Z5376,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1760,Z6664,Z1760,Z1760⟩,⟨(R Z2574 u118 118),(R (R Z7476 u13 13) u77 77),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3645⟩⟩,⟨⟨⟨Z160,Z3884,Z160,Z160⟩,⟨(R u85 Z1188 85),Z5801,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u119 Z2020 119),Z6968,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2993 u121 121),Z7781,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z346,Z4720,Z346,Z346⟩,⟨Z1411,Z6078,Z1411,Z1411⟩,⟨Z2219,Z7171,Z2219,Z2219⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z613 u74 74),Z5092,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1600 96),(R (R Z6340 u13 13) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),(R (R Z7305 u13 13) u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3488⟩,⟨⟨(R Z988 u81 81),Z5448,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1814,Z6745,Z1814,Z1814⟩,⟨(R (R Z2649 u50 50) u51 51),Z7500,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3686⟩⟩,⟨⟨⟨Z184,Z4197,Z184,Z184⟩,⟨(R u96 Z1229 96),Z5856,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),(R (R Z7048 u74 74) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3035⟩,⟨⟨Z383,Z4861,Z383,Z383⟩,⟨(R u96 Z1450 96),Z6148,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z7200 u13 13) u74 74) u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3319⟩,⟨⟨(R Z745 u13 13),Z5240,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1645 96),Z6410,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2458 48),(R (R Z7405 u13 13) u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3528⟩,⟨⟨Z1018,Z5652,Z1018,Z1018⟩,⟨Z1850,(R (R Z6786 u13 13) u77 77),Z1850,Z1850⟩,⟨Z2736,(R Z7558 u118 118),Z2736,Z2736⟩,Z3767⟩⟩,⟨⟨⟨Z263,Z4357,Z263,Z263⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5942,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R Z2134 u121 121),(R (R Z7075 u13 13) u77 77),(R Z2134 u121 121),(R Z2134 u121 121)⟩,Z3093⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4932,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 (R u85 Z1510 85) 89),(R Z6212 u74 74),(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u37 Z2306 37),(R Z7225 u74 74),(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3352⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5306,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6552 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2483 112),(R (R (R Z7448 u13 13) u77 77) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3613⟩,⟨⟨(R u85 Z1070 85),Z5700,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1879 37),(R Z6813 u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u119 Z2832 119),(R Z7613 u118 118),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3832,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5720,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1887 37),Z6863,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7621,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z287,Z4433,Z287,Z287⟩,⟨Z1326,(R Z5962 u74 74),Z1326,Z1326⟩,⟨Z2146,(R (R Z7081 u13 13) u77 77),Z2146,Z2146⟩,Z3104⟩,⟨⟨Z531,Z4946,Z531,Z531⟩,⟨(R u32 Z1530 32),(R (R Z6234 u13 13) u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z7252 u74 74) u118 118),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3384⟩,⟨⟨(R Z905 u50 50),Z5345,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6580,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7455 u13 13) u77 77),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1169 u21 21),Z5764,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z1973 u101 101) u118 118),(R (R (R Z6941 u13 13) u77 77) u118 118),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7754 u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z309,Z4620,Z309,Z309⟩,⟨(R Z1382 u25 25),Z6032,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R Z2187 u74 74),(R Z7140 u118 118),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z562,Z5056,Z562,Z562⟩,⟨(R u32 Z1573 32),(R (R Z6300 u13 13) u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),(R Z7282 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3436⟩,⟨⟨Z941,Z5394,Z941,Z941⟩,⟨Z1770,(R Z6684 u118 118),Z1770,Z1770⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R (R Z7482 u13 13) u77 77) u118 118),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3993,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1201,Z5813,Z1201,Z1201⟩,⟨(R u48 Z2038 48),Z7002,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2998,(R Z7824 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R Z352 u69 69),Z4744,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1420 32),Z6096,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,(R Z7179 u74 74),Z2229,Z2229⟩,Z3264⟩,⟨⟨Z690,Z5148,Z690,Z690⟩,⟨(R u96 Z1605 96),Z6350,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),(R Z7315 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3496⟩,⟨⟨Z993,Z5479,Z993,Z993⟩,⟨Z1820,(R Z6751 u74 74),Z1820,Z1820⟩,⟨Z2670,Z7529,Z2670,Z2670⟩,Z3704⟩⟩,⟨⟨⟨Z189,Z4224,Z189,Z189⟩,⟨(R u96 Z1241 96),Z5864,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z7054,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3049 u121 121)⟩,⟨⟨Z404,Z4896,Z404,Z404⟩,⟨(R u96 Z1458 96),Z6160,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),(R Z7208 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3325⟩,⟨⟨(R Z772 u77 77),Z5263,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1650 96),(R Z6430 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),(R (R Z7413 u13 13) u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3540⟩,⟨⟨Z1027,Z5671,Z1027,Z1027⟩,⟨Z1858,(R (R Z6792 u13 13) u77 77),Z1858,Z1858⟩,⟨Z2749,Z7591,Z2749,Z2749⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1117 u21 21),Z5741,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z6891,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R Z2864 u55 55),Z7630,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z291,Z4512,Z291,Z291⟩,⟨(R Z1331 u25 25),Z5978,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2155,(R Z7090 u118 118),Z2155,Z2155⟩,Z3109⟩,⟨⟨Z541,Z4989,Z541,Z541⟩,⟨(R u32 Z1534 32),Z6254,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7258 u74 74),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3394⟩,⟨⟨Z920,Z5360,Z920,Z920⟩,⟨Z1752,Z6600,Z1752,Z1752⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R Z7460 u13 13) u77 77),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3870,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1175 85),Z5775,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1977,Z6949,Z1977,Z1977⟩,⟨Z2986,(R Z7760 u118 118),Z2986,Z2986⟩⟩,⟨⟨Z332,Z4665,Z332,Z332⟩,⟨Z1394,(R (R Z6042 u13 13) u77 77),Z1394,Z1394⟩,⟨Z2202,Z7155,Z2202,Z2202⟩,Z3165⟩,⟨⟨Z567,Z5063,Z567,Z567⟩,⟨(R u32 Z1577 32),(R (R Z6322 u13 13) u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),(R (R Z7294 u13 13) u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3452⟩,⟨⟨Z967,Z5407,Z967,Z967⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6718,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2616 113),Z7491,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3663⟩⟩,⟨⟨⟨Z175,Z4041,Z175,Z175⟩,⟨(R u32 Z1210 32),Z5834,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),(R Z7037 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3009,(R Z7848 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z357,Z4778,Z357,Z357⟩,⟨(R u32 Z1430 32),Z6108,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2235,(R (R (R Z7189 u13 13) u74 74) u77 77),Z2235,Z2235⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5192,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1629 32),Z6380,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),Z7331,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3505⟩,⟨⟨Z1010,Z5583,Z1010,Z1010⟩,⟨Z1834,Z6769,Z1834,Z1834⟩,⟨Z2677,Z7546,Z2677,Z2677⟩,Z3758⟩⟩,⟨⟨⟨Z193,Z4248,Z193,Z193⟩,⟨(R u96 Z1247 96),Z5870,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7065,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3074⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4905,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R (R Z1490 u13 13) u21 21),(R (R (R Z6174 u13 13) u74 74) u77 77),(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨(R u112 Z2279 112),(R Z7213 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3331⟩,⟨⟨Z777,Z5280,Z777,Z777⟩,⟨(R u96 Z1654 96),Z6446,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z7418 u13 13) u77 77) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3572⟩,⟨⟨Z1031,Z5687,Z1031,Z1031⟩,⟨Z1867,Z6799,Z1867,Z1867⟩,⟨(R Z2757 u50 50),Z7598,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3856,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1124 85),Z5748,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1930 37),(R Z6914 u74 74),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R u119 Z2873 119),Z7735,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R Z295 u69 69),Z4593,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 Z1338 89),Z5994,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2165,Z7098,Z2165,Z2165⟩,(R Z3126 u57 57)⟩,⟨⟨Z546,Z5017,Z546,Z546⟩,⟨(R u96 Z1548 96),(R Z6276 u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R Z7264 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3412⟩,⟨⟨Z926,Z5372,Z926,Z926⟩,⟨Z1757,Z6648,Z1757,Z1757⟩,⟨(R u113 Z2556 113),(R (R Z7472 u13 13) u77 77),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨(R u85 Z1185 85),Z5785,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2002 u55 55),Z6961,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2990,(R Z7777 u118 118),Z2990,Z2990⟩⟩,⟨⟨Z343,Z4701,Z343,Z343⟩,⟨(R u89 Z1401 89),Z6050,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2208,(R Z7164 u118 118),Z2208,Z2208⟩,(R Z3208 u118 118)⟩,⟨⟨Z599,Z5071,Z599,Z599⟩,⟨(R u32 Z1581 32),(R (R (R Z6330 u13 13) u77 77) u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2402 48),(R (R Z7301 u13 13) u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3460⟩,⟨⟨(R Z984 u81 81),Z5414,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1808,Z6735,Z1808,Z1808⟩,⟨Z2646,(R Z7496 u118 118),Z2646,Z2646⟩,Z3672⟩⟩,⟨⟨⟨Z181,Z4153,Z181,Z181⟩,⟨(R u32 Z1218 32),Z5852,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R Z7044 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z378,Z4828,Z378,Z378⟩,⟨(R u96 Z1444 96),Z6119,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2239,(R (R (R Z7196 u13 13) u74 74) u77 77),Z2239,Z2239⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z741,Z5230,Z741,Z741⟩,⟨(R u32 Z1642 32),Z6396,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2436 112),(R (R Z7401 u13 13) u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3512⟩,⟨⟨Z1015,Z5624,Z1015,Z1015⟩,⟨Z1846,(R (R Z6780 u13 13) u77 77),Z1846,Z1846⟩,⟨(R u49 Z2686 49),Z7551,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3763⟩⟩,⟨⟨⟨Z247,Z4333,Z247,Z247⟩,⟨(R u89 Z1292 89),(R (R Z5895 u13 13) u77 77),(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2116,(R (R Z7069 u13 13) u77 77),Z2116,Z2116⟩,Z3080⟩,⟨⟨Z478,Z4921,Z478,Z478⟩,⟨(R u89 (R u85 Z1503 85) 89),(R Z6200 u74 74),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2286 112),(R Z7221 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3339⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5292,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z6542,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),(R (R Z7444 u13 13) u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3589⟩,⟨⟨Z1039,Z5695,Z1039,Z1039⟩,⟨(R u37 Z1873 37),Z6809,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u119 Z2823 119),Z7603,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1133,Z5752,Z1133,Z1133⟩,⟨Z1950,(R (R Z6936 u13 13) u77 77),Z1950,Z1950⟩,⟨Z2959,(R Z7749 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z299,Z4605,Z299,Z299⟩,⟨(R Z1359 u74 74),Z6008,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2176,Z7105,Z2176,Z2176⟩,Z3141⟩,⟨⟨Z557,Z5027,Z557,Z557⟩,⟨(R u96 Z1558 96),(R (R Z6294 u13 13) u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),(R Z7276 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3427⟩,⟨⟨(R Z932 u81 81),Z5377,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1761,Z6668,Z1761,Z1761⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z7477 u13 13) u77 77),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3647⟩⟩,⟨⟨⟨Z161,Z3954,Z161,Z161⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5806,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u119 Z2022 119),Z6969,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2994 u121 121),Z7785,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z347 u69 69),Z4721,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1413,Z6080,Z1413,Z1413⟩,⟨Z2223,(R (R (R Z7173 u13 13) u74 74) u77 77),Z2223,Z2223⟩,(R u119 Z3248 119)⟩,⟨⟨(R Z614 u74 74),Z5105,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1601 96),(R (R Z6342 u13 13) u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),(R (R Z7306 u13 13) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3489⟩,⟨⟨Z989,Z5453,Z989,Z989⟩,⟨Z1815,Z6746,Z1815,Z1815⟩,⟨(R (R Z2651 u50 50) u51 51),Z7522,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3697⟩⟩,⟨⟨⟨Z185,Z4200,Z185,Z185⟩,⟨(R u96 Z1232 96),Z5857,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R Z7050 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3044⟩,⟨⟨Z386,Z4865,Z386,Z386⟩,⟨(R u96 Z1451 96),(R Z6149 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R (R (R Z7201 u13 13) u74 74) u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3320⟩,⟨⟨(R Z746 u13 13),Z5243,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1646 96),Z6414,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z7406 u13 13) u77 77) u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3533⟩,⟨⟨Z1019,Z5658,Z1019,Z1019⟩,⟨Z1851,(R (R Z6787 u13 13) u77 77),Z1851,Z1851⟩,⟨Z2742,(R Z7559 u118 118),Z2742,Z2742⟩,Z3769⟩⟩,⟨⟨⟨Z267,Z4361,Z267,Z267⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5954,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R Z2135 u121 121),(R (R Z7076 u13 13) u77 77),(R Z2135 u121 121),(R Z2135 u121 121)⟩,Z3099⟩,⟨⟨Z512,Z4933,Z512,Z512⟩,⟨(R u32 Z1520 32),(R (R Z6214 u74 74) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u37 Z2312 37),(R Z7226 u74 74),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3357⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5308,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1712,Z6560,Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R (R Z7450 u13 13) u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3614⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5702,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 Z1880 37),Z6815,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u119 Z2833 119),Z7615,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,Z5723,Z1095,Z1095⟩,⟨(R u37 Z1891 37),(R Z6864 u118 118),(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7622,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z288,Z4449,Z288,Z288⟩,⟨Z1327,(R Z5964 u74 74),Z1327,Z1327⟩,⟨Z2150,Z7082,Z2150,Z2150⟩,Z3105⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4947,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),(R (R Z6236 u13 13) u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2344 u77 77),(R Z7254 u74 74),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3385⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5353,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6584 u118 118),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2506 113),(R (R (R Z7456 u13 13) u77 77) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5765,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z6943 u13 13) u77 77),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7756,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z310,Z4629,Z310,Z310⟩,⟨(R u89 Z1388 89),(R Z6034 u74 74),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2188 u74 74),Z7142,(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z563,Z5059,Z563,Z563⟩,⟨(R u32 Z1574 32),(R (R Z6310 u13 13) u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R (R Z7284 u74 74) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3437⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5403,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6688 u118 118),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z7486 u13 13) u77 77),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3658⟩⟩,⟨⟨⟨Z172,Z4013,Z172,Z172⟩,⟨(R u32 Z1203 32),Z5815,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),(R Z7017 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,(R Z7826 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z353,Z4751,Z353,Z353⟩,⟨(R u32 Z1424 32),(R Z6102 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2230,(R Z7181 u74 74),Z2230,Z2230⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z694 u13 13),Z5163,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1606 96),Z6368,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),Z7323,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3498⟩,⟨⟨Z995,Z5480,Z995,Z995⟩,⟨Z1821,(R Z6754 u74 74),Z1821,Z1821⟩,⟨Z2673,Z7530,Z2673,Z2673⟩,Z3706⟩⟩,⟨⟨⟨Z190,Z4233,Z190,Z190⟩,⟨(R u96 Z1242 96),Z5866,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,Z7058,Z2083,Z2083⟩,(R Z3051 u121 121)⟩,⟨⟨Z405,Z4900,Z405,Z405⟩,⟨Z1466,Z6166,Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R Z7209 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3326⟩,⟨⟨(R Z773 u77 77),Z5264,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1651 96),Z6438,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),(R (R Z7414 u13 13) u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3542⟩,⟨⟨Z1028,Z5674,Z1028,Z1028⟩,⟨Z1860,Z6793,Z1860,Z1860⟩,⟨Z2750,Z7594,Z2750,Z2750⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3852,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1119 u21 21),Z5742,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6894,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R Z2865 u55 55),Z7631,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z292,Z4533,Z292,Z292⟩,⟨Z1333,Z5980,Z1333,Z1333⟩,⟨Z2156,Z7092,Z2156,Z2156⟩,Z3113⟩,⟨⟨Z542,Z5001,Z542,Z542⟩,⟨(R u32 Z1535 32),Z6260,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2348,(R Z7259 u74 74),Z2348,Z2348⟩,Z3395⟩,⟨⟨Z921,Z5362,Z921,Z921⟩,⟨Z1753,Z6632,Z1753,Z1753⟩,⟨(R u113 Z2550 113),(R (R Z7468 u13 13) u77 77),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1177 85),Z5776,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1988 37),Z6952,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2987,(R Z7762 u118 118),Z2987,Z2987⟩⟩,⟨⟨Z333,Z4673,Z333,Z333⟩,⟨(R u89 Z1397 89),(R (R Z6044 u13 13) u77 77),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2203,Z7156,Z2203,Z2203⟩,Z3184⟩,⟨⟨Z588,Z5065,Z588,Z588⟩,⟨(R u32 Z1578 32),(R (R Z6324 u13 13) u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R (R Z7297 u13 13) u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3454⟩,⟨⟨Z968,Z5409,Z968,Z968⟩,⟨Z1796,(R Z6731 u74 74),Z1796,Z1796⟩,⟨(R u113 Z2617 113),Z7492,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3665⟩⟩,⟨⟨⟨Z177,Z4088,Z177,Z177⟩,⟨(R u32 Z1212 32),Z5836,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),(R (R (R Z7038 u13 13) u74 74) u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3018⟩,⟨⟨Z359,Z4780,Z359,Z359⟩,⟨(R u32 Z1431 32),(R (R Z6110 u13 13) u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,(R (R (R Z7192 u13 13) u74 74) u77 77),Z2236,Z2236⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5196,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1630 32),(R Z6382 u118 118),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2433 112),Z7355,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3506⟩,⟨⟨Z1011,Z5586,Z1011,Z1011⟩,⟨Z1843,(R Z6774 u118 118),Z1843,Z1843⟩,⟨Z2678,(R Z7547 u118 118),Z2678,Z2678⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4277,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1281 89),Z5871,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7066,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3075⟩,⟨⟨Z471,Z4911,Z471,Z471⟩,⟨(R u89 (R u85 Z1497 85) 89),(R Z6182 u74 74),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2280 112),(R Z7217 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3333⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5284,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z6448,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),(R (R Z7420 u13 13) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3574⟩,⟨⟨Z1036,Z5692,Z1036,Z1036⟩,⟨Z1868,Z6800,Z1868,Z1868⟩,⟨(R Z2759 u50 50),Z7599,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3857,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1126 85),Z5749,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1931 37),(R (R Z6917 u13 13) u77 77),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R Z2892 u118 118),(R Z7736 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z296 u69 69),Z4597,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 Z1340 89),Z5996,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2167,Z7101,Z2167,Z2167⟩,(R Z3127 u57 57)⟩,⟨⟨Z547,Z5020,Z547,Z547⟩,⟨(R u96 Z1549 96),Z6288,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),(R Z7272 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3417⟩,⟨⟨Z927,Z5374,Z927,Z927⟩,⟨Z1758,(R Z6656 u118 118),Z1758,Z1758⟩,⟨(R u113 Z2557 113),(R (R Z7473 u13 13) u77 77),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3642⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,⟨(R u85 Z1186 85),Z5787,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u119 Z2009 119),Z6965,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2991,Z7779,Z2991,Z2991⟩⟩,⟨⟨Z344,Z4705,Z344,Z344⟩,⟨(R u89 Z1402 89),Z6068,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2209,(R Z7166 u118 118),Z2209,Z2209⟩,(R Z3210 u118 118)⟩,⟨⟨Z600,Z5075,Z600,Z600⟩,⟨(R u32 Z1582 32),(R (R (R Z6332 u13 13) u77 77) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z7302 u13 13) u77 77) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3462⟩,⟨⟨(R Z985 u81 81),Z5416,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1809,Z6741,Z1809,Z1809⟩,⟨Z2647,Z7498,Z2647,Z2647⟩,Z3675⟩⟩,⟨⟨⟨Z182,Z4169,Z182,Z182⟩,⟨(R u32 Z1219 32),Z5854,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),(R Z7046 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z379,Z4848,Z379,Z379⟩,⟨(R u96 Z1445 96),Z6130,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2240,(R (R (R (R Z7197 u13 13) u74 74) u77 77) u118 118),Z2240,Z2240⟩,Z3317⟩,⟨⟨Z742,Z5231,Z742,Z742⟩,⟨(R u96 Z1643 96),Z6398,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2437 112),(R (R Z7402 u13 13) u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3514⟩,⟨⟨Z1016,Z5636,Z1016,Z1016⟩,⟨Z1847,(R (R Z6783 u13 13) u77 77),Z1847,Z1847⟩,⟨(R u49 (R u37 Z2687 37) 49),(R Z7552 u118 118),(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,Z3764⟩⟩,⟨⟨⟨Z261,Z4349,Z261,Z261⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5930,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R Z2130 u121 121),(R (R Z7072 u13 13) u77 77),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3086⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4927,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1505 89),(R Z6208 u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2287 112),(R (R Z7222 u74 74) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3341⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5303,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6544,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2481 112),(R (R Z7446 u13 13) u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3591⟩,⟨⟨Z1040,Z5696,Z1040,Z1040⟩,⟨(R u37 Z1874 37),Z6811,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u119 Z2830 119),Z7604,(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,Z5756,Z1138,Z1138⟩,⟨Z1963,(R (R Z6937 u13 13) u77 77),Z1963,Z1963⟩,⟨Z2962,Z7751,Z2962,Z2962⟩⟩,⟨⟨Z300,Z4609,Z300,Z300⟩,⟨Z1360,(R Z6010 u118 118),Z1360,Z1360⟩,⟨(R Z2184 u74 74),(R Z7132 u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3147⟩,⟨⟨Z559,Z5028,Z559,Z559⟩,⟨(R u96 Z1559 96),(R (R Z6295 u13 13) u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),(R (R Z7278 u74 74) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3430⟩,⟨⟨(R Z933 u81 81),Z5381,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1762,Z6672,Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R (R Z7478 u13 13) u77 77),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3973,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5807,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u119 Z2023 119),Z6970,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2995 u121 121),Z7796,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z348 u69 69),Z4729,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1414 32),(R Z6084 u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,(R Z7174 u74 74),Z2226,Z2226⟩,(R u119 Z3251 119)⟩,⟨⟨Z616,Z5125,Z616,Z616⟩,⟨(R u96 Z1602 96),(R (R Z6344 u13 13) u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),Z7307,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3491⟩,⟨⟨Z990,Z5455,Z990,Z990⟩,⟨Z1817,(R Z6748 u74 74),Z1817,Z1817⟩,⟨(R (R Z2652 u50 50) u51 51),Z7524,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3699⟩⟩,⟨⟨⟨Z186,Z4212,Z186,Z186⟩,⟨(R u96 Z1235 96),Z5859,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R Z7051 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3046 u121 121)⟩,⟨⟨Z391,Z4866,Z391,Z391⟩,⟨(R u96 Z1452 96),(R Z6150 u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R Z7202 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3321⟩,⟨⟨(R Z748 u13 13),Z5256,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1647 96),Z6416,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2465 48),(R (R Z7408 u13 13) u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3536⟩,⟨⟨Z1023,Z5661,Z1023,Z1023⟩,⟨Z1852,(R (R (R Z6788 u13 13) u77 77) u118 118),Z1852,Z1852⟩,⟨Z2743,(R Z7560 u118 118),Z2743,Z2743⟩,Z3771⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4385,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5956,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨Z2136,(R (R (R Z7077 u13 13) u77 77) u118 118),Z2136,Z2136⟩,Z3100⟩,⟨⟨Z518,Z4935,Z518,Z518⟩,⟨(R u32 Z1521 32),(R (R Z6216 u74 74) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,(R Z7248 u74 74),Z2327,Z2327⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5309,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z6564,Z1723,Z1723⟩,⟨(R u112 Z2485 112),(R (R Z7451 u13 13) u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3615⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5704,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u37 Z1881 37),Z6816,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7616,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,Z5724,Z1114,Z1114⟩,⟨(R u37 (R Z1892 u33 33) 37),(R Z6869 u118 118),(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z2840,(R Z7624 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z289,Z4461,Z289,Z289⟩,⟨(R Z1329 u25 25),(R (R Z5970 u13 13) u77 77),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2153,Z7086,Z2153,Z2153⟩,Z3107⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4956,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z6240,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7255 u74 74),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3390⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5357,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1749,Z6592,Z1749,Z1749⟩,⟨(R u113 Z2509 113),(R (R Z7458 u13 13) u77 77),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1171 u21 21) u55 55),Z5771,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R (R Z1975 u101 101) u118 118),(R (R Z6944 u13 13) u77 77),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7757,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z320,Z4649,Z320,Z320⟩,⟨(R u89 Z1389 89),(R Z6036 u74 74),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2189,Z7143,Z2189,Z2189⟩,Z3158⟩,⟨⟨Z564,Z5060,Z564,Z564⟩,⟨(R u32 Z1575 32),(R (R Z6314 u13 13) u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R Z7290 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3439⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5404,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6704,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z7487 u13 13) u77 77),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3660⟩⟩,⟨⟨⟨Z173,Z4017,Z173,Z173⟩,⟨(R u32 Z1206 32),Z5816,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),Z7021,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3005,Z7831,Z3005,Z3005⟩⟩,⟨⟨Z354,Z4758,Z354,Z354⟩,⟨(R u32 Z1425 32),(R Z6104 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2231,(R Z7186 u74 74),Z2231,Z2231⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z695 u13 13),Z5164,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1607 96),Z6374,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),Z7325,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3500⟩,⟨⟨Z999,Z5505,Z999,Z999⟩,⟨Z1822,(R Z6755 u74 74),Z1822,Z1822⟩,⟨Z2675,Z7532,Z2675,Z2675⟩,Z3708⟩⟩,⟨⟨⟨Z191,Z4236,Z191,Z191⟩,⟨(R u96 Z1244 96),Z5867,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7062,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3052⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4903,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R (R (R Z1487 u13 13) u21 21) u25 25),Z6168,(R (R (R Z1487 u13 13) u21 21) u25 25),(R (R (R Z1487 u13 13) u21 21) u25 25)⟩,⟨(R u112 Z2274 112),(R (R Z7210 u74 74) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3327⟩,⟨⟨(R Z774 u77 77),Z5266,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1652 96),Z6440,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),(R (R Z7416 u13 13) u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3564⟩,⟨⟨Z1029,Z5679,Z1029,Z1029⟩,⟨Z1865,Z6796,Z1865,Z1865⟩,⟨Z2754,Z7595,Z2754,Z2754⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,Z5743,Z1121,Z1121⟩,⟨Z1924,(R (R (R Z6902 u13 13) u74 74) u77 77),Z1924,Z1924⟩,⟨Z2866,Z7632,Z2866,Z2866⟩⟩,⟨⟨Z293,Z4564,Z293,Z293⟩,⟨(R u89 Z1335 89),Z5990,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2162,Z7093,Z2162,Z2162⟩,Z3115⟩,⟨⟨Z544,Z5002,Z544,Z544⟩,⟨(R u96 Z1546 96),Z6268,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R Z7262 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3397⟩,⟨⟨Z922,Z5368,Z922,Z922⟩,⟨Z1755,(R Z6636 u118 118),Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R (R (R Z7469 u13 13) u77 77) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5777,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u37 Z1990 37),Z6953,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2988,Z7766,Z2988,Z2988⟩⟩,⟨⟨Z334,Z4693,Z334,Z334⟩,⟨(R u89 Z1399 89),Z6046,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2204,Z7157,Z2204,Z2204⟩,(R Z3206 u118 118)⟩,⟨⟨Z590,Z5066,Z590,Z590⟩,⟨(R u32 Z1579 32),(R (R Z6326 u13 13) u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),(R (R Z7298 u13 13) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3455⟩,⟨⟨Z972,Z5410,Z972,Z972⟩,⟨Z1798,(R (R Z6733 u13 13) u77 77),Z1798,Z1798⟩,⟨Z2628,Z7494,Z2628,Z2628⟩,Z3668⟩⟩,⟨⟨⟨Z179,Z4101,Z179,Z179⟩,⟨(R u32 Z1215 32),Z5837,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R Z7039 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z374,Z4782,Z374,Z374⟩,⟨(R u32 Z1432 32),(R (R Z6112 u13 13) u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2237,(R (R (R Z7193 u13 13) u74 74) u77 77),Z2237,Z2237⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z723 u74 74),Z5202,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1633 32),Z6390,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2434 112),Z7369,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3508⟩,⟨⟨Z1012,Z5591,Z1012,Z1012⟩,⟨Z1844,Z6776,Z1844,Z1844⟩,⟨Z2679,Z7549,Z2679,Z2679⟩,Z3760⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4293,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u89 Z1283 89),Z5872,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2110,Z7067,Z2110,Z2110⟩,Z3077⟩,⟨⟨Z472,Z4912,Z472,Z472⟩,⟨(R u89 Z1499 89),(R Z6184 u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2281 112),(R Z7218 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3335⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5288,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z6534,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),(R (R Z7421 u13 13) u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3575⟩,⟨⟨Z1037,Z5693,Z1037,Z1037⟩,⟨Z1869,(R Z6801 u118 118),Z1869,Z1869⟩,⟨(R u119 Z2821 119),(R Z7600 u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1127 85),Z5750,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1934 37),(R (R Z6932 u13 13) u77 77),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2946,Z7738,Z2946,Z2946⟩⟩,⟨⟨(R Z297 u69 69),Z4601,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 Z1342 89),Z6002,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2168,(R Z7102 u118 118),Z2168,Z2168⟩,(R Z3130 u57 57)⟩,⟨⟨Z548,Z5022,Z548,Z548⟩,⟨(R u96 Z1556 96),Z6292,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R (R Z7273 u74 74) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3420⟩,⟨⟨(R Z930 u81 81),Z5375,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1759,Z6662,Z1759,Z1759⟩,⟨(R u113 Z2558 113),(R (R (R Z7474 u13 13) u77 77) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3644⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5788,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 Z2013 119),(R Z6966 u118 118),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2992,Z7780,Z2992,Z2992⟩⟩,⟨⟨Z345,Z4713,Z345,Z345⟩,⟨Z1403,Z6074,Z1403,Z1403⟩,⟨Z2217,Z7170,Z2217,Z2217⟩,Z3211⟩,⟨⟨(R Z612 u74 74),Z5078,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1599 96),(R (R Z6338 u13 13) u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R (R Z7304 u13 13) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3465⟩,⟨⟨(R Z986 u81 81),Z5417,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1812,(R Z6743 u118 118),Z1812,Z1812⟩,⟨Z2648,Z7499,Z2648,Z2648⟩,Z3677⟩⟩,⟨⟨⟨Z183,Z4181,Z183,Z183⟩,⟨(R u32 Z1221 32),Z5855,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),(R Z7047 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3032⟩,⟨⟨Z380,Z4859,Z380,Z380⟩,⟨(R u96 Z1446 96),Z6132,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2241,(R (R (R Z7199 u13 13) u74 74) u77 77),Z2241,Z2241⟩,Z3318⟩,⟨⟨Z743,Z5233,Z743,Z743⟩,⟨(R u96 Z1644 96),Z6400,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2457 48),(R (R Z7404 u13 13) u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3515⟩,⟨⟨Z1017,Z5649,Z1017,Z1017⟩,⟨Z1848,(R (R Z6784 u13 13) u77 77),Z1848,Z1848⟩,⟨(R u49 (R u37 Z2698 37) 49),Z7555,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3765⟩⟩,⟨⟨⟨Z262,Z4353,Z262,Z262⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z5934 u118 118),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z2133 u121 121),(R (R Z7073 u13 13) u77 77),(R Z2133 u121 121),(R Z2133 u121 121)⟩,Z3092⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4930,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u85 Z1507 85),(R Z6210 u74 74),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2295,(R Z7224 u74 74),Z2295,Z2295⟩,Z3351⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5305,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6548,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2482 112),(R (R Z7447 u13 13) u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3595⟩,⟨⟨Z1041,Z5697,Z1041,Z1041⟩,⟨(R u37 Z1875 37),Z6812,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u119 Z2831 119),Z7612,(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3862,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u118 118),Z5760,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1971 u101 101) u118 118),(R (R Z6939 u13 13) u77 77),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2965,Z7752,Z2965,Z2965⟩⟩,⟨⟨Z302,Z4613,Z302,Z302⟩,⟨Z1380,(R Z6012 u118 118),Z1380,Z1380⟩,⟨(R Z2185 u74 74),Z7136,(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z560,Z5036,Z560,Z560⟩,⟨(R u96 Z1560 96),(R (R Z6296 u13 13) u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),(R Z7280 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3433⟩,⟨⟨(R Z934 u81 81),Z5389,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1763,(R Z6678 u118 118),Z1763,Z1763⟩,⟨(R u113 Z2604 113),(R (R (R Z7480 u13 13) u77 77) u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3981,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u119 Z1192 119),Z5809,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z2025 u101 101),Z6992,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2996 u121 121),(R Z7818 u118 118),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R Z349 u69 69),Z4732,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1418 32),Z6090,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2227,(R Z7175 u74 74),Z2227,Z2227⟩,(R u119 Z3254 119)⟩,⟨⟨(R Z617 u74 74),Z5128,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1603 96),(R (R Z6346 u13 13) u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),Z7310,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3493⟩,⟨⟨Z991,Z5464,Z991,Z991⟩,⟨Z1818,(R (R (R Z6749 u13 13) u74 74) u77 77),Z1818,Z1818⟩,⟨Z2664,Z7525,Z2664,Z2664⟩,Z3701⟩⟩,⟨⟨⟨Z187,Z4217,Z187,Z187⟩,⟨(R u96 Z1236 96),Z5861,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),(R Z7052 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3047 u121 121)⟩,⟨⟨Z400,Z4874,Z400,Z400⟩,⟨(R u96 Z1456 96),(R Z6152 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),(R Z7205 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3322⟩,⟨⟨Z749,Z5257,Z749,Z749⟩,⟨(R u96 Z1648 96),Z6426,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2469 48),(R (R Z7409 u13 13) u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3538⟩,⟨⟨Z1024,Z5668,Z1024,Z1024⟩,⟨Z1854,(R (R Z6790 u13 13) u77 77),Z1854,Z1854⟩,⟨Z2744,Z7588,Z2744,Z2744⟩,Z3773⟩⟩,⟨⟨⟨Z284,Z4389,Z284,Z284⟩,⟨Z1307,Z5958,Z1307,Z1307⟩,⟨Z2144,(R (R Z7079 u13 13) u77 77),Z2144,Z2144⟩,Z3101⟩,⟨⟨Z519,Z4939,Z519,Z519⟩,⟨(R u32 Z1522 32),(R Z6224 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2333,(R Z7250 u74 74),Z2333,Z2333⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5310,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6568,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2487 112),(R (R Z7452 u13 13) u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3616⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5706,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1885 37),Z6817,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7618 u118 118),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29721 ok29721)
