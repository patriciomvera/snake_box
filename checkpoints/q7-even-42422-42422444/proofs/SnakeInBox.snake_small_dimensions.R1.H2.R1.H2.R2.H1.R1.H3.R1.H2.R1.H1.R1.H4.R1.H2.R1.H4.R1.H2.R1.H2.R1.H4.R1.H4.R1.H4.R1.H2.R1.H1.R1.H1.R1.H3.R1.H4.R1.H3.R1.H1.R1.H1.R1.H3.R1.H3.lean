import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s16836 : Store4 := (node (node (node (node (node (node (lf 1597573) (lf 9372063014101892137072) (lf 1597573) (lf 1597573)) (lf 12416639145) (lf 729121) (lf 3260771)) (node (node (lf 7674638256168252850316) (lf 1157555960211685458) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 499745) (lf 1974385) (lf 1135017070347386952)) (node (node (lf 8117414157133615939724) (lf 9076545759876487626766) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 61028197523471) (lf 1144052860663513274) (lf 7822131141761518780444)) (node (node (lf 1417381) (lf 1044919782925189146) (lf 1417381) (lf 1417381)) (lf 8120901657) (lf 3359007) (lf 8855364989270316662824))) (node (node (node (lf 11342585989) (lf 1157562552718147598) (lf 11342585989) (lf 11342585989)) (lf 16845873339) (lf 2105553) (lf 3449251)) (node (node (lf 12282224793) (lf 6051225687487578062860) (lf 12282224793) (lf 12282224793)) (lf 1450145) (lf 16980582613) (lf 6641512492847125954576)) (node (node (lf 270361) (lf 8560235084195285319694) (lf 270361) (lf 270361)) (lf 14027448521) (lf 140204578889967) (lf 7527109337371195686940)) (node (node (lf 16040583343) (lf 90164651507748) (lf 16040583343) (lf 16040583343)) (lf 138003676356819) (lf 3162419) (lf 9150512902146787754038))) (node (node (node (lf 42333143965709) (lf 1044925280483049505) (lf 42333143965709) (lf 42333143965709)) (lf 12685107381) (lf 136355549880520) (lf 3383707)) (node (node (lf 12416393365) (lf 1071933684510670860) (lf 12416393365) (lf 12416393365)) (lf 954875284410613892) (lf 140204444672183) (lf 9372080975723843518480)) (node (node (lf 1324087980348211239) (lf 7748380189865518874644) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 1089988771796639938) (lf 2105599) (lf 6862945487022662680606)) (node (node (lf 11879686313) (lf 882796791127900198) (lf 11879686313) (lf 11879686313)) (lf 8389369885) (lf 3260741) (lf 9371909862027747311674))) (node (node (node (lf 43432789811215) (lf 141301337702450) (lf 43432789811215) (lf 43432789811215)) (lf 12819325111) (lf 1957999) (lf 963877533110681628)) (node (node (lf 119859250970779) (lf 9076491716680959082510) (lf 119859250970779) (lf 119859250970779)) (lf 181426532859982) (lf 136905775456441) (lf 8043492068447412797464)) (node (node (lf 12416524453) (lf 738675004639838234) (lf 12416524453) (lf 12416524453)) (lf 1761367) (lf 3440913) (lf 8043681222930297585694)) (node (node (lf 12416639143) (lf 107756837699634) (lf 12416639143) (lf 12416639143)) (lf 8523603999) (lf 3277139) (lf 9371909873022863589454)))) (node (node (node (node (lf 1351813) (lf 137449759055994) (lf 1351813) (lf 1351813)) (lf 12416622745) (lf 1827037) (lf 3211631)) (node (node (lf 46732801155093) (lf 1157560359734657128) (lf 46732801155093) (lf 46732801155093)) (lf 401441) (lf 16175194345) (lf 1135023667417153620)) (node (node (lf 52231030431771) (lf 945833992576712718) (lf 52231030431771) (lf 52231030431771)) (lf 130856783577295) (lf 1711438235534573660) (lf 9297870667660967264284)) (node (node (lf 11879686285) (lf 9224317877447106904090) (lf 11879686285) (lf 11879686285)) (lf 14564368585) (lf 3195173) (lf 9372026945722454507560))) (node (node (node (lf 13490266245) (lf 1157552657516003348) (lf 13490266245) (lf 13490266245)) (lf 1126004373065261210) (lf 1990851) (lf 3187075)) (node (node (lf 12215107736) (lf 738667309400621068) (lf 12215107736) (lf 12215107736)) (lf 1614019) (lf 138555110080724) (lf 5829873768000938803216)) (node (node (lf 1319065) (lf 8781695092272004923406) (lf 1319065) (lf 1319065)) (lf 16174948557) (lf 140204578824383) (lf 9150422815860589019164)) (node (node (lf 131404458745999) (lf 1107975676206039076) (lf 131404458745999) (lf 131404458745999)) (lf 999920078253867162) (lf 3391797) (lf 9298140897932261146678))) (node (node (node (lf 95118293082253) (lf 141298384814118) (lf 95118293082253) (lf 95118293082253)) (lf 12685058221) (lf 1117024664621220008) (lf 878287699444989976)) (node (node (lf 50029859676187) (lf 666610813532012558) (lf 50029859676187) (lf 50029859676187)) (lf 5839118407) (lf 1144050661371822262) (lf 6641530511643681980440)) (node (node (lf 12215238823) (lf 9224119715764967358484) (lf 12215238823) (lf 12215238823)) (lf 46734814781461) (lf 3187075) (lf 8043564129339985739806)) (node (node (lf 168228903354419) (lf 9224254833649393369126) (lf 168228903354419) (lf 168228903354419)) (lf 14832853149) (lf 3375433) (lf 9371927876426256826426))) (node (node (node (lf 95668115996815) (lf 107760797139012) (lf 95668115996815) (lf 95668115996815)) (lf 12819292335) (lf 62129856700463) (lf 981891931754414110)) (node (node (lf 51129237069845) (lf 7231862345302922264590) (lf 51129237069845) (lf 51129237069845)) (lf 6241755149) (lf 9445854497302006923448) (lf 9371657641756916432920)) (node (node (lf 12483674284) (lf 747682203894595610) (lf 12483674284) (lf 12483674284)) (lf 14967038163) (lf 3277077) (lf 8043744273325080887326)) (node (node (lf 16577454263) (lf 137447141326898) (lf 16577454263) (lf 16577454263)) (lf 14967070879) (lf 3424597) (lf 9371927887421373104206)))) (node (node (node (node (lf 13221601413) (lf 725164211931660302) (lf 13221601413) (lf 13221601413)) (lf 16711622809) (lf 1826977) (lf 3441009)) (node (node (lf 99516339658901) (lf 1126035157578367094) (lf 99516339658901) (lf 99516339658901)) (lf 1564833) (lf 9445818464106941382832) (lf 1135026965952036954)) (node (node (lf 10671579279) (lf 882783596988366862) (lf 10671579279) (lf 10671579279)) (lf 1071978771065200782) (lf 2072827) (lf 8043555121041219354652)) (node (node (lf 11879702695) (lf 9224480007033692536858) (lf 11879702695) (lf 11879702695)) (lf 16711884953) (lf 3211559) (lf 8043618181331607306286))) (node (node (node (lf 13490266265) (lf 945844442769276954) (lf 13490266265) (lf 13490266265)) (lf 4094124061) (lf 66528037642281) (lf 3375485)) (node (node (lf 1253401) (lf 8781397853597086302220) (lf 1253401) (lf 1253401)) (lf 178125984563269) (lf 138555109834932) (lf 7379409277394614468624)) (node (node (lf 160531650773029) (lf 7748326146669990330388) (lf 160531650773029) (lf 160531650773029)) (lf 16174948497) (lf 9445881521099733975230) (lf 8043708243428550230044)) (node (node (lf 3288702993) (lf 9224443983734231646244) (lf 3288702993) (lf 3288702993)) (lf 6241869909) (lf 3408193) (lf 9372080996614564446262))) (node (node (node (lf 774704907479523460) (lf 1157555957258895398) (lf 774704907479523460) (lf 774704907479523460)) (lf 16980091053) (lf 16980517069) (lf 878300893584719896)) (node (node (lf 1270064576834289691) (lf 9224038647673139658766) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 12101532535098593321028) (lf 13872528070710259417176) (lf 7895909108658213191704)) (node (node (lf 10920940896786848227364) (lf 9224254823753788719124) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 14832804051) (lf 3449251) (lf 8043600158137004769310)) (node (node (lf 29140480991253) (lf 1125991174495584294) (lf 29140480991253) (lf 29140480991253)) (lf 16980353229) (lf 3162443) (lf 9372026963314640552008))) (node (node (node (lf 1187857) (lf 115457378631750) (lf 1187857) (lf 1187857)) (lf 17114325167) (lf 140203907735759) (lf 1116999921515298860)) (node (node (lf 85837127663781805736230924) (lf 8781388847497343172622) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 13758931085) (lf 68727731871803) (lf 9372080980121890029592)) (node (node (lf 1417261) (lf 8560036932408750424090) (lf 1417261) (lf 1417261)) (lf 5973401685) (lf 3424537) (lf 9371927861033094037534)) (node (node (lf 3825655833) (lf 1126007667170000964) (lf 3825655833) (lf 3825655833)) (lf 17114587343) (lf 3440993) (lf 9150566962934502342742)))) (node (node (node (node (lf 319503) (lf 141296774201358) (lf 319503) (lf 319503)) (lf 67624193450011) (lf 1810593) (lf 3539313)) (node (node (lf 954848893111279748) (lf 639588117598289932) (lf 954848893111279748) (lf 954848893111279748)) (lf 2105533) (lf 16846348531) (lf 5756068777307456864272)) (node (node (lf 8191210140627843104910) (lf 1044913185855422478) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5436448785) (lf 69827243729007) (lf 8043591149838238384156)) (node (node (lf 12819226791) (lf 7748380198661611896868) (lf 12819226791) (lf 12819226791)) (lf 6107586587) (lf 3457325) (lf 8043618185729653817398))) (node (node (node (lf 109962438312068) (lf 1107974029354909722) (lf 109962438312068) (lf 109962438312068)) (lf 8389107765) (lf 136905372803273) (lf 3473789)) (node (node (lf 1253525) (lf 1125976880844259340) (lf 1253525) (lf 1253525)) (lf 112713432342661) (lf 66528440148023) (lf 8043492064049366286352)) (node (node (lf 98967322140804) (lf 9224110708565712601108) (lf 98967322140804) (lf 98967322140804)) (lf 185823505580115) (lf 1056895) (lf 9298140883638609985564)) (node (node (lf 11879702701) (lf 1044926379994791974) (lf 11879702701) (lf 11879702701)) (lf 8389369941) (lf 3522881) (lf 9371873833230728282170))) (node (node (node (lf 918828892453707908) (lf 1125991174495322145) (lf 918828892453707908) (lf 918828892453707908)) (lf 8523341883) (lf 16913400012) (lf 878304192388087836)) (node (node (lf 102265185861787) (lf 693632412638461966) (lf 102265185861787) (lf 102265185861787)) (lf 1044953874766045380) (lf 13872528070709319761976) (lf 6346391613663047041048)) (node (node (lf 12416524455) (lf 1107966880113016852) (lf 12416524455) (lf 12416524455)) (lf 14564368533) (lf 3260685) (lf 8855274911780210950174)) (node (node (lf 12148056213) (lf 8781695105466144456742) (lf 12148056213) (lf 12148056213)) (lf 8523604059) (lf 3293515) (lf 8043744299713359953998))) (node (node (node (lf 9731956877) (lf 141303216980038) (lf 9731956877) (lf 9731956877)) (lf 516145) (lf 139654084813006) (lf 981891933365026870)) (node (node (lf 103914386137229) (lf 7231871352502177021966) (lf 103914386137229) (lf 103914386137229)) (lf 7449731143) (lf 13946306040904549089338) (lf 6862900449926877265948)) (node (node (lf 11879686309) (lf 84667093368858) (lf 11879686309) (lf 11879686309)) (lf 8120901717) (lf 3277083) (lf 7600959370658021179432)) (node (node (lf 3825541145) (lf 1108013059601662022) (lf 3825541145) (lf 3825541145)) (lf 778321) (lf 3539297) (lf 9372026971011221946454))))) (node (node (node (node (node (lf 1589380) (lf 9372081028500401651824) (lf 1589380) (lf 1589380)) (lf 12416639129) (lf 1056849) (lf 3309923)) (node (node (lf 1220629) (lf 1157560358258262098) (lf 1220629) (lf 1220629)) (lf 466993) (lf 13577380161132323012656) (lf 981897981551394894)) (node (node (lf 8117414157133615890572) (lf 9224119712466432475150) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 61029271330831) (lf 1144052860663316666) (lf 8043492070646436053020)) (node (node (lf 12684992653) (lf 1071941381092065306) (lf 12684992653) (lf 12684992653)) (lf 14564384981) (lf 3408159) (lf 9150512894450206359592))) (node (node (node (lf 13490069637) (lf 141297176854548) (lf 13490069637) (lf 13490069637)) (lf 12819325083) (lf 1712289) (lf 3473785)) (node (node (lf 14429708441) (lf 6125012663782550487052) (lf 14429708441) (lf 14429708441)) (lf 2105521) (lf 16980582581) (lf 8855121781696298680336)) (node (node (lf 270353) (lf 8781596013080202592270) (lf 270353) (lf 270353)) (lf 16174948559) (lf 140204578889951) (lf 7822257242551085383708)) (node (node (lf 16040452239) (lf 882795691616272420) (lf 16040452239) (lf 16040452239)) (lf 138003676356763) (lf 3277107) (lf 9371900852629469298742))) (node (node (node (lf 42334217707533) (lf 1125990074983677985) (lf 42334217707533) (lf 42334217707533)) (lf 12685107373) (lf 136355549880488) (lf 3473791)) (node (node (lf 14564139161) (lf 1107962482066505740) (lf 14564139161) (lf 14564139161)) (lf 47834058006599) (lf 136905775308983) (lf 5829873772398985314328)) (node (node (lf 100617059377319) (lf 8560036929110215540756) (lf 100617059377319) (lf 100617059377319)) (lf 1089990970819895490) (lf 2105597) (lf 8043537107742221467678)) (node (node (lf 11879686289) (lf 7748515307749944885286) (lf 11879686289) (lf 11879686289)) (lf 14832853205) (lf 3293509) (lf 8855419042361449857082))) (node (node (node (lf 43433863553039) (lf 127550328553505) (lf 43433863553039) (lf 43433863553039)) (lf 12819325103) (lf 69826572574827) (lf 981891931620196380)) (node (node (lf 1286173) (lf 9224065669270903930894) (lf 1286173) (lf 1286173)) (lf 1679437) (lf 136905775325369) (lf 8855148807692109463576)) (node (node (lf 15637881001) (lf 738675005982015514) (lf 15637881001) (lf 15637881001)) (lf 65427317907539) (lf 3457297) (lf 8043699237328807100446)) (node (node (lf 135802102669479) (lf 115454224416818) (lf 135802102669479) (lf 135802102669479)) (lf 14967070935) (lf 3293523) (lf 8855419053356566134862)))) (node (node (node (node (lf 1613957) (lf 725164211797442572) (lf 1613957) (lf 1613957)) (lf 16711622837) (lf 1827033) (lf 3244399)) (node (node (lf 1243022086335823893) (lf 1157562558757945448) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 96718788214909369626001440) (lf 16175194321) (lf 1135024766928781398)) (node (node (lf 10551816850933027127310) (lf 1071934784022134798) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 122059751022734) (lf 1711438235534573628) (lf 9371657643955939688476)) (node (node (lf 12684992653) (lf 9076843004048964386842) (lf 12684992653) (lf 12684992653)) (lf 16711885013) (lf 3260709) (lf 9372080988917983051816))) (node (node (node (lf 11342651537) (lf 1125988427461771284) (lf 11342651537) (lf 11342651537)) (lf 1548349) (lf 1982658) (lf 3219847)) (node (node (lf 14362591384) (lf 747674507313201164) (lf 14362591384) (lf 14362591384)) (lf 1728707) (lf 138555110080692) (lf 6862891436130552741904)) (node (node (lf 1319057) (lf 9224443971639603740686) (lf 1319057) (lf 1319057)) (lf 14027432081) (lf 140204310388959) (lf 9297996768450533867548)) (node (node (lf 8781505959783715618958) (lf 1125990074983956516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1126021967399051418) (lf 3359035) (lf 9150666024534118629430))) (node (node (node (lf 112710479126669) (lf 945847192018108454) (lf 112710479126669) (lf 112710479126669)) (lf 12685058205) (lf 8255299691) (lf 878288798956634136)) (node (node (lf 50031738724379) (lf 666610814874189838) (lf 50031738724379) (lf 50031738724379)) (lf 1468220762757857351) (lf 1117028513516011702) (lf 6862891440528599253016)) (node (node (lf 1384489) (lf 81368558485524) (lf 1384489) (lf 1384489)) (lf 12544200349672429731860) (lf 3252619) (lf 6862999530218191224862)) (node (node (lf 168229171789875) (lf 945847186716409894) (lf 168229171789875) (lf 168229171789875)) (lf 14832804045) (lf 3424585) (lf 8855365006862502707272))) (node (node (node (lf 113260302041231) (lf 945863679390810145) (lf 113260302041231) (lf 113260302041231)) (lf 12819292319) (lf 69826438094895) (lf 981891932425502760)) (node (node (lf 33537051025421) (lf 738668408912248846) (lf 33537051025421) (lf 33537051025421)) (lf 12249052440094493409292) (lf 2056315) (lf 9371765728147973521432)) (node (node (lf 1425580) (lf 7231871359099246788634) (lf 1425580) (lf 1425580)) (lf 16577650899) (lf 3293461) (lf 8855419026968287068190)) (node (node (lf 16577388711) (lf 945863679390826564) (lf 16577388711) (lf 16577388711)) (lf 14967038159) (lf 3539285) (lf 9150666037728258162766)))) (node (node (node (node (lf 11074183301) (lf 1157516373229092878) (lf 11074183301) (lf 11074183301)) (lf 9150418326558640242840) (lf 1810649) (lf 3457393)) (node (node (lf 117108525703317) (lf 1157562559697469558) (lf 117108525703317) (lf 117108525703317)) (lf 2105535) (lf 2023667) (lf 1144034165206794330)) (node (node (lf 122606218076303) (lf 7748515294555805351950) (lf 122606218076303) (lf 122606218076303)) (lf 130856783569038) (lf 16980599005) (lf 9297933718055750565916)) (node (node (lf 11879702671) (lf 747687701452734500) (lf 11879702671) (lf 11879702671)) (lf 1794139) (lf 3424553) (lf 7896134300734210031662))) (node (node (node (lf 92369178460292) (lf 1157540563290570778) (lf 92369178460292) (lf 92369178460292)) (lf 8389107771) (lf 62129453998121) (lf 3391869)) (node (node (lf 10330573028833030774804) (lf 9076545758776975998988) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 178126521434181) (lf 2023543) (lf 7526983229984559317008)) (node (node (lf 160532187643941) (lf 6125057704176870785044) (lf 160532187643941) (lf 160532187643941)) (lf 1728595) (lf 9445881521099197104318) (lf 8043735265026314502172)) (node (node (lf 3288670225) (lf 882796790993535014) (lf 3288670225) (lf 3288670225)) (lf 6241869901) (lf 3440961) (lf 8043699252721969889338))) (node (node (node (lf 918820095555379332) (lf 1107976775717404705) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228341815) (lf 16980517037) (lf 981891931351760920)) (node (node (lf 102815008792731) (lf 6125012664882062114830) (lf 102815008792731) (lf 102815008792731)) (lf 15638012101) (lf 13872528070710259417144) (lf 8043483061248158040088)) (node (node (lf 11342766245) (lf 945837291111759892) (lf 11342766245) (lf 11342766245)) (lf 14295916741) (lf 3482023) (lf 7379535385880762466334)) (node (node (lf 11363464596172608782356) (lf 8781596026274342125606) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738461) (lf 3195211) (lf 9372081006510169096264))) (node (node (node (lf 82209907429036952849072140) (lf 141301337702470) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 17114325151) (lf 140203907735727) (lf 927848737702264884)) (node (node (lf 86322065875085) (lf 9076536752677232869390) (lf 86322065875085) (lf 86322065875085)) (lf 14832738445) (lf 69827243499579) (lf 6346391615862070296604)) (node (node (lf 1351112876781576228) (lf 8781397861293667696666) (lf 1351112876781576228) (lf 1351112876781576228)) (lf 8120901719) (lf 3490073) (lf 9372026940224896368670)) (node (node (lf 8120639543) (lf 1044950569250865222) (lf 8120639543) (lf 8120639543)) (lf 14966972575) (lf 3473761) (lf 9298140915524447191126)))) (node (node (node (node (lf 581647) (lf 1157552657113350158) (lf 581647) (lf 581647)) (lf 67623924949019) (lf 1777873) (lf 3252619)) (node (node (lf 954862087519273109) (lf 7748272099076415275020) (lf 954862087519273109) (lf 954862087519273109)) (lf 1515697) (lf 16577880275) (lf 5829855753602429288464)) (node (node (lf 1318945) (lf 1071934784022298638) (lf 1318945) (lf 1318945)) (lf 7583965257) (lf 69826975227999) (lf 6863008536317934354460)) (node (node (lf 11745419407) (lf 8560036937906308562980) (lf 11745419407) (lf 11745419407)) (lf 67626072694811) (lf 3506477) (lf 9297996782744185028662))) (node (node (node (lf 109962438312080) (lf 1157560354500165658) (lf 109962438312080) (lf 109962438312080)) (lf 4094009373) (lf 136905372803241) (lf 3506557)) (node (node (lf 12416393365) (lf 882782497476739084) (lf 12416393365) (lf 12416393365)) (lf 117111747289221) (lf 69826975031351) (lf 8043618164838932889616)) (node (node (lf 98967590576260) (lf 747678905359712276) (lf 98967590576260) (lf 98967590576260)) (lf 185823505596499) (lf 1056893) (lf 9371927859933582409756)) (node (node (lf 11879702697) (lf 1071947978161668134) (lf 11879702697) (lf 11879702697)) (lf 6241820701) (lf 3547567) (lf 8043735281518988918842))) (node (node (node (lf 1171471) (lf 1157562554328760358) (lf 1171471) (lf 1171471)) (lf 4228309023) (lf 16913399980) (lf 900827138327379996)) (node (node (lf 119857371906203) (lf 7748326143371455447054) (lf 119857371906203) (lf 119857371906203)) (lf 7181393997) (lf 16712130793) (lf 6641539518842936737816)) (node (node (lf 128105521160359) (lf 1125981278890934292) (lf 128105521160359) (lf 128105521160359)) (lf 14832804037) (lf 3293453) (lf 9150422816960100646942)) (node (node (lf 846777897163456660) (lf 9076870032243798425638) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376087583) (lf 3457357) (lf 8855401038958056620110))) (node (node (node (lf 14026940559) (lf 141303753916486) (lf 14026940559) (lf 14026940559)) (lf 516129) (lf 139654084812974) (lf 1144021519950659638)) (node (node (lf 6936696433977169445004) (lf 747675608167006222) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 5302181903) (lf 140204713140467) (lf 7379409283991684235292)) (node (node (lf 11879686285) (lf 945840589646479386) (lf 11879686285) (lf 11879686285)) (lf 5973385241) (lf 3293467) (lf 9371846801737359360040)) (node (node (lf 8120639529) (lf 1126027458379579462) (lf 8120639529) (lf 8120639529)) (lf 761945) (lf 3162467) (lf 9372081014206750490710))))) (node (node (node (node (node (lf 1155205) (lf 9372081032898448162936) (lf 1155205) (lf 1155205)) (lf 16711622839) (lf 663585) (lf 3342691)) (node (node (lf 29139004497941) (lf 1126015366369067090) (lf 29139004497941) (lf 29139004497941)) (lf 466977) (lf 111225898279995991730552880) (lf 1135020368882270286)) (node (node (lf 1302559) (lf 882783596854001678) (lf 1302559) (lf 1302559)) (lf 131405666967695) (lf 1135045111048782010) (lf 8855148809891132719132)) (node (node (lf 1548461) (lf 1107970178647900186) (lf 1548461) (lf 1548461)) (lf 14564384969) (lf 3490079) (lf 9371873823335123632168))) (node (node (node (lf 11342651525) (lf 1157540562887917588) (lf 11342651525) (lf 11342651525)) (lf 16845889723) (lf 9445732885817342951584) (lf 3506553)) (node (node (lf 14429905049) (lf 693631313126834188) (lf 14429905049) (lf 14429905049)) (lf 2105505) (lf 16711852213) (lf 9150269686876188377104)) (node (node (lf 1319071) (lf 9076743918260092289038) (lf 1319071) (lf 1319071)) (lf 14027448465) (lf 140204578889919) (lf 8043618171436002656284)) (node (node (lf 131404458746023) (lf 945846087204782116) (lf 131404458746023) (lf 131404458746023)) (lf 138003407855771) (lf 3309875) (lf 8855401025763917086774))) (node (node (node (lf 1207006484530069517) (lf 91270270042150) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12685107357) (lf 131957033337000) (lf 878285499884830736)) (node (node (lf 1269787) (lf 1125976880844423180) (lf 1269787) (lf 1269787)) (lf 5302198343) (lf 140204310192311) (lf 6198808653873847435288)) (node (node (lf 11678318759) (lf 8781397857995132813332) (lf 11678318759) (lf 11678318759)) (lf 1089990970954113218) (lf 2105593) (lf 6862963501421172195358)) (node (node (lf 16174686377) (lf 8781532975879558823974) (lf 16174686377) (lf 16174686377)) (lf 14832853197) (lf 3342661) (lf 9150566947541339553850))) (node (node (node (lf 96217938927759) (lf 141303216980018) (lf 96217938927759) (lf 96217938927759)) (lf 12819325087) (lf 69826572574799) (lf 1135014318951071772)) (node (node (lf 15944730714125) (lf 6125057700878335901710) (lf 15944730714125) (lf 15944730714125)) (lf 5436448781) (lf 16712016057) (lf 9150296712871999160344)) (node (node (lf 8560118009301034123428) (lf 7748371185964799000602) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 65426781003847) (lf 3490065) (lf 8043708244528061857822)) (node (node (lf 16577405111) (lf 127550328717362) (lf 16577405111) (lf 16577405111)) (lf 14967070927) (lf 3342675) (lf 9150566958536455831630)))) (node (node (node (node (lf 10000375941) (lf 1157552656979132428) (lf 10000375941) (lf 10000375941)) (lf 12416524441) (lf 1827025) (lf 3285391)) (node (node (lf 1243039680132481045) (lf 1157560360137310318) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 1564857) (lf 16175194289) (lf 1080983770423492698)) (node (node (lf 10551960982613844549658) (lf 1107963581577969678) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 130855844044942) (lf 14020102025499227422780) (lf 8043537106642709839900)) (node (node (lf 1433647) (lf 9076870025646728658970) (lf 1433647) (lf 1433647)) (lf 16711885001) (lf 3309861) (lf 8043618180232095678508))) (node (node (node (lf 13490135185) (lf 747686059164614682) (lf 13490135185) (lf 13490135185)) (lf 4094124085) (lf 1908841) (lf 3244411)) (node (node (lf 14362787992) (lf 747674508655378444) (lf 14362787992) (lf 14362787992)) (lf 1613893) (lf 136355683926196) (lf 8043483056850111528976)) (node (node (lf 1351717) (lf 6125012668180596998164) (lf 1351717) (lf 1351717)) (lf 16174948553) (lf 140204310388927) (lf 9371783744745506291740)) (node (node (lf 3288719377) (lf 9076743930354720194596) (lf 3288719377) (lf 3288719377)) (lf 1126020867820241050) (lf 3473723) (lf 9372026953419035902006))) (node (node (node (lf 95118293049477) (lf 1157540564095877158) (lf 95118293049477) (lf 95118293049477)) (lf 16980091061) (lf 909419) (lf 878294296514854936)) (node (node (lf 50031738740763) (lf 8781316789903305113614) (lf 50031738740763) (lf 50031738740763)) (lf 1646665) (lf 1144050111280234678) (lf 7379400274593406222360)) (node (node (lf 57727112241189) (lf 1125981278890770452) (lf 57727112241189) (lf 57727112241189)) (lf 12544200349672429617172) (lf 3350935) (lf 8043591150937750011934)) (node (node (lf 168229171806259) (lf 1071947978161831974) (lf 168229171806259) (lf 168229171806259)) (lf 16980353237) (lf 3457353) (lf 9150512912042392404040))) (node (node (node (lf 113261375783055) (lf 115454224416801) (lf 113261375783055) (lf 113261375783055)) (lf 17114325175) (lf 13503521126143666798638) (lf 1116999921246863400)) (node (node (lf 51129237069837) (lf 7748371179367729233934) (lf 51129237069837) (lf 51129237069837)) (lf 14027432133) (lf 69827377979483) (lf 8043618169236979400728)) (node (node (lf 1523884) (lf 747682205236772890) (lf 1523884) (lf 1523884)) (lf 1108007568621101266) (lf 3326229) (lf 9150566932148176764958)) (node (node (lf 1107989974287311014) (lf 1044942872669372484) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 17114587351) (lf 3318163) (lf 9372062995410194464846)))) (node (node (node (node (lf 13221666949) (lf 88520215904270) (lf 13221666949) (lf 13221666949)) (lf 1531963) (lf 1810641) (lf 3482023)) (node (node (lf 117108525670533) (lf 6051171644292049518604) (lf 117108525670533) (lf 117108525670533)) (lf 1548473) (lf 2056435) (lf 1144046259834699888)) (node (node (lf 12819095695) (lf 8781532962685419290638) (lf 12819095695) (lf 12819095695)) (lf 5436465225) (lf 2072765) (lf 8043564128240474112028)) (node (node (lf 16040468655) (lf 7231871364596804927524) (lf 16040468655) (lf 16040468655)) (lf 8255152219) (lf 3391789) (lf 9371765743541136310324))) (node (node (node (lf 109961364504708) (lf 1071945232335880218) (lf 109961364504708) (lf 109961364504708)) (lf 4094074925) (lf 66527500509225) (lf 3416479)) (node (node (lf 1261056277933719577) (lf 9224119711366920847372) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 178126521466949) (lf 69827109511255) (lf 7822131135164449013776)) (node (node (lf 160532187676709) (lf 738671707447132180) (lf 160532187676709) (lf 160532187676709)) (lf 50033618231379) (lf 9445881518900173848766) (lf 8855419025868775440412)) (node (node (lf 7583703081) (lf 91264163135526) (lf 7583703081) (lf 7583703081)) (lf 8389369947) (lf 3473729) (lf 8043708259921224646714))) (node (node (node (lf 918828891648401540) (lf 1107976776456257574) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228341807) (lf 16174915757) (lf 1135014318682636312)) (node (node (lf 120407194837147) (lf 693632411296284686) (lf 120407194837147) (lf 120407194837147)) (lf 15638077641) (lf 13872528070710259286072) (lf 9150287705672744402968)) (node (node (lf 11879653543) (lf 1044916484390305812) (lf 11879653543) (lf 11879653543)) (lf 14295916693) (lf 3514795) (lf 7822257243650597011486)) (node (node (lf 12416622741) (lf 9076743931454231822374) (lf 12416622741) (lf 12416622741)) (lf 16980353181) (lf 3244363) (lf 8043708269816829296716))) (node (node (node (lf 10035389090458612408334) (lf 127550328717345) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 516157) (lf 132507191861423) (lf 981891933230809140)) (node (node (lf 121506572230805) (lf 9224110705267177717774) (lf 121506572230805) (lf 121506572230805)) (lf 990906280989720716) (lf 13946306041455445885018) (lf 6420178592157042720796)) (node (node (lf 1351112876781576204) (lf 9076545766473557393434) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 5973401625) (lf 3522841) (lf 9372080983420424912926)) (node (node (lf 3825639449) (lf 1071972167417741382) (lf 3825639449) (lf 3825639449)) (lf 17114587295) (lf 3490145) (lf 9371927891819419615318)))) (node (node (node (node (lf 581671) (lf 1157555955648282638) (lf 581671) (lf 581671)) (lf 11585104751533025091610) (lf 2105561) (lf 3408249)) (node (node (lf 954862087250813060) (lf 6124985642184786214924) (lf 954862087250813060) (lf 954862087250813060)) (lf 1515681) (lf 16846315731) (lf 6198790635077291409424)) (node (node (lf 270367) (lf 1107963581578133518) (lf 270367) (lf 270367)) (lf 5436416017) (lf 115457138711704186634616894) (lf 8043600157037493141532)) (node (node (lf 16040452263) (lf 8781397866791225835556) (lf 16040452263) (lf 16040452263)) (lf 8255135771) (lf 3522861) (lf 9371846809433940754486))) (node (node (node (lf 1155085) (lf 1125988427864424474) (lf 1155085) (lf 1155085)) (lf 8389107757) (lf 132506789159081) (lf 3539325)) (node (node (lf 1515673) (lf 945832893065248780) (lf 1515673) (lf 1515673)) (lf 954875284611965122) (lf 136905775538359) (lf 8043708236831480463376)) (node (node (lf 1368103) (lf 7231871355800711905300) (lf 1368103) (lf 1368103)) (lf 120410953392339) (lf 1056889) (lf 9372026939125384740892)) (node (node (lf 11879702673) (lf 1107976775717503014) (lf 11879702673) (lf 11879702673)) (lf 8389369933) (lf 3178821) (lf 8043744288718243676218))) (node (node (node (lf 2080514063) (lf 10805100594) (lf 2080514063) (lf 2080514063)) (lf 8523341879) (lf 16107798700) (lf 927848736091652124)) (node (node (lf 981886983952629915) (lf 8559982882616152113166) (lf 981886983952629915) (lf 981886983952629915)) (lf 181426532761676) (lf 16712130777) (lf 6862900447727854010392)) (node (node (lf 15637749927) (lf 9224416953340374351892) (lf 15637749927) (lf 15637749927)) (lf 14295802005) (lf 3326221) (lf 9297996769550045495326)) (node (node (lf 1499191) (lf 9224443984833743274022) (lf 1499191) (lf 1499191)) (lf 6376054863) (lf 3162451) (lf 9150548944137946316878))) (node (node (node (lf 11879456909) (lf 141304022384710) (lf 11879456909) (lf 11879456909)) (lf 499769) (lf 131957436039342) (lf 981891933633462330)) (node (node (lf 8117288054694580748428) (lf 7748380186566983991310) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 6375989263) (lf 139105067229371) (lf 7526983236581629083676)) (node (node (lf 1450157) (lf 882790194058133530) (lf 1450157) (lf 1450157)) (lf 8120901705) (lf 3391773) (lf 7896134297435675148328)) (node (node (lf 8120639513) (lf 1126030756914511942) (lf 8120639513) (lf 8120639513)) (lf 761937) (lf 3195235) (lf 9298239996915272777818))))) (node (node (node (node (node (lf 1220741) (lf 88520082333708) (lf 1220741) (lf 1220741)) (lf 12416622761) (lf 106390194915959185433296928) (lf 3178857)) (node (node (lf 46731190542357) (lf 1157562557281550418) (lf 46731190542357) (lf 46731190542357)) (lf 1056825) (lf 13577380161131920359472) (lf 1144027568137027662)) (node (node (lf 52228882915343) (lf 78070023602190) (lf 52228882915343) (lf 52228882915343)) (lf 131406606491791) (lf 2072701) (lf 9150296715071022415900)) (node (node (lf 1417357) (lf 1125984577425817626) (lf 1417357) (lf 1417357)) (lf 16711885015) (lf 3178789) (lf 9371927866530652176424))) (node (node (node (lf 13490135173) (lf 1044916484390002708) (lf 13490135173) (lf 13490135173)) (lf 16845856923) (lf 2900074) (lf 3539321)) (node (node (lf 14429905055) (lf 6125057699778824273932) (lf 14429905055) (lf 14429905055)) (lf 9445588753034933305504) (lf 16980287669) (lf 9297843639466133225488)) (node (node (lf 1319069) (lf 9224317870850037137422) (lf 1319069) (lf 1319069)) (lf 14027432137) (lf 140204578824415) (lf 8855274910680699322396)) (node (node (lf 131403384938639) (lf 1071946878650204196) (lf 131403384938639) (lf 131403384938639)) (lf 1126021967399051474) (lf 3326259) (lf 9298122883533751631926))) (node (node (node (lf 1207006484530167821) (lf 141298384650278) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 16980091067) (lf 136355079848104) (lf 878288798419763216)) (node (node (lf 32437673631771) (lf 6124985643284297842702) (lf 32437673631771) (lf 32437673631771)) (lf 5839069255) (lf 1144050661371822294) (lf 6346382606463792283672)) (node (node (lf 12215189671) (lf 9076545763175022510100) (lf 12215189671) (lf 12215189671)) (lf 1744981) (lf 2105585) (lf 8043555122140730982430)) (node (node (lf 16174686353) (lf 9076680881059448520742) (lf 16174686353) (lf 16174686353)) (lf 16980353243) (lf 3293511) (lf 9298140900131284402234))) (node (node (node (lf 113811198828687) (lf 107756837699617) (lf 113811198828687) (lf 113811198828687)) (lf 17114325179) (lf 69826572574767) (lf 878304192522305566)) (node (node (lf 33537051025429) (lf 738668407570071566) (lf 33537051025429) (lf 33537051025429)) (lf 5167947789) (lf 16711884985) (lf 9297870665461944008728)) (node (node (lf 12550791341) (lf 9224110711864247484442) (lf 12550791341) (lf 12550791341)) (lf 16577667287) (lf 3522833) (lf 8043735266125826129950)) (node (node (lf 12819292327) (lf 130849266253874) (lf 12819292327) (lf 12819292327)) (lf 17114587355) (lf 3391829) (lf 9298140911126400680014)))) (node (node (node (node (lf 11074117765) (lf 1125988426924900364) (lf 11074117765) (lf 11074117765)) (lf 16711622825) (lf 2105567) (lf 3408241)) (node (node (lf 1243039680132513813) (lf 1157562559160598638) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1564849) (lf 16175145137) (lf 1117012567442522202)) (node (node (lf 10551960982613844549646) (lf 1125977980355887118) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1071978771065200782) (lf 1711438235534327868) (lf 6862963500321660567580)) (node (node (lf 91277957943850287122137102) (lf 9224443978236673507354) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14564270233) (lf 3326245) (lf 8043708252224643252268))) (node (node (node (lf 13490266257) (lf 88521021374490) (lf 13490266257) (lf 13490266257)) (lf 4094124077) (lf 66528037642313) (lf 3277179)) (node (node (lf 14362787998) (lf 7748380185467472363532) (lf 14362787998) (lf 14362787998)) (lf 46734412161093) (lf 138554707181748) (lf 6862900443329807499280)) (node (node (lf 29140078370853) (lf 693635711173345300) (lf 29140078370853) (lf 29140078370853)) (lf 14027399313) (lf 9445881521099734106302) (lf 8043699236229295472668)) (node (node (lf 3288703017) (lf 9224317882944665042980) (lf 3288703017) (lf 3288703017)) (lf 1126021967331868826) (lf 3350935) (lf 9372062982216054931510))) (node (node (node (lf 112711552966797) (lf 1157552658723962918) (lf 112711552966797) (lf 112711552966797)) (lf 12684992669) (lf 1007723) (lf 878296495538143256)) (node (node (lf 1270064576834273307) (lf 9076464695083194810382) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 57729259987013) (lf 2039929) (lf 7600761203478323494936)) (node (node (lf 10920940896786848227366) (lf 882786895523250196) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 14564368595) (lf 3416479) (lf 6863008537417445982238)) (node (node (lf 1482805) (lf 1107976775717666854) (lf 1482805) (lf 1482805)) (lf 14832803997) (lf 3490121) (lf 9371873840927309676616))) (node (node (node (lf 113261375897743) (lf 115459526115398) (lf 113261375897743) (lf 113261375897743)) (lf 12819226783) (lf 13503584176538449985582) (lf 981891932693938220)) (node (node (lf 85837127663781805736280076) (lf 8560027918612425900046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 14027432077) (lf 69827377979451) (lf 9372026936926361485336)) (node (node (lf 1523886) (lf 7748380193164053757978) (lf 1523886) (lf 1523886)) (lf 1777753) (lf 3408153) (lf 9298140884738121613342)) (node (node (lf 3825655849) (lf 1071964470836248644) (lf 3825655849) (lf 3825655849)) (lf 14967038111) (lf 3408225) (lf 9372081013107238862932)))) (node (node (node (node (lf 13221798021) (lf 141296774037518) (lf 13221798021) (lf 13221798021)) (lf 67624059232283) (lf 2105565) (lf 3506545)) (node (node (lf 810733705035423876) (lf 6124958620587021942796) (lf 810733705035423876) (lf 810733705035423876)) (lf 1548449) (lf 1990867) (lf 1144052856904466556)) (node (node (lf 14966579343) (lf 945833992576876558) (lf 14966579343) (lf 14966579343)) (lf 5436465169) (lf 2089087) (lf 6862999529118679597084)) (node (node (lf 131403519221927) (lf 747687702794911780) (lf 131403519221927) (lf 131403519221927)) (lf 8255135827) (lf 3440941) (lf 8043618184630142189620))) (node (node (node (lf 109962438246532) (lf 1157555956453589018) (lf 109962438246532) (lf 109962438246532)) (lf 4094074909) (lf 1621361843598065704) (lf 3441021)) (node (node (lf 10330573028833030774804) (lf 76970511974412) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 117111747322053) (lf 69827109511223) (lf 7895918111459421437968)) (node (node (lf 94569275629700) (lf 8781388850795878055956) (lf 94569275629700) (lf 94569275629700)) (lf 185823237144659) (lf 2105473) (lf 9150566931048665137180)) (node (node (lf 7583703057) (lf 945847186716246054) (lf 7583703057) (lf 7583703057)) (lf 6241869853) (lf 3506497) (lf 9298086856935755857978))) (node (node (node (lf 918828892453732493) (lf 1157560355305472038) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228341791) (lf 16980222125) (lf 878288799225069596)) (node (node (lf 120409073901723) (lf 7231817309306648477710) (lf 120409073901723) (lf 120409073901723)) (lf 15638143177) (lf 113643749955258445145505848) (lf 6198817661073102192664)) (node (node (lf 128104984289447) (lf 1071938082557181972) (lf 128104984289447) (lf 128104984289447)) (lf 14564368581) (lf 3547567) (lf 8043618172535514284062)) (node (node (lf 12685058197) (lf 9224317884044176670758) (lf 12685058197) (lf 12685058197)) (lf 6376087631) (lf 3260747) (lf 9372081008709192351820))) (node (node (node (lf 10035389090458612408332) (lf 141302814277702) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 516153) (lf 140203773255855) (lf 1116999922052169780)) (node (node (lf 121506572230797) (lf 747675606824828942) (lf 121506572230797) (lf 121506572230797)) (lf 1695823) (lf 13946297033705294348346) (lf 6641539521041959993372)) (node (node (lf 11068316686594672459788) (lf 9224119719063502241818) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 5973385289) (lf 3244315) (lf 9371765736944066543656)) (node (node (lf 8120639541) (lf 1126015363751493702) (lf 8120639541) (lf 8120639541)) (lf 778333) (lf 3514795) (lf 9150666042126304673878)))) (node (node (node (node (lf 10268844165) (lf 1157560353694859278) (lf 10268844165) (lf 10268844165)) (lf 12685107355) (lf 1777825) (lf 3424633)) (node (node (lf 954862087519248516) (lf 666609715362562060) (lf 954862087519248516) (lf 954862087519248516)) (lf 2105529) (lf 16980533461) (lf 6346364587667236257808)) (node (node (lf 270365) (lf 1125977980356050958) (lf 270365) (lf 270365)) (lf 7583965201) (lf 115457138711704186097745982) (lf 9371765730346996776988)) (node (node (lf 12819226767) (lf 9224119724561060380708) (lf 12819226767) (lf 12819226767)) (lf 138003542139091) (lf 3457327) (lf 7896134305132256542774))) (node (node (node (lf 24740957921293) (lf 141298250596388) (lf 24740957921293) (lf 24740957921293)) (lf 8389107741) (lf 136904835670185) (lf 3359103)) (node (node (lf 1777817) (lf 1044912086343794700) (lf 1777817) (lf 1777817)) (lf 954873085387358340) (lf 140204444672215) (lf 9372026932528314974224)) (node (node (lf 3691323431) (lf 747678906701889556) (lf 3691323431) (lf 3691323431)) (lf 133605361377491) (lf 1056881) (lf 9372080982320913285148)) (node (node (lf 16174686383) (lf 1125991174495420454) (lf 16174686383) (lf 16174686383)) (lf 6241755165) (lf 3227973) (lf 9298122885732774887482))) (node (node (node (lf 25840603766799) (lf 17247551538) (lf 25840603766799) (lf 25840603766799)) (lf 8523341855) (lf 16913105068) (lf 954870333855924252)) (node (node (lf 119859250954395) (lf 8781343811501069385742) (lf 119859250954395) (lf 119859250954395)) (lf 181426532859980) (lf 16712130745) (lf 7379409281792660979736)) (node (node (lf 11879653541) (lf 6125057707475405668378) (lf 11879653541) (lf 11879653541)) (lf 8117540287063797563540) (lf 3408145) (lf 9371783745845017919518)) (node (node (lf 65424633258023) (lf 9224480013630762303526) (lf 65424633258023) (lf 65424633258023)) (lf 8523604055) (lf 3227987) (lf 9298122896727891165262))) (node (node (node (lf 14026940557) (lf 1157552661676752978) (lf 14026940557) (lf 14026940557)) (lf 499761) (lf 139654017433774) (lf 981894683016511560)) (node (node (lf 8117414157133615939732) (lf 8781397854696597929998) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7449731087) (lf 1144052860663513306) (lf 7600770212876601507868)) (node (node (lf 11611185293) (lf 945840589646643226) (lf 11611185293) (lf 11611185293)) (lf 5973286937) (lf 3490077) (lf 8043708250025619996712)) (node (node (lf 12416639157) (lf 1126035154961088582) (lf 12416639157) (lf 12416639157)) (lf 761889) (lf 3228003) (lf 9372063002007264231514))))))
set_option maxRecDepth 524288 in
private def p16836 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15042a1873f023e1a542a28805014614dc1568a91005a1f4c18d842f06fa20a443f855105a209dc14181f303f607f42e485cf0b961ec43c586f10c8217dc310802b0b0218942b086c1014a028426880770ff61dd40728363021900b62a085430e7e150c2a08545100a00b40fd81fd0f1600c4378402d95221a542a185410a8a20140518537005a1bc41c086ef08621e2c01786c1036e0c7c2b984d501221f5c15b87ef010e209435f88228123047c02080908ae7028c18f81b70a8615042a288050702047c30f86250c4217dc2b0857300ee02dc02080870fae0adc3f746ef8a8615042a28805005a1bc41c084d3823e14dc26c86250bee15cc05a402d9522047c2a185410a8a20140518537005a00c4360878b036e0c7c218887f10ee1afc44484d30926187c2548621056e15843eb804100ed1afe2a18541083a103c259836506da1fea2a8c31b085e0df42a846958a86150434b8a728c670f04537877a816704840fe838101661ebc26c457f8c7617dc2bf45b1892610aa085c10b0e761cb4066870a85730ae4001410b82161d7c06487c88b07150c2a084950a01153e011800286e7295c243410b8196031c3b840a3853229ec20b82a50a82151c051873d0206001c3e840a38a8615042a388030782028c2a785370c6608fc28740a38a82151c08f8545100215bc05186ef070207f405a40a38a8215142a38801014607ec0858788814715042a380a30ff215042a385370c3a15144008373144a2a4c26c410b8a82151c34a8a96814715042a385b10a86200c11f811f0a8a200429b80a3014a1dcc02781f304b60a2c05c85410a8e160c08f8a7b0a8a200421082a505462a5454c86bf005602043bb844900b620a440680e502152a662a385410d2a06cc3c48a97804a000a54ac5470a8200b401886bf03661e223bbc02b005a1dda549c027004a1dda2bec1210af92a462a2854306a6125c2544a8f851602d42d985718c4215c2546c5b305152a2e09080b700ee29fe2b886210ac129ee0028a258a8e15043e8c69500051ebe31287ad8bee15ca3d1c1eb09911dee11f80f08eef151c2a08777085e1dea3bbc5470a821ddc3e84563880e15c431085f08aa7154c2b1457d816e15f4078479d817202b2163c2c705651dee21a87888eef10c43bd471f94fe04ca2b3c5470a8a057422145578aae159a375c1df009d19ee2de82b48bf717ec2134635884e289416e46138562183e53f81308afb15f431a856e8b9b154c30945558a8e151422180310881154626c82d10c4618542e6437985460a7c0b280090005024603b85610aa215c405a404f8a8215143d785470a86107420b84590cf6013c1bc837d07021e8c3ce86eb056e02e41af404f94f615042a287af0a8e1eb42a187b10a6e013c307871e809f013c0418a7b0a8215143d785370eee136430e86250a9e1554319857301221bac3cac121016d024e0db831f090d02462a185410f6214dc04980910f461e541dc82398472143a3bbc1fd03ee1bac0488794809f151c2a1845908b6150420b82a505321ddc38f804f02051dde53d85410a8a1ebc2a387ad0a861ec429b860f878208fc2878a890c660a0c0fd81fd0a9e1ddc375860f090e00c418d879c951308fc1e084d90a1e2a1e30e8a858c6a18ca540ca8105692a0e2a285470885152621385490bf52a062e2854d026929fe2c685c38bda170a33dc5410cf629f624b842a94f715042a387ad0a8a1ebc217879d086229ec3bb45758aae15d253dc67b005300a40014a79801a000a53bc2b10b7b109c2de8a758c5217ea539c007000529c605c80a894df15fc2aa863b0a1d297e14c8293147608a2389c49d0a86150427f83a5147508f611e8233045e1c4a11ec70f047a1caa2f3ca5f01e10d3620385e7069929b6093824504c20a9a535c2b707960bd2534c5b10515299e190830a857f0aa415f4a658852000a531c5570bf129862a8861e94bf101c2be86350bdd165631a85948bcf17bc31a85e68beb15542fa84068c7f190431f49af873226ba2d4c6350b51186e1c684e88aef186c2bb4a5d893210aa52dc3e90751177e2ea85de8b5719042d54a598c6a15f252bc28b0c2618542da4a558c3618b20ecc1d9027517f62fe8426941f126c50745c78bda171a529c00b0005175630d85d49477150c2a08a3b092a13fa2c7c16708b515362a6858e94a312542154a4f85c60ad22a4c5490b0e04d2526c33914970ad4524ca130bb928fe2a38543147d291e07280ce948b073c51b4a4386ca28e251bc1cb146e0ce22f1c5ed0bc5180630084269483109c19c86018c02178630685e0947f060422d47ab8a8e15142a087af0f5611943d045918282109c2c8862b0bf928f600a8002802f005c0014a3b946a105c20783a894730cec0e68a378bc617b42d24a35855628ce24e842a9463077c511c42714460732047c0e5011d28be00c801d103128b60ef81cc9457180421345a1826a1684514c6290b0d289e5118426944b28142ea4a238c02288630685a2943f12e43f64a1d942a0b8250dc42705f2180c1708a198bda176250bca1505bd00460088002942b152c2ea45d185be0ad42e88a138c5216f2508c07900d9283e2a28541141b0dac2634a0b81ca011a504c0050005281e41b83991101152e2a585ff8bfe109a502c61b0bfd280e31585909403151c2a0819d08f5) (ReplayFast.packedGroup 6 0xb63ba8a23142a00b4170414380da0a8c2a285430a82050c24c81fb09fe13242638215072607741b081eb108e28e4426414380da160c0a1860f03d6052423385470a86163c343460f8b961a542c1c06d02860de60f582b88287105c20783a70842172c18482a30a8e1514428884f10b621341cb82f90d061f8c3f2843106f21dfa036c06d0546172c210840f061215cc0a182ab004228cc233c01b1041008615580208287183c151806d0ae610842e5840f06120be40a18467044e160a233c60f05f2119c441883b089a0e6450e446780da10842e5840f06120a8c2b9860f05f2050c2a08543082e0ea42818215083a0db425b81dd08ce0d94430844d1445119e2a385430b1e119a0a1c41d081e0db42a385451126222c39e84b70fba119c3ed843102861df2307c2a300da15cc2e5888f146a172c34a84210b96103c184819b05721bbc0b781dd140e085438545738842172c20783090a86150420e829f0526214442b885b089a0be40f684b706da127427f84bb8726287225bc4bb0a8a150425b4025800600940a340a38a8a150405187ed085e1f3a036c06d0ae60aac15185cb0842103c184860f00420be4360801b10351b0636085450a821cec05146eb830e05b2307c5450a82108420e884f10ae146417c80a30fda10bc3e784d395220b62036c2a30b9601b4428433f867e10aa036c5cb10ca223427585450a82105c20782990526113c03683ab045220dc269821b0f92183c3e2406d8b96108420783090dde1a52010c19b00da051401080028d83146438945738ae61074207836d09d60a8c2e585450a82108420b829905260c241d386eb0d821ddc34382290dde1c4c28c80a305f210cc39dc7ed086210bc3c280290f9d1c4e00d881e8d8310842e5840f06121b02377c19b00dd1bae20b840f09d60e9c20e836d0ee61b0617c86c08ae71074207836d0b962194446873b0ae51a5600d881c8ae7220427585450a82105c20783a70ae60e5c10a87f10d2a1fd215cc19b02910a8e1518713003a21f451d822703f7150c2a081fa85470074389813d141e21cc1cb88770b9621e420b840f09d60e9c210830905460a7c15c85510dd6119451f81650ddd0ae600e813d0b96103c27584210612151c2a18299052608a415c87751032163c03742b9857221da343c417081e13ac1d384210b960c242aac2f90aa3154401685548867150c2a086830d0a13b434342b98842172c20783090a8e150c20b82a3053e116451f845b030e059417a843305520ae22aac5430a821552389c5cb027a1dec38987788f0321940ef888c8ef71074207836d0b9604f4151829f05261dec0f6878102de187c0d54781827a172c51d87788ef704f42e58a5f044e1de600e86248e7f0e4c302c2151471172e50085410a8e11ec0d1860500321cfa012c025015112ee2a285410976287c02744bb896a12ec3d044338a8e172c219843508621f2a219c5470a8a1fac21987cc8c5f183431744b7896e1f8239dc73b1119172e2a385450b950c0602d8293054606ac2078421062210741b686250d7e0c04233473d90fa1cf444947738ee6215a3bbc87711120d9443f477585fe0bec43c477390920d94426473f8036212239ec365110d1cee43c836511011cb62268a1a8e17223443c8865148622022c3c42714ea161a378c11100d6007c05446ef8a8a150405187ff08621e1a315c62b104115862b0802d0ddd12e62a285410a3212e43ff46ef8a86013c2b084ef0f511bae2a3854301461ff427787c28d83150c2a087df0fc213b43ec45738a8615042b9802d0f8213b43df454b889614642a5462d889e0e7417045738a8615042b987bc8a9713e42a5862c8d7f0a4c14f81ed0a86223c428888d10ca22040ef8365009e1e9c27784ed14711896149829f03da21e443e887b1092189442f464185260a7c0f6804f0c82146429b44678a8e15042338792896f1e7c25b87dc8d2f151c2a287f7096e1e9234ac4b71471190600e88568c570a4c14f81ed103a204c40f88170c4b1464375461f822202ba308c11101c1183e25b8a228c130d94300c6010675181651788128b9f007442845cb8f021e0c21787788b93146423744678fc2119c3ed406f822201ba2c0c62b0c1115ce3f984ef0fe9159630284268ac3150c027879909da1e6a016c4f309e200b22aac5510fd213bc3f345518a8615043da87b909da1eda29bc01d10b511ae16782b088d311ac23480a289a720dc1ce888e80c701840318748816f047c04381f9016d127e24f842a812b0254127810289a3070c040448587ce14d21bec0c101390d8e29f848486370cbc0404103824e040a168c23f0a1903c608f823b007e03c2156c49705560d541a141fb893214020f9c19b02dd06d630782b2821b021c1dd857c812317dc2b24031836e0c7c039402d805a10b42a185410a8a20142a385370062043437881fd0702136430f86210c22024421680a30a86150429b80930d8104362aa802c812300bc22140318a8a00b42a38440805b0a6434a8417054a00b408185430a821a5c504402d805a15042a18545100a028c210841d006210bc16c87d28063150c2a08545100a00c41c081fd09a61cfa018c02d0842107416c85410a86151440280a30a6e1f4c18d842f06fa00c43c581b503f6136430f86210c22121a018c5410a861bc434b8a96805b)) (q (ReplayFast.packedGroup 6 0x147a3a2c72f0ec6031c3d946f38de61d1c06587448f030cf41d4477f80f200d23bec22702d9188e2e686228e731f1c06387388533001414c477b944207223bcc0f300b11dde0e7809f801a03cc04f475f89da1d7a3bac3650ad11dce0bf800f026d163e004858e8c0f0014303473d855629ca39dc2270dd515f6042857c809f00a402746438c86120a389c44b084d1c2e0a5817102611bc60c3816a8ddf0b9c31a4469950a11a22dec5bd05651b061cb833a8c030e5c30046bf944e072234bc22702dd1a56226863488c7118c21346438b9a190a309c2cf0c251a4e1678a768d1b01e400280368d0f11dc20e4641840a105a319ca090101092e07e810104960272315c3cf048a0402314c26f0231189624e83a506851886004813a8c3b0be416e461b868e0e4c1a1461583ba051a307c01d13c1183600e89108c17006c4e046078556000a301c24903720a9a2fcc83310620a9a2fbc1df028117ce0ef81c88be30db405545ef817202722f6c01d1305005e15480168bd30d1c1c983388b670b4c2d945e7803623a22edc0050071176610a8a308b9f0d1c15a45cb803623921d0c39f074210922e4c353068116ee24e83448b73177c19c45b782ba05122dac0db024e03dc212457b873215ea022c2b1008a14d629a85c48b67002c15f42cb85f20b2a2a1c543051516be00c88ea8b4f0aa421545a38172167e00380388b3b00744c042c185c60d1c160459983ba052c0a345938252049405545698ad2109a2c8c11100d1163e0a981368b0f0e6450b44fb89f610aa2c2c61d150a14322c1c153028915ee17085df0ab515e60d381448adb07442b64573892a144c282456d8b4207222b5c2a9000515a62f183368acf292c19b456181e6037a2aec39905c1156e1cc833a8923120c2e684908aab047c2f34551823e18ca2a3c53b151104361bd810c816f0dec05b437d800e0df2059c53d01650b4629d82d0847314f411c44d98a7a136226bc53d09ad03be08f80ee8a3b14e428e451f8a72147a26ac53d09a9142e29d850a80ef048c03b4073824601ca243c53f090d02d609080b48a1f14ec28745098a761422286c53b0a19120e29f84828a8b16ec2ce45438bee16122a0c5af0b4d14de2d7856c8a6b16bc2ae45338bda15ea298c5ed0ad514be2f6855a8a3318542ed44e98c2a167a269c6150b31134631085e8897318342bc44b78c1a15a225ac6290c0d109e3018426880f17e420344918be6101a242c5f1080d11a62f78406851716dc145410f8b6a0a2a008c2a9002101d60918074812b0474087404d809a0252233c541090911962a2861a863704ac26841d982560c6a009c01303b100c60918030812714fc0494433864e29aa07fc12701fd0206095808081fb049c07e40fb824e03ea080c127020110862a3849085830aa4160434185560d0215ec2a905790d0e1558342868b0aac1a2441d8a8214d220bc54509d104660928118881f150429943138a8214c2186c5410a5d053e0a7828b0b660c063108592854b0a2c2038a630b710a8e14585bb0b710a7e088806a853301e402a429380f201a20fdc36502870e5c17080a38bbe0cea014c427140a182a012c313081a0c32010c025141e00941558a330052159c010404f88961722014c5cb0c4a172c014801b0c5500a621085cb081e0c2401282ab082e0a7c14981ed0052013c1d5402985260a7c0f684210b96103c18480250556013c21085cb081e0c2401480a305260a6411481430c82077c2aa885a8287155444940a3803a211a014c293053e07b42e58851111e1e04432844f0ac20854014404f8de2000a014ca31111900962a18541082e103c0128029093207ec27f8227075100a60108567083a103c1b685cb08420a7c14981ed005221e442f887b1092077c0278309096e1eac23284b50d2d00a601284eb003a15ca012c029004a21f443985cb0842105c2078309074e0e5c2e5887910fa16c42a3854108661a4c232868c805300842b380251092172c43e887910f6146420e840f06da21cc22585410842105c18483a7072e1fd43f484b908d200a40a5859080532a0c0104025804a00a4010806d83d600b2014c5370b96105c20783a708420c2401085470a8a173c17c8433088200a4221402d82ba051a012c0210ace172c012862b060200743b940258b961084207829905260c2401281f30dde08a2012c417081e0e9c21085cb061210741b686bf0a6e0a4c14f81ed05f21074207836d0aa2187c52f40218b9601b443c8143005a15042a1849d09fe113442f83a50842103c1848501042a0aac1518849054a0a4c010811914460774012402d8b9601b443e81430a8a150423388190146126c42f84c903ba21e4225802c814701b42338819081e10842e5831110f221f40a1887b0a321dd443b8421083a134c0514467854601b4424819b028a052c0b581710b9621e443e844b147e20fc2c3813082870a8c03688490a8a1504233814309321e8a0a1c46700da050c40c840f0842172c188885f083a21ec1b688790a8615043ba844d096e109c0ee8603144617b410a85d90a060e4c170446780da050c40c85cb10e621e443e844b084e180c2f685d910f2112c3ba839705c1050e151806d1092066c0a2814b0572077442f81f302d608540b881cd0b4618342c58a3f026220fa036c5450a8201b40a1849b1419) (ReplayFast.packedGroup 6 0x1bb4545837b07021eec25285f08bd7143c18c846886e706dc18f83728b53049c09586ad0e4a03740d881b70e22114c39a409b88a213b2049c125024e037442b85a9011203241db86cb02521284251809b0eaa1d2c1bd808703ea17aa044c0dd0b521b2c42b8125024e04a432c86870216024c25084a301361c8c38b83b106f607d404485eb90560e6c1a585eb0aea1e52049c125024e1be412f83db02561aac20f829d02521cac27683b50a1218c431c863f0b9a14742598417085a024c35e87268b53215c06e841f053a04ac09281270252032c06686a90cae1a1c08584f307b209642d487090466142c31886390c7e173428e84b3082e10b404986bd0e0916a60928129024e1b0c25084a301361c0437b80891055074e092812701ba215c331868702161c0c12b86e10236085c3ae821b0942128c399871903ea022453485a903a51cd609281270e6a031c3b547378b621c6e20f829d082e04ac09486bd887621e2343c4110522224a2f8c0dd0be21f122fcc0dd024a049c39c45f1824a049c39b45d381ba049409387990e9e032438d456785c6159a06ec85701b911be20f8411024a04a42f844638a0a140c24c868681bb049409380dd08c611bc416446388c606340b7446383e61ef4092812701ba204441a82ff024a049c06e84631072013c41e446f824a049c06e812b003220444098125024e037441e84631072216c41a816f031a013e225804e88c7049409380dd02de118c0d1819d102200644164463824a049c06e883508220a4420785f90d7a0bdc41e844b02de063417085d314321604237846308d91af6092812701ba1bac405883d02561af417f888c8d7b04ac09386bd0fd21ed439884ef007e01043f3878f08ae1f522fcc125024e037441e85f90b6123a624d836b0689224e2d883129123122423d488f836e120a2fcc29d052e0a8414882ab0bf112460db831f0921223603588109117136c2204771833a05123afc4db0885028e05182de8e8f0e5c50b4613829a184a278c74709e213bc3b847478ebe1d5a2fcc3970bf1155e203855700e916161f087468213161426c403180620c7c0db82a5051603a43d68794806306dc0848107051602443d6803084b719f40928757024e097c12d810b11121e6243fc7ad01220dfc43f4881824a07d4252874c90fb049431e84a11101217e2088291097e217a40dc1250cd2049c12982590ea22224085451b83f206cc145881b012221f21b1c125024e031c3348889021604ac35c831f0462107c14e811b0946105c43b876f0a0610b4448850d0c7218ec2e685f50a360d8a444c4110522130442f488788220a44441c41d081e126428248818a1a1dba43fc31d0f2a21f60728076903706cc40d487b894a1cca43cc43900751db609581250d5e06dc3ac4729824a049c3ad80c90e511cae09281270e551b2e092812702521b2c06486dc806300c407287948e6f1cdc063876c90ef031c1e0876e8dc3049409381290dc2031c369487380ea154c087454383e202562a180948ebb049409384f309de1ce2276c125024e13b4395c72b0eb915ce1e2857290cb066c0a248618792040242fca510625176e2ed808090b7068c0b74857892a1444282485186920acc2e085e11075213e0cf8193054d2136254820b095d21260e88847826a072c41fc171042a05b241dc349067112de25b858a906f067c03c82a7018200ca419c215146d20c621f82d89053074451b48258a4211e2411c215039520861b080aa903f049409481eb015116862d081ca903b136c255481b8f2a15c4546481989b6111a40bc125025202a2409c2f700d51c7e04380850e3d203610381ff028d1e061e183e30f0120161cd833a90070444308880181b21ffe1e481028ffb00cc01c832f0635011617380448ff700e40198385065e109230ec44d0c391fe60dd81bf08850d8e0db831f06c50c2623883230611093621484a9095a093410382a68fef09bc1fa847308391fd60fe8381016a29fc03a47f38552104c20a82d88fe30aac1c2836c8fdf0aa4206840b05b11fb619b8a4905651f6e3ed8421066200da3f5c1e7029114de29b85c48fc71f8c17f82fb13cd1f9610181468fc7242c17c8906801f05fc0b5816d0c06003a3efc26904c205ba3eec3f104da0c4a3b9c2e7056118a61f78628801f003c0bf87730fba1f7c09d47e1872e0ce23efc24103760a9a0b0c161026d1f760bf800f0ee6081c09d47db865a10823ecc00902a61f620d3c1a702911f6609b824902711a1e1f886868faf066c3e0c7c103e51f4e1b2857a8fa305bc121816a8f9f0bfc17044bd8c8212f421547cd830a1f2e110816c8f9305bc3e0c14502d6098410087b88f7f05bc3dc816a8f7b06740b747b98382090c15347b7825604a4004815300651ece09581250f63066c03447ab94920ce23d4c41f0256106409480330016001c1af47a7864611d40df84208f4b06740a447a38a42131a3d0c387082d16561b5849b068113562ca817483ef07dc26a44c587da09b42628312871f0e141c780ac8f3f001c00281028f3703e43c9c00d012d1e2e0ce86f08c0705ac131816c88fb122423e40218042180a2dac0210b690e8601083a08f130084536442580421092153c021054d1e1e21081bf0f0b05f40b547398e721dba395c0c90e551c7e38f82b28f0701e4028474784be))) (q (q (ReplayFast.packedGroup 6 0x15c13c876d0a3e10ec230842080af00fc06e803101960324092875b01261cac11f83b70a1e18e42e686310c7e049c42b86670d0e042c27683d900ba04ac357841f053a017c13b851d0966105c216843b00ae121c3ac405f807e037401880cb019204943ad80930e5608fc1db850f0c7a18ec09388570cce1a1c085853900ba046c151805f04ba174a02fc1250cce04a436e812b0d5e107c43f8753087e12f202ec03101ba00fc064812501961d6c33381290dba0edc093874110ae1a1c049810b0e5613b411f850f0c6e15c405b8755094a1d2c042882b055a1ea202bc31f063a1d6421c8752807f00c406e8089024a049c39480cd0e0d00c606e841f053a04ac09380310cc61c94356803f036606dc386873500ae17c421d85b1082d015e018803f024e0a0c09486d3070202d4018803f0b5217e4093812b0d5a06c438880dd0e4a06dc39a84550e5e0ef413f856f150a015c286405b820e158c05a4041870207f4547403f824e04ac01886ad024a1c0c02e812700621c9406e81250e06095c09486d30cc6046c01f84eb042e1a1c085853907c2074c039403f824e04ac01886ad007e01d404881290da601043fa85f08083010409380310e4a049438182570236017c030828b045a016a030c1270062198c06e81250a72202427d810a80bf04a409380310da607d402dc4a30e31010601f8127006204ac356804100ea015c09380310e4a17e4119855f150a142a020c125024e00c4381812b0d5a1044211805b00c21cc41888031024e0494381812b0d5a0184398805f0e2a0374020810b00ae00fc392846108ea161432187348083049c09280310e0604ac35680630e62010402f871508ee221a020c031024e17e4020812507ee1c94119853b0e06095c09486d30cc6046c2a1871d111201ce2f881fd0129018e09380310bf2010409283f70e4a08cc29d803f0e06095c09486d302561ab4331811b00c2150c38e88890be207f443940418bf2010402bc4eb08220a44092812701ba17e4018872509de042c18986630b61010609380310e4a08cc29d803f024a1c0c12b81290da6198c06e811b0a1a18ec31e82a303e207f40fa871d0be21c64444810b07c217d41bd887a807f049c0188725024a1c0c12b81290da604ac356866301ba107c08d840307fa0c6418f83170e8a1cd4398845508a217e411e803f0a1a18f415181f903e207f4386871d0be210ec25e403f81ba10440928127052213ac277810b08e2103a018c0dd024a00c437080c701ce015c03182770432206c2f88381007e17e443b82d10c6e15c405a403f81ba00c437080c701ce015c031881b0be20e04092812704b2042c12a874902561ae411884110236108c0758735063e00fc37984570ec601041df80770c2e02442fa807305fa016c3b28477061d01de09581250d720c7c33484110522223c23080e8807f0c7c01f81750b36024403b40eb824a19a4208829108e603a62078a5d0839015e095812501ba00c406386b9024e14fc29d87350ede1144229876300ae010440340e78256049406e8031018e1ae42088127052206c40d681b70de61d2439a845301ce11cc44140e78256049406e8031018e1ae40db8735024e06c437984550ec6010422985f90a0613c4375880e80c7049406e8031018e19a411886e10236049c03183fb06ea0dec1c087690ece17c442f888102160a8c43e84a10eb9018e09280dd0062031c33486e1024e018c0f881fd03ea1d442f8874d1112042c25185f910ee1d74168863b0c6218fc07383df0ed2130c38d83630e69039e095812501ba00c406386b9023617d418f851d0e6a12cc38d40638256049406e8031018e1ae411886e10236043c1518a690516134c28c85cd0c7a29643d6887f01ce146c0758063054a03a43ca406381ba00c406381250e861d8409586b90462108c15083f701da120c39a843d084203c42fc850d09e211c423980630ec903c6095812501ba00c406386b904621b84093845308a21bcc3b1803f02ee03c438f82ea81db016c09280dd0062031c208842308c20c0c188876481d7046c018823114d2039c151863d021e17342a9812b024a037406386b90822049c14880ed00e60fdc01f80410de61d1422b84550bf21cd4286888f09d613c4230840e81cf04ac09280dd0062031c35c8231024e0c6418f87450e6a1154379803f09a900c606e829d0256049408d812708460a8414881290cfa1d5c37686bb01ce03ac11d85f10a7a0e0442b86870216097c1f080310f86096c216842108c209f43da87a70f2216c40d6805f021e150c27485d3031e04f40f6427d82360374092875702561aec09486ed047617c429e838101d6039c093867d10ae1a1c085825f00621f0c1f0831700c203b40d8878d08a617e41e085f50c76143a076c10f054a154c076807284b714f42a384d90f8e189c22982a303621e3211dc0dd04b603ac073812b0d7604a437681250eae19f408d812710ae1a1c085853904761f0c0db803105460fec1bd863d0f76143c25087c6847719f439b40eb81ce04ac35d81290dda04943ab867d01ba046c093828703e207f40fa85d30be21e5c444810b07c2128c25285f90f760f041bd80870a1e154431d803f008217d43c68745063e11543e140e781ba09f413f823b01d608dc073823f0f1a1e5c3e384530f8604ac35d831f0252) (ReplayFast.packedGroup 6 0x247a1edc44d12550f6624984db09510c3e510862f03960c3c27b43bf85ce285a163c5fb0ad2284c16343bd8a2211621dbc83b076b0b6c15a43b3830a087c0b643b1891211121d7c44f0ac90eb610081ec86f71444257437589fa117a1b9c1d1063f0c7c2b241b1892606c211dc1cf047612b21b1c2e308b90d2e2278948811b0234099432587da103a18fc54d0a82211a0d8c4db036212ac1e6835e821f043c11e40e981d2159209cc7b702710c760ce80768633286415b41b189b612b20a9c4db098d051e25684ab0a260d7a09cc7d90b06054c2c78147027206e413481b0862f2034010431384ce1072188c4af0952082c3d0430f8a0e073c25743098032232a0dac29902e206d20bac1e102e90c0e30a81cc83e30b9c0f842fd889a1592177c80d03b50bae17f89f48517074414542d1889a0bfc50e42b987320b842ef883a856f11342134177832206640bb405380f2014a156c22502dd0a2e2b286bf0a9a0a2a12bc2570ac90a0e5108282854b0b1415842a38732109c50e85e30592156a150c1a30de103ae2f180ea853b13441a541f183e2023a145c59904790a0e411885a84ff006c476427d803a2662023c535008d09e61c2803884ef03ec13ac24504bf093c0b6425d8066076401c425b8036235a12cc19d0081095e2a6823c84ab0b8c349423d83a204ca11dc4cf086d08d600d801d11f103762a680dc846700744ca423183a203aa116c079006501861b380608433066c3e082b8842f081c0b241f983a21afa046c4b7011903c61cc80f083e314dc15a41e3830e0a620e9c38306bd03fe028805507a603fa0dbc0b90f3a18a405441b381e602620d8c80d054d031e1cc80c6835b0bbc03f805481f3003407c818300a1069e13082a6831f091407f417782ee0a9a0c4c52109fd05de0f1817582b2051a0a4c133021f1dec2c5410b84e2103a083c18b03120a9a074c54d0a8203a2078c7ab056503b629084c881d716342d280e98266052c30a81c881cf17742f28a2901bb150442440cd818200e2065c00d013902d605a88ea81930b342de40c78b720b7a05bc3470b2902d600e88e481370b3c2de4095872e113c5204093839a13e40ee8517099902460c187ca811305ec0ca816a810b125c2e440778f92052203ac0050efd00fe1c0803e802b00541ae82be80e700343bc40638fae069a030c4990f45017e1e082d080bb0fc4184404d879e013202dc3250101015e244844280870ebc20483ac808307ac0a4403f83fa135a018c411024a049c14880dd0062010406580cd00b6042c021803f07ee0fe41eb86ff00ae1c24119850d0c721734441812702560494354846108e2223c3824057824a049c06e805b021600c402080cd0196195c27d86868087049409380cb019a195c2758686807f049409380dd00b6042c01f80310082032c09480cd0d860e0409586a90a7a104408d829100ba09d412a86f500be010c384850d0c7617d418f83170e0a1bfc2398463081d010e01f853d01ba00c402080cb019a049409481270d860e0402e827500b6042c02f80570a8a09e409586a90cae104408d829100c21bf402180630de5010e021817480c3115c0b6405f824a049c32b83b507621c2424f870080bb049409380dd00b6042c01f80310082032c09480cd0d860e0409586a90cae14f4208829100ba186402f86f3045e06c402b83fd076a0ecc38486fd08a21c14030848280af18f4092811b024e101c28680570e11017e093812b024a1aa408d805f080e0c6418f86fd08aa1c1202fc125024e01ca02ec03f01ba00c402080cb024a04a409380cd0d8607f409586a90a7a046c02f86f300ba01ce1da83b30e12115c37e405d81ba049c09280310082033408d803f0a7a032c09586a902521b0c0fe805f0de6016c08583810cae1044148805d0e12018e22987050922018623084fb081d017e11781b10545017601f80dd0062010406581250252049c06686c303fa0e0409586a90a7a046c119850d054618ec0db81b10bea1c14379831908aa1bf202dc03f01ba00c402080cb024a04a409380cd0d8607f41c0812b0d5214f408d84f307b2096402d8709076a08cc286863b0c7a17d41518319063e06c437e870508aa1bca02dc04104b200c401f80dd019604940948127019a1b0c0fe812b0d5214f420f811b0846016c1d983b10dfa1c0422884570e0a1bcc1178373085a10bc37d82b705b1016e06e80310082032c066805707b200fc0928129024e1b0c0fe83810a7a046c2038575024a04a409380b50d85015e093812b024a1aa418c831f0dfa114438240418062049406e885700820324333839d073229f44424041824a049c06e88570cb21a1c08580310df20f6c09586ab007e1b2c0fe83810a7a046c020805d0e4e015c13f81b10e1e115422987210bd61caa02bc12702361b2c09586ab024a1be41ed805d0e4e097c02d831900ae026c390405d836e0c7c02d4041824a049c37c80dd10ae1964343810b04be00c409586ab0d9600fc29e811b076a0ecc1d8805d0e561c84391872708ae129c0db870f0e2e08d4020405d824e0ed41d9872b08a21c8202dc05b0aad015e09581270d56046c1fe83190e421154228823d0e560a8c31e850c807f017401880dd007e032409280cb0eb6199c1db812708460a8442b86870126042c39583d909da08fc28786310c7e)) (q (ReplayFast.packedGroup 6 0x113c0a140fb830204da06dc2ff014f11342ae4031824a00c406d884502561ec405340db80620402053c815014e00c601880fb05560cfc2c9403181f60a4414b803101b628d4114411b855610aa087c1d1021d036e092812701b5040e1558a5281fb0aec1a140fb88de03ec40f811d01fa049409480a901560d840ee811a81f711bc0928129015207ac2088419075200c410a8129024a02ac1b080a903ba0474081801d01f628e208ec81703ba21bc09281291042104420c811b105e0ea41cc86050061046e092812701b21cfc06d4109800e0262081c125025202a40f5884b003a21ba080c01d10b903f600e884a81f7212c1cc882c81a7000421540a780362172052c4990311028617385d08103105c3d0838b068101961c282d880b709ac056404b809227dc1ce897e80930e641cb8986804f0ca417a4023849e012401184150201008e024831a803f007c0908123004e09ac01186eb02de05b40c281b902360a9c10082050096016c32281ff14e600cc081804d07aa12c202dc065063610542688102809706e4090811f02461a6403281d900b5008e013801f0242047c08d8123009606140c3817d034e020401186988103034c13b862b000e0272011c11f0242009c135804b02fa046c0c282a70402007c36282050daa069c36486490302000c00380230d9a10d42238841104e0744431405b823e048436a86c50d9a10d4053808100b61b4422480a50d9d012e013826b003e0a2414282810242047c08d816b0096028403280fb0c921b1c07e83b3034e0a9c364820504021b54362812f02e6165c1808151086a153c36640fd84d60464206863281f7019413580d3048a1e2408c820504020784204840d0bb606ac3cf80570fde000a050c01f07fe0a2414282810242047c08d81230d321a7c06982450f12069c10282010d421a9434e812f02e6165c26983010c72054411c84310d4e1a8c1ea84510f3e0154080404b8242047c09181bd0326191434c80d3023229cc204818e804f007c0908123023a1a6c013804b0242007c08f811d0d860914091869b0c96046c3c481a7040a080436d86e50dae03ec36c80a10242047437286db08020ffc14280fd0dce08e454384d881fb048408e840508020a24142845302be1b8a07dc121023a048c34d864b05120a14140812f02e6165c1808151014310d42a786de804f03ec091801f023a048434d811b023e1b0c3ef816f037a1b7420083ff050a0a04375816d004e08140ff82010dca1b5c07e84eb01421b9c084842d086a10c436f86e3004611cc3ed40fd823a048436d86e5023e1b0c20083ff050a03f437382390c6e298426c81f7086212cc3718473061903f612783d509461e7c08180e1013a0f9c1aa40fb8246007c08e81210d36046c08f86c30fbe1b74202840105120a1437486eb02da009c0c0820503fe080437286db0dae03ec07e84530dc610c40afc4870c46136207ec11d0242080436b82050dca10041ff828505021b9c2778109108605340f0885881f7048408f811d0d86093c36e83ff050209ec27580a10dce140c11c88610c6203141fb40a18242047c08e86c3049e1014144828104f60f5422981010dc603142188487094a087200fc0b9003d012e0e181bd02d5009e0b7816d037a093c153401f8142080c08f811d003e009c278804b09e502061988080814b0b0c43a404b879e012c03e80490f1205b2025c0fd0206091412f402789d20f3c0af401f814a048c08e804b004e007c35b86b10246047435a84e90016057c1e484a101f5057e13a879e81f7048c08e83d307921acc35c82af066a21aa025c11f023a13cc13a80fb0096057c08183d514ca12ba025c11f023a13cc101804b02f21e24375417982f601f402a415f823e047427940fb8236080c08f811d03b6057c15381a704d205e407d84f282f305fc0b440fb81f61ffc070415f82f2057c09b432b844605ba025c56b023e048c08e832b0006195c02586468657047c08e84f106560bd41e984f38cae000a278c123023a191c00143ad84d60eb2276c24f054e07040e1803286a30d4425044e98242047c091811d0d86007c35441a783fe069a273c51110ae14041f384d787860ea20d2c1a50fd513561a3809c89a3001c05c87fc899f025c04e83cf0201130e1e183e7084912fe46d839d124d10ee0d0843a897b12f44b3839712c912f61ce89ae896f12dc4eb839d12dd12de1cb839912ed129e1e283aa894b17342d6425f84be0362251c3d50dd60402040c1c70101128624b834288ef0e1c26e847686ab0d541d3449f85ce0b7a248c5110955120e196845888f30d1c04a447789ce0e4405680ab04d607b223ac397089e13d2238c1ed08c707fc10284aa88af0fb425f836c88ab122423c44438296052221fc1b9087d06b600281ac8883001441b443f81c209bc0d5443d81e6036214cc70b053110ee0ca82a6886f144427f442f800e002449a40138302004a10cc7b30431108e249881c88430d94165c44d05f2109c2b485c705960abc31a441f8a22117a207c4890881101e288818708bd100e0c083fd8a22116a075c1d1073203ac41d43fb8b4a2122031c7b300c507ce22682a283370b3c1b287ec82b71ecc0cd81f310ca05ac112815b0f710fe622689a68427058c10943f78b5608721f8c34901290cde1b2833687c3006c48143df8032) (ReplayFast.packedGroup 6 0xda418883b5131225ec22781df05a600540fc408586a603f404282bd07c6129a0fdc2f903f50c461a98085067e0c4419643f5875e0fb61548a50876b0d4c2d943a9839e0ea21d7c3f507da0ed41ff83af12ee1046204896c875f0ed41d783fe87ab02e423c809c875f0fdc2278397075e28ac21385410bc2286441d849f081224bc452800d12f229041ea85f28813113c204440d88fa1f74448440986ca18021ffc3ff023625ba202c5650a9a0534098883f1445100624b83ee83f307e449843ff8236007a1fbc01d130d0fbe1738a170c3619ea1dac3ef07690fd602e896a87e700744c243ef946a1254288829104c211c21dac3b507db261400e8974876b0ed44b5896d07da25c451a83e912dd0fb651a896f06ca0b2c4b983650912000428883470ace11621dac3ed00ba0ccc24a8a5100020a4410a801d068e0ccc4bc81df144607342d283270b860ed433c4185830a00021f6ca35003d0dd60c383750dd50f561a383d487d30c4c0cd43e7815218a4056423b8aca17ec2de854d096a0d1c11d8132830b0d1c3ba4169830a05a21eac1cf0bdd046e24b811a81930d1c064439f946a126428884db11160a442118447091e05fc1208207099214940914351873e0d42046c1d101190cf619e81d282ab01f40aa803282270be437740ab822601aa02dc05b015508b605c822c87a700744f443278f020f0c52d80ae85b30c9c16c4311892e0c441e3833e861b141406b84fe821f053408742bb893a169a158c59506d60d1c18683d2808f011c158421d843a063c270816300ad0876448852b0a5a299c10e8123041e0ec20e0c1c105750eee4e483971385042605c810887731e1409143a9800e17ba1d2c019003a226217dc0b10151098e13182fa8723060c0b6438d841200821c0c4af08be0d1c527436f83c205121b4c01d12c50d6610687e4821f077c087432983ba110a190c39905a104de132806881f304dc03c80f886270d1c00041898712062217ac16f0122050a176c12506be0bb42458458853b07541be429189ce000209bc193026d0a1e227874683f7113c0fd4273801a0e920a9c49302a5019619080648273002409c4129840204a2138c3890521051e24a814684db132c1f684c8832306443c2424984de09a4054422b803a241a086c5110219055e035830702ad07f61a48774838f0d64000403f83fa00fa0e2c201041a02b20abc3050249043613882630a01035e1f6831281ab14141f38500810f104c20d82f480bf0f54193848280bb00744be401f803a25fa000c4950a220da4254820b000209240be8123044a14040b782710041000624a851109520da410584eb083e116c1948a5105520aac1f7815701ae01741fa8273000214142b982f5024a0ea401e836f07220e3426e80c501aa02b4233848d0246007c11581c500be1a0434486850d16195408683bb07ba0c5404382870aa9071632f86650cc2196c32e853b077214241ee831508d100060ab841f14a20aac06b82730a22116c24a84a906520aa4000836904160904091848f038a071c1ea803681af144424a850106860f141f480d70751055e24a85110952107c22d832914a20aac1f783690652144424a80af01560e440ab8501070205fa0abc20b04da130414e864102ae122420e43ef870e0fbc22b834287df0f141f1812487ab0e3416c41578a221254206815707ce14040bf817d08b60e06246848f0f0d055e105840b0686215c136852302fe19040f6848f02ae111201fc03f07021ebc3ca43d389360d121e7c22502450a9617382a50c690eae14a818304950e960798050809b0aac026800287430e44108841686f7083c310816481df26544cd82cf132d017e02f80ee868316fc2ea861c824f0494205840d024e12741a04369892a0dea1aac2ab0b610d0e24a843686830da41a2433f86a61282192c4cb0992099c19242bf81e61e4a07ec353092e0af407e82be8663044453841bd889e06f2197c3610f390cb61f183aa851f11343e74105820a0d84057417f848205fa095c1bb05360a3c09542898552294a0b0c2a9147904ee17f844d05ce0b7207dc18101f605b40b5813b02c206ec144431d831e1a5a0f3c7eb03ce09bc054431b800e02e418bc03900660cbc16c430d87261742026c625074a1df4113804d01bd092e0b6816b0446087c1254301844e216a125c191024502661258098847f02440b940ef878208fc077412984c204a217dc24702450b7e15583e7074d0b0e1f983eb01550aee1078122854f08a413186f0853b10e4232429787d602ba148c3cb064e0492144c24104c6048a142c1cf09a9019e08a811100ce05bc3e8822885030444054427b87de0db213bc3ef015109d600e80191239016e02d811884bf00744d0405f8afe017a127c11101b1093614e848484730444055421d881e299c23e41f7817202aa0f0c15502b2048a0edc295040e133a0ecc38306d906f61cb8a1c82030bec08041a786420cb4412403180620c5a0c7c0310875062601884c282ff00c40d34179806213b20bbc0310639003e018800e82e700c40bb41078062041a0afc0310499054601887fa828700c4427413780621102095c0310f7d04a601887b880ef00c403b402180620082093c031074104960188424824700c415340a3889e0e5c0514121889a161a08fc2f90c5904761cb82de8203)))) (q (q (q (ReplayFast.packedGroup 6 0x8f417e858b050627ba17ac2a1031227b2150c01d002204f40c482a10197032c0da42d5844e200a150c29900220a8416a889f000a01e439d809101ff061c07f42d580220a8417382d512ae068c34b82b700290a861a48021036e170c2f183b68197003403c80b9006a00cc09582570402081c1c780ca836b001c05c81b502560a820dac0b9000e0c6c2d18413070a0e2411c8098819702e418d80750196052c16682d9068e06d2150c16503b608041984299803a0a2414c41e983ca07a411d42998022278414c88b700220bd415089e685eb06244f2814d00220bf42a6813102e2001403c877d00aa0054171812085330b9c16a89e703461a5c14c801485ab11340908a17002a0e4c115c2270c21067e5208399002903360038163019906261158011092a089c288800110ae067c28082d50311067e34b819f044e216c11d80d502c62062148c3cb06bd044e226811284570a241154259868e07c2115c01d04b208ac51a89ea84b308ac51a80150022125414882f5000208940e78347047607544a980d303e2096445e430d893a000428883470ba20e4c1868344863328d44f1408f83a215b40e481710b4a05b42988533042a023c30d8a46845708ac00a801107321254199800105220bd41a3821514890bd624a8511052212ac11284e50475096617a82588457005411581610c1e007414cc39900020d1c14c42f5817201e4019812b02c6095a115c01504560bd400e828913c10bd61cc801d06920a6652682e705c6101c45b4259812201e407f817b04ae02f414c425781220f3c17a422b803a252a09fc3930e59004614480108267159409986be8043074412b813f0d7d004600c80210c1a007400880150632004400a873b0456004400a813d0d2e1df40c681710372096448c814d026216242a68a0305fa17dc0a081dd123a246c26884990a42059410784c884b31df40b888cb04b20b9c44c40218032183400880150042007418cc04d122d00861158011002a007439d80208267153409f81328043226417386970efa05c412c8021119509be05c82be849300342b0843d013e0e4c1378339071a0d1c0d9409f813e17a42b04021800e02e4268824902c605e4010809681c320040704029805211b2115c019045504361138697087e1df206ac511092a089c34b80d50a02043420e40d790ae035c1a1410d892a0432178c2f106ea169a053c2f9014d004651a801086230c4c0f842d385562972156c18f055a048a008c01d00210b2e1d8840f0256083c3e68123031e14a4448410582f6048a024c1dd0209004605b801900920e64165801112210b2e203800105c60d1c5264049816e006402480c50732241c24a800105220d1c1ae82151052232a164c49505210126164804882770c6409d42c980320e9448b82c185ce0ade1cc831314990abe189808e84b30d240e88a8084771f3409181430f0906de2c683fa816f006448b40498032244201fc1a302d5007e1ae8000802b0a2400f803f002a0de405b401f807e08ec00a804906f2061412c801e830b11340c2415b83d606da024c015047600fc19982af0086086402485b111b205dc4c1802505fe1a0a064c2e3080d00fe00a823b056e032400a803f02b62644116c397089e109c50e85e305921b020adc36508120b2c00d898f00c6238a01fc01502b608b4226898d00c600fa116c22d131606144c6815d0af200fa0c2c2f905960b1c19a8a1c82b7061400d815b04320fa446e415b889a056c0bb88de856f08ec00a898512fa0abc4c38049089e0adc4c1878b077e229215bc44f0e26152c50c8215093e0b4a157c01502ee260c22682af04322362157c2ff0c6a1bbc1718407114906f617f81bc84b70d04235423b802a046c4bf801b0432236a116c3130135032610c825a816f235c00d897c810b1dc419487a4807f006c470401f8036237a00ac015055e007c064897712be005401f808512d6113c249896d059e026c349834905ce24b4451801b04760034469814b045902164b7896b12ee25b422780b7013500fe00f80c9002a0214199804312be25dc1cb844f0b6225a41b9897109b61a3c259892d007e02e4329421d8ff21e12064c0150932169c042801f019200544b5896d059e00042888347056617042e185e1056e0ce41608972810b007c042896e8193007c4b88015093203242d3896a8193032410e844d12e50af617c81bc803f005400f82af8926169a0a9c49b0b4d017624c85a6803f017400a8493003e0af40a9831107ee113c2ce814d012a0a1c157823a86230ccc4b384bd12c2113c5208a2b084e0d1c50c830f093e085437588a082a70af400f815300290b4e37588a482a70fdc22784270bfe178c52a80950d820d1c1b083d902a6141c28b8474857b017415e8015003e0da4199849900021444148822504420d1c199859d003a25e416989830032029446c8327034607941dc42d3803a0534226840504ae15a40ee832f125d0af615e801485830e4c05242bd819211342f6821d8f9a148422a88910346065410e429982c600ca064c00101920e7a0fcc2990d19007e00f808586aa005600a808512de0fd44bb841112e9021604283af05760c42042c015075e02144b783ed01fa25da042c3af05a628d4042401587e60fd400a83af07ee002c14382c1012903f604a83470b65005600f83f5075e) (ReplayFast.packedGroup 6 0x243c22582a281af2354484890b0fc611343e980d71219026e0bb809a81b30c6c1af409b8082009404d801501c60a8c49184bf0e59026e0688041004a0364491844d092a0b240008511044a0d1c04d892101d600b206cc49501b200b42db82690a2203ae231815a81b30b240008215044a08841a381e101b2061449440d9859e0acc2e285410605034601282890082065c48988d703e605dc48a408d889e2532014c481005102160c3878708b901ce0b882150b41010600d8025808223ac01289ab02ee097411f873d037a2692020c11b0082278c483802513d205dc0de89e6808301041558a7300e6009448f8085119501060128073122e247c2278397010a232c020816112220efc04688988083245c04288cb072e005410d81771236152c020891c819312e451080c8810b05dc093891a80e7046c0398025010a034406c80ea82770eac0b940eb82ee27d44a982d1009602361d5808c81b305dc06c80b903220232068c08500e6113c068895302ee22f40b486ef02c227aa068c177010a034403940d9837a255a068c1bd1182255c0b081b513dd01ce012808512b6034446289f702ee27f40c4832105c60054039818301190346068817713f9034622682ff0dde05844f8408581b205dc0e880d103a202141cb82311432178c147883b051227ba06cc02503a202144fe844d06e503464fa844b063d03262f0804984360e6c4028049039900c60e7826e804b0094144831913c200c40ce897880630e6416088b7012205244f3844d011a252c1a480c90ba100960128289134600c44d282ab14120344454813b11d500c60a480d911d6269c01882ff089a001c1cc80db0af602e42eb8361015a28842f081dd06720a140e440d9829208fa068c149134d03160638936804b0a240bc8199018a253c48888bb03a2024450482ef029200944f782ff0ce503160cc80d101b2075c0e880c501222824177814903a203ac012867302d30bac48b40c5818a05a445e40d99196227c04880d90e76005206cc95302ea0c844ab81a501b103461558a091132227c0e8808511820bfc460844d0556297425d80d08333046c0cc894f03ae07444f580c502d30e640b441998332075e00a819d8d2e067406a83b302e506660cc82e7056e254a0ccc1d1062106460eb879a82f302e40ba81e702b71f340c88122811b02e40ba808c8063005434b877d033200c400380b902ea05e404b404182b6010212ec06d134d08fe06389a683d7075424840a385ce028a0acc00706b220340ac859f06fa0e2418b40ff80f2001401940c788c2031c51a81ea818f07ac0368935134a0a244d1844d018e23ac17f82b912c60624173823e818f01b43e680c7000a01e439d80fe818f24d43e6834911520b9c06382d512c508fe39d88a883d7046c0f542338032265a0f5c06d135601b44d2893505120fc44d1410f855629e2049c38b098d011e07282e7008d01b608d806d003a267410c825c80db09f413f827d012608cc00d810f0506010411f844d00d9043e21088f281af01043e68172812709f4138827d021e08cc06b82a10036043c47a81870dd60a0c24981eb01260c9400a84df04950a8614180d7003601b644a82e70d2601b447740d78036035a13ec2a1043209f217ac7cd044e1a5c088873b028602a405d8802855f05ec0b542a1830a08ce14485e705120864119409385f2024a14cc0bf06ce08e206bc29911e5034606b85ba80930124068429983f623d2141c01d0b9509c600d88e684bb006c4784259831e0ee20cbc191032d07a635f82850b79065e1d98175032d076e0a1816e836b0b9c14340fb801203ea03bc3b302e601da0cbc12303321faa0c4c2ff0d29014e1e283c900a505a600082710591024e04983610af50556065825c829306740d2814906dd02360f3808d024505261108168827b08e430f82030fbe07b2093c44b0515043e226844f1361038e22783da81b3048c0cb836e81270e74316821b0bae28843178092819708340ed408f87860cf2046c00502a9004609680108117113c22689dc810300742d78011802206d40c4801d010201344f94081802206d40c480810556000c0038189036a0a0c008801d002a0204155849d12aa074404581df1412023c45f408b8556282414489f90b2a22fc12c89ec810300744f9407b944228b2008c01d011a1cf4065808d093a022c0a68283031200444ac81df051205240e783510a220004255834f0102017c1d0820f024e01ec01d40cb85a60232058ca09113d023600e8011011606d40c4813d12a6058406589ea81170a0c087814d0022022c00e808d009a0052046c2ab047a163429881d11412023415788c2811b16541b58347011a02c40f480ac81170a0c0a6823d0b1a14c42c48a0303a206d40088299002a0444113869701b2063407181410116077417d4299829a08f42c6853103a20074062808305320abc45e42998122001414c4283803a0a0a14cc07901fd0a0e14c828313ce00440c489e5055601340d1801502d605c415082ab029a04c42c6852f14e6252c50582e70576278214cc28305320aac150ca09116d0a66141844d08c20aec4f082e705620c32141c1b513c509c61a38832836b0a2400e82a100220a640c4813d05ea0a0c5398007017206d403a80790fde00cc0958165040e0df41388406850705344a781d101ba)) (q (ReplayFast.packedGroup 6 0xfc0d1885b016a05c40c38697042a22a400a82e7058226941558003085e0b4c50589a900f6156205bc0d1089e03ec00e812701ce26ac01f81a3042a090c0b881870b42073c0e8895b000e02e439e80b7099e036c05d840d05010346226844f01a102ee0d1803f10b616443e882230386048c0f280ba816f03c40a68011003a02dc227895b024e039c05c8161000e00fc10a80b502e2061c09885a1118a16340e782e70b86173c04e40b7829a03c42b281330a9a073c098817101e600fc05b813b000e0f52079c011007e049a078c14d0022074411e858b145228842fd81cb089e0854073c85b024d036e22789fa80e7216c039803e8127007c000835b0a220d5c176809307460d0a069c8fd019b006c4e540b581f6268c00889f0810b033405a8379010902d614480a7805226cc4dd89b5019a02d405389b9137626cc06981131155034e26d821d0926034c37581870de2180c0d58783048a048c0b1881901fe03e416b814a816b0d5406640a784b60b8c173801b1156078c47b403189be02d2014c0310052273405382891389029e06d89d3019a029c4ec801b059e23fc3e680f101ce25ca078c001068e03c2053c0db13a603343e6801b11fe029c073c22705ea07940ed40a792e60e641cf80a7059a21444a240db8e7a25140e880f280530334018802901b6037614489c081b703340188029089a04b406d82b1139604840c4801511f61cec11383b302ee200a06dc2e305ce101c45640a78f9a0d5426d82c9043a02d41e7402980520be4226812d01ce109c50c855d002a04fc0a2402981b611342138a1905f204b431a8a1d05c60e4c0148145002a029c4e18113115d00a60c386f108ba063401440318062273404580dd0212271206ec9dd011603341aa89d306e625140ba809505460c7c45883470eee25ca018c0cd011600c406e40a183a20d2451b80a1042a1bac4564031884e159450c854d0a8200c44e88397051e23ec424893f02ee05844e040318aca15042a68427143204b4053801510920af44a4803102c22722018c113063e00c445a40dd8116037407381531395039e1548a3d0219037606e89cb13820aac24d831f07de07444568a79127d037606e835513ad037606d812d084e286408f80151386056c089831f006222ba06dc13f11d103360968077019a26d44dd89bd021e037407380da821f04b403b89bd1276043c14489b2821f11340fe89b701cf0aac0898a09115503760b089b281b710844db40cd825a01dc06d808b089a273406e8945025a01dc06d844d01161cf406681611389033600d88ff13b6274c1b280d500020b241a3822503361fb411d89d9059a033206ec9cd13b603744e980e70576271206ec0dd0bca0c4c19b40e783a203cc4e9834901ce0cda079c2ab009a25cc50483111161036e096807701b6273c07989c706e605844a340f3825a01dc4ed8135128e04b4089801b116624040ac8347021e275415180f3002904d6096807713b6074442988550aca044c35f854d0a82006c459823d026a072c480800500f206bc0f78171045e094c02a8255029d036e14480da821b04340adc3731281043617c842714320b841c9833e81b704b403b80db021a27344e2894502ea07f4458860713a50436086815a82f32824456410d884e2864086817906e624f20bcc11302f20c7c0e88607128105e61b9889c821b04b400d8609072610840fd80a711f22724115801481b704b403b80db021a27344e989c502ea043c4584175884e170c152410d825a01dc08689c11396100408788ac821b04b403b810d0e7a270a086c4270bfa160450c810d030e1bc40c682f908da12041b1861c821b04b403b81130e7a22ba06dc12d00ee036c4e684090546277406a801481b704b403b8427143205d44e0817711f60b440de80db07262744086801482ef109c2e1831f039e05dc45681870dd61bc453c8215032610a4511838103ba091c288826301760a9a0bbc2e7050e19ec1a3817282eb1dd41a38007017202740e7831e82e700044e84169803623da084c161021105760e8801b118d056e1b9893e82130dcc4a240f381e604220acc5650a9a19ec2de82e3059a07e20a5c209036105261228782826f06a409b411d9212241c0fe890481d7113c08e40ab80f20c1c055402783020004075818108060d44013841e828b089c308810c827700741844127803a0f7a07ac01d129d029628880a5000103ae043841e814b0d5404740938a4e0bb2047c0a50a420f0c047809306bd021e043829081d3113c45c40bb81760a02027c6110222093c07a804f074d038e00c860c81af063c23f40b7803a02da068c01d13f902d624a81ea813f01b411f4053800a014a006c00d0365026e03b8998810b04b4012407784320092016c02d004a02d2027c3e303ed010610f8390805b009400d8232804b00b4012817700d900b608d8041005a2424068802502ee0614485402d82ee026c06880410512009406b80e3005a249c49182f90dde226c03b85b7031a013c09d892480ef248c490825b05c602140c381ac805b01dc071812702ba00b414580eb03ba28ac0748a230bc2073c10a816d013e1342093c0e30aca28ac2a685e1051603ac0ac824b02e204c40a5814502ce092426840eb91a223340fd88ce81af026c03b80d481370104012809b02ee2354484890b01ae) (ReplayFast.packedGroup 6 0x2241564023806a00b40108005004601140424023817a00d40168005009a080410281ff00661cec02980830076025c216802300aa016409786770166194202cc64d016619b202ac64f016619c2029c00500720aac15480530712051a029c4290959013605e829b051a0aac00280ad015209ec13b8413070e0e0c0af8150808b10a40f280a501d900fe0538044806b00fc05e8034807f023c1578256806b008404f82a901fe01d402c812b04ae07941c7804d014e00960368996804300d4010803700222684036885b0112009404380bd01320164030804c806f014c0d1808f006e02f402c4021806a008403d803f006f01e4214800500a6023c0f280bd014a00dc08584c880a701e4508806700d1011e14a808f0fa100fe03d8021006a01e4029803f10b6060c02340538532014a026c0ff00ea0aa42148521034e20c42644021806a01e404f804d00b202f405f805500d6044403d801f002a0aac0218021097a19e40ef89a9054626b2010c01f0556010c00e804b0cf2077c010895880d70aac03580af07d60db202cc079013e03fc03a80370fe202b40e2805580e607b201bc117006d013603c82ab013e02e407f807500aa0e1413d836d006f0b0c0354035806e013401a80190556241c484890f0812243201ac03704ea007c049803700b202e400281df14621afc0f48215039e0b3415f8097006a008c0b640938552038a02cc0590032243400f82ab05520474464405980b200b202ec2a904f20c5a02dc7d102de0994091403b813e001405c803b00aa016c13b87ef040200d403e816480b70aac04f80050fe2076401a809d00fa085a02ac79d075a07da01dc0b905520c6c2cf840b070a0e24006805a806f00dc0c38602806f001401d8055006e024c0558122806f00dc0b58171039e0172049c1e5017a024a055c5150845024e052821280ab00dc02a816a80b3007c010813a80ab00ec1548429000a062c09181e5017a0294265826d01520d9c08c807f062d00ee14d810702d600de1548005007601f40dc81bb037e00cc01b8055017e1d7c16c403b80760aac04f8123030600141c8824500b2090412382a90852024c257842308ee0dec1e580d88127048c1c88247048212aa03fc29b05560aa4214820702be0afc25583cd03a500ee2148005014a07942658367009a02f401d826d00fe024c1e383c3109901fe05e82a9000a01fc01a803302c60b640c3805480ff10a4002807f024a03dc06f816700b20f2c1e8884c814b0aa4107821109c6138418b4099841e084407f4093855610a41d382df07c61332047c0050286060c0a4816c811b05bc3e8816b04c20412045c6750cd604bc3374087810e080c10080fe810f098400287890246090c3c14081803e0a8a039c26904d601a202ec05d005901c611b857c80df007c2fe4001803e23ec037890300020d1c08d88fd05120b1c47c406f91f6046c11688fc80cb007c2fd4063803e109a02fc01f0041017600f8548809b03ec0404047826e08a200fc01f01f6011c2278127013e113c00f89d101f60f84023c077003e011c068808a808f00fc0b881a30fa2216c03b801f009a088c2c8806f0386048c03c8289017a08e414084c503ba04a444880650b3e018c02f844f00ba011c2b6899e80c7007c0748077003e113c02e88b4809b216c00f81a30fa208a408a826114e2018c02e844f003e018c02680770176267a031c077003e017e02f844f137d017e00f844f07a5013603b801f069601740464047929224e44a8895b12ba0b9c3094045818e2672012c221079d007e07d80b7003e004402e825e803f02ac012801f051201143e680470de2063c06083e70402030400381c7062d011e3e68007008e05ac0ca818f01820552023c7cd000e05f415680cb09a10116003803f0f9a05f40c382ad0182000c065859f062e0e243f98098807707941f3402585120094055801f002a1444039803b137226d449d8087059e00fc0b88187008e22aa01dc01f002a009402682d300020d1c039849d011e00fc0d1885b0f9a1e141568171030e085403185a1039e07442558943127e227402f83a1041e0b3c01d80710089023e01682ab011e24fc0e881f102f1023e0ae82ab0036231c0f88a09112d01ce01289c11366265449e81d100e608d2043c1691369018e0778995114e011c499404d809a1264052404d803e1f3424a851100020b24112825908c60134378840703460bcc1f380c306bd0136288849508c60b240008087083e059c026847f09fe0f9426b404d8a4e076405e80ac803f013434b83b3044e1cec00f84950a2200040498501010e023c07087f70779007e34b877d07660c740d080c1000e1254288801f038e075425581c1062d009603180248177074403940ab815602de05b8011010902de03683f88157122400083bd07fa0b2c0c38432813f04e403b405380f2044414f80ab02ae0c1402985b480f7007407d801100ba01ec04f873d006301ec00880fb134a027c01687cd016e0b240ed803101a902de000834701f6089c0cf407b816e13ac03d40b781f6004401682a902c2027c52e885b0bb226a202ec0b7003a03ec008802d089a113c05d816101b600fc0d1885b05e2017449a81710d2e085445489a9002a28b407285a50a5e14cc50582db019d036e07d801104b902ee07d801104ba01ee07d8011005a))) (q (q (ReplayFast.packedGroup 5 0x22ec143802105d20b9403185e3006a0cec1b883dd0699002e00080fb1346017c4a7400983be00da002c001003a002c4a9800512aa002407e894f00120e5c01585d50082000c44f4009800203ec06280110011002e081800101ea0aac00580070161002e24b80428013256c003c01d0001001600080fb018a004400e814d00ca28a40988171023601bc501802f0bc22884015857712a6256c09d894b009224bc1d9816b0286063405e80510281000600281390001001603b80018052006c00080fb000e0014005899300b20022005c0290036000407d8007000a00941808009845a00ea003c007002e001c004803b001e004a004c005005213ac1cb801b000203ec013885b03461f441148267006611fa003c005002a00a2002c0050ad6046c4e1811b009a011c0144005823626dc005811b0052270c004809b000a001c4578941004606da00ac08100290166180808480670bdc019402981ba000c45682e70236272c0328a13056a0d1c1438172804b00a4012403b8512272401d804713a1008e17385c314321dcc16280228077000c45a402780ee00ea009c013004d00c600e803080af01dc09e405581f6269201bc1d1006d014e07d801480a30774140404d800622ba00fc01f063d00c600f8030808f007c0ba4045803e04ca021c01f07dd010600f849e807f007c377403d803e0c3a01cc01f0cf500de00f86be806b007c5204033803e2872017c01f145500ae00f85fe8047007c16e4021803e0b82006c01f1461000e0028003001e008404f803b005602f400683930042027c01b8001005a00bc01582a9006600d4011860a806b075415f403380420aac04f803701a5008e00f801b136a028449f400d80420aac04f8037000200bc01580230552001401980bd077600d401c82cd019a003415985c10bc200f43f087ed13a20d944ef400d868e0cd41a4800d127e04044a44035805602f401a802e807b001401580a50852079426580bd005e0a3403f805700b900de01180368067008c01b802b005a00cc01786eb053600140c38035011605fc105805700ba02b201ac28d041e080403f80ac806708241068187011500be011802b052a0a3411486ea8057008404f803b01120aac04f8021006600ec01184b70086001401e803503061f44023816d04c600b412282410d220144331867501160f04017802b0cfe194c1bf81f500e100ee0428024806b048c0c7816f011a016c13380d708f60c8c1498297061500ce02080330112063c195812280670104010809f055200cc091807d02f609cc01f4033813e0084154822302de023c053802c8047008404f82a9006a00b401180a70122) (ReplayFast.packedGroup 3 0xf5c18a8395049900160078001001a00ac2ea8005072e00641f8809500820d1c44c889f092600bc14e801f007a073c10a84af02de05b41288142801f00040068011118a0b9c01c805f008a0d1c1d4895a801b046c00080fb001a00c44d5400d81f606d44544005800203ec03d8005005a22a44d582e701460d8407580570bae03244b14005800201ec01585d500320034002891f00122262006c9ff118600261cb8040800b046c000802b0baa01ec0068009042a216c002800f118a0104027804a801f018c2f180fb0d82086c1b0805700a5002e007800b13c1003e08d89eb000202d401585d5010621a443383970006)) (q (ReplayFast.packedGroup 1 0x1400080110056175400489e8801b046c00589e3000b046c000800500aa21c443688bd002227dc01580630baa170c1738773007e010402f803906ee) (ReplayFast.packedGroup 0 0x70512000c0058005001a22dc00280fb1342)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16836 : (runProg 6 (evenMask 217) (s16836,get4 s16836 0) p16836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h68 h69 h73 h75 h85 h89 h99 h101 h115 h117 h118 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s16836 := ⟨⟨⟨⟨⟨⟨(R u65 Z23 65),Z5870,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1444 96),(R u48 Z2467 48),Z3771⟩,⟨⟨Z403,Z6640,Z403,Z403⟩,(R u32 Z1634 32),Z2840,Z4584⟩,⟨⟨Z721,Z7105,Z721,Z721⟩,Z1996,(R Z3153 u117 117),Z5066⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),(R Z7455 u99 99),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,(R u48 Z2261 48),Z3460,Z5393⟩⟩,⟨⟨⟨(R u68 Z179 68),Z6168,(R u68 Z179 68),(R u68 Z179 68)⟩,(R u85 Z1501 85),(R u112 Z2484 112),Z3861⟩,⟨⟨(R u75 Z544 75),Z6932,(R u75 Z544 75),(R u75 Z544 75)⟩,(R u96 Z1655 96),(R u122 Z2984 122),Z4738⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7152,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2061 112),Z3248,Z5139⟩,⟨⟨(R u85 Z1189 85),(R (R Z7513 u89 89) u99 99),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2333,Z3553,Z5684⟩⟩,⟨⟨⟨Z262,Z6377,Z262,Z262⟩,(R u96 Z1546 96),(R (R Z2675 u114 114) u115 115),Z3881⟩,⟨⟨(R u68 Z605 68),(R Z7005 u99 99),(R u68 Z605 68),(R u68 Z605 68)⟩,(R Z1763 u114 114),Z3032,Z4903⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z7220,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R Z2133 u73 73),(R u112 (R u96 Z3300 96) 112),Z5197⟩,⟨⟨(R u96 Z1238 96),(R Z7588 u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2364 48),Z3637,Z5742⟩⟩,⟨⟨⟨Z309,(R Z6508 u89 89),Z309,Z309⟩,(R u96 Z1599 96),Z2787,Z4168⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z7080,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R u37 (R (R Z1897 u5 5) u33 33) 37),Z3087,Z4932⟩,⟨⟨(R u68 Z1029 68),(R Z7400 u89 89),(R u68 Z1029 68),(R u68 Z1029 68)⟩,Z2189,Z3394,Z5272⟩,⟨⟨(R u75 Z1394 75),(R (R Z7688 u89 89) u99 99),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u48 Z2411 48),Z3703,Z5827⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5951,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u96 Z1451 96),(R u112 Z2472 112),Z3820⟩,⟨⟨Z475,Z6668,Z475,Z475⟩,(R u32 Z1639 32),(R u118 Z2867 118),Z4668⟩,⟨⟨Z740,(R Z7121 u89 89),Z740,Z740⟩,(R (R Z2024 u99 99) u101 101),(R (R Z3179 u54 54) u58 58),Z5071⟩,⟨⟨(R u118 Z1137 118),Z7473,(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u112 Z2279 112),Z3489,Z5414⟩⟩,⟨⟨⟨(R u68 Z183 68),Z6212,(R u68 Z183 68),(R u68 Z183 68)⟩,(R Z1515 u89 89),(R u113 Z2518 113),Z3866⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z6950 u99 99),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,(R u113 (R u65 Z1695 65) 113),(R u122 (R Z2993 u114 114) 122),Z4751⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7159,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2070 112),Z3252,Z5145⟩,⟨⟨Z1194,(R Z7537 u99 99),Z1194,Z1194⟩,(R Z2343 u101 101),Z3564,Z5700⟩⟩,⟨⟨⟨Z287,(R Z6416 u99 99),Z287,Z287⟩,(R u96 Z1556 96),(R Z2679 u115 115),Z4052⟩,⟨⟨Z622,(R Z7042 u89 89),Z622,Z622⟩,(R u3 Z1783 3),(R Z3047 u115 115),Z4908⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z7226,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2145,Z3318,Z5230⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7596,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2378 112),Z3652,Z5746⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6535 u99 99),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1603 96),Z2797,Z4236⟩,⟨⟨Z678,Z7085,Z678,Z678⟩,(R u37 Z1933 37),Z3103,Z4936⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z7412 u89 89),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u75 Z2228 75),Z3417,Z5298⟩,⟨⟨(R u75 Z1405 75),(R (R Z7704 u89 89) u99 99),(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u112 Z2431 112),Z3710,Z5831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6110,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1458 96),(R u112 Z2476 112),Z3828⟩,⟨⟨Z497,Z6710,Z497,Z497⟩,(R u96 Z1646 96),Z2891,Z4704⟩,⟨⟨(R u75 Z761 75),(R Z7128 u99 99),(R u75 Z761 75),(R u75 Z761 75)⟩,(R Z2028 u99 99),(R u122 (R u118 Z3189 118) 122),Z5097⟩,⟨⟨(R u85 Z1175 85),Z7488,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u112 Z2287 112),Z3500,Z5537⟩⟩,⟨⟨⟨(R u68 Z187 68),Z6322,(R u68 Z187 68),(R u68 Z187 68)⟩,(R u32 Z1522 32),Z2646,Z3873⟩,⟨⟨Z565,Z6967,Z565,Z565⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u122 (R Z2998 u114 114) 122),Z4774⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7195,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u112 Z2076 112),Z3260,Z5167⟩,⟨⟨(R u32 Z1215 32),Z7563,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2349 48),Z3615,Z5707⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6436,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1560 96),(R u118 Z2774 118),Z4072⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7052,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R Z1844 u4 4),(R Z3073 u58 58),Z4915⟩,⟨⟨(R Z1015 u4 4),Z7256,(R Z1015 u4 4),(R Z1015 u4 4)⟩,(R u122 Z2168 122),Z3333,Z5253⟩,⟨⟨Z1315,(R Z7604 u99 99),Z1315,Z1315⟩,(R u112 Z2388 112),Z3661,Z5785⟩⟩,⟨⟨⟨Z353,(R Z6575 u99 99),Z353,Z353⟩,(R u96 Z1607 96),Z2821,Z4360⟩,⟨⟨Z697,Z7091,Z697,Z697⟩,(R u118 Z1969 118),Z3115,Z5056⟩,⟨⟨Z1095,Z7417,Z1095,Z1095⟩,(R u48 Z2243 48),Z3434,Z5306⟩,⟨⟨(R u32 Z1419 32),(R Z7740 u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2435 112),Z3760,Z5854⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z6136 u99 99),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,Z1482,(R u112 Z2480 112),Z3832⟩,⟨⟨(R Z507 u73 73),(R Z6892 u99 99),(R Z507 u73 73),(R Z507 u73 73)⟩,(R u96 Z1651 96),(R u113 Z2930 113),Z4733⟩,⟨⟨Z774,(R Z7139 u99 99),Z774,Z774⟩,(R u48 Z2045 48),Z3222,Z5122⟩,⟨⟨(R u85 Z1185 85),Z7494,(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u37 Z2313 37),Z3531,Z5658⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z6342,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,(R u32 Z1532 32),Z2671,Z3877⟩,⟨⟨(R u75 (R u68 Z593 68) 75),(R Z6991 u89 89),(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,Z1751,Z3009,Z4779⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z7214,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u48 (R u32 Z3274 32) 48),Z5185⟩,⟨⟨(R u96 Z1229 96),(R Z7582 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2360 48),Z3619,Z5731⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6445,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1576 32),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4148⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z7073 u99 99),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R Z1865 u99 99),(R Z3078 u58 58),Z4922⟩,⟨⟨(R u68 Z1023 68),(R Z7263 u99 99),(R u68 Z1023 68),(R u68 Z1023 68)⟩,(R u122 Z2178 122),Z3376,Z5264⟩,⟨⟨(R u122 Z1353 122),Z7619,(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u48 Z2404 48),Z3668,Z5823⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z6588 u99 99),(R u68 Z380 68),(R u68 Z380 68)⟩,(R u32 Z1629 32),(R (R Z2834 u115 115) u117 117),Z4496⟩,⟨⟨Z714,Z7097,Z714,Z714⟩,(R u37 Z1989 37),(R Z3131 u57 57),Z5062⟩,⟨⟨(R u85 Z1122 85),(R (R Z7435 u89 89) u99 99),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u48 Z2254 48),Z3446,Z5374⟩,⟨⟨(R u32 Z1430 32),(R Z7785 u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2458 48),Z3764,Z5859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z5871,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,(R u96 Z1445 96),(R u48 Z2468 48),Z3773⟩,⟨⟨Z459,Z6648,Z459,Z459⟩,(R u32 Z1636 32),(R Z2864 u54 54),Z4632⟩,⟨⟨Z723,Z7106,Z723,Z723⟩,Z1997,(R Z3155 u117 117),Z5068⟩,⟨⟨(R u85 Z1129 85),(R Z7457 u99 99),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u112 Z2269 112),Z3462,Z5394⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z6200 u99 99),(R u68 Z180 68),(R u68 Z180 68)⟩,(R u85 Z1506 85),(R u112 Z2485 112),Z3862⟩,⟨⟨(R u75 Z545 75),Z6933,(R u75 Z545 75),(R u75 Z545 75)⟩,(R u96 Z1656 96),(R u122 Z2985 122),Z4747⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7154,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2064 112),Z3249,Z5141⟩,⟨⟨(R u85 Z1190 85),(R Z7522 u99 99),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2337,Z3559,Z5692⟩⟩,⟨⟨⟨Z263,Z6397,Z263,Z263⟩,(R u96 Z1547 96),(R (R Z2676 u114 114) u115 115),Z3884⟩,⟨⟨(R u68 Z611 68),(R Z7007 u99 99),(R u68 Z611 68),(R u68 Z611 68)⟩,Z1770,Z3035,Z4904⟩,⟨⟨Z967,Z7221,Z967,Z967⟩,(R Z2134 u73 73),(R u112 (R u96 Z3306 96) 112),Z5203⟩,⟨⟨(R u96 Z1241 96),Z7590,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2375 112),Z3639,Z5743⟩⟩,⟨⟨⟨Z310,(R Z6509 u89 89),Z310,Z310⟩,(R u96 Z1600 96),Z2789,Z4172⟩,⟨⟨Z671,Z7081,Z671,Z671⟩,Z1924,Z3088,Z4933⟩,⟨⟨(R u68 Z1035 68),(R Z7402 u99 99),(R u68 Z1035 68),(R u68 Z1035 68)⟩,Z2201,Z3395,Z5280⟩,⟨⟨Z1395,(R (R Z7698 u89 89) u99 99),Z1395,Z1395⟩,(R u112 Z2428 112),Z3704,Z5828⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6042,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u96 Z1452 96),(R u112 Z2473 112),Z3821⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6672,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,(R u32 Z1642 32),(R u118 Z2869 118),Z4688⟩,⟨⟨(R Z745 u11 11),(R Z7124 u89 89),(R Z745 u11 11),(R Z745 u11 11)⟩,(R (R Z2025 u99 99) u101 101),(R (R Z3180 u54 54) u58 58),Z5072⟩,⟨⟨(R u118 Z1141 118),Z7477,(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u112 Z2280 112),Z3493,Z5417⟩⟩,⟨⟨⟨(R u68 Z184 68),Z6230,(R u68 Z184 68),(R u68 Z184 68)⟩,Z1519,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z3868⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z6960 u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,(R u113 (R u65 Z1705 65) 113),(R u122 (R Z2994 u114 114) 122),Z4757⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7169,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2071 112),Z3254,Z5146⟩,⟨⟨Z1199,(R Z7538 u99 99),Z1199,Z1199⟩,(R Z2345 u101 101),Z3589,Z5702⟩⟩,⟨⟨⟨Z288,Z6422,Z288,Z288⟩,(R u96 Z1557 96),(R u49 Z2692 49),Z4056⟩,⟨⟨Z628,(R Z7044 u99 99),Z628,Z628⟩,(R (R Z1786 u33 33) u51 51),(R Z3049 u115 115),Z4910⟩,⟨⟨Z989,(R (R Z7239 u89 89) u99 99),Z989,Z989⟩,(R Z2159 u58 58),Z3322,Z5236⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7598 u99 99),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2385 112),Z3654,Z5764⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6541,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1604 96),Z2807,Z4296⟩,⟨⟨Z679,(R Z7086 u99 99),Z679,Z679⟩,(R Z1950 u54 54),Z3105,Z5001⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z7413,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R u75 Z2231 75),Z3418,Z5303⟩,⟨⟨(R u75 Z1406 75),(R Z7734 u99 99),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u112 Z2432 112),Z3715,Z5832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z6120,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1463,(R u112 Z2477 112),Z3829⟩,⟨⟨Z498,Z6712,Z498,Z498⟩,(R u96 Z1647 96),(R u122 (R u113 Z2921 113) 122),Z4708⟩,⟨⟨Z765,Z7130,Z765,Z765⟩,(R (R Z2029 u99 99) u101 101),(R u122 Z3190 122),Z5100⟩,⟨⟨(R u85 Z1177 85),(R Z7490 u89 89),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2295,Z3510,Z5560⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z6324,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,(R u32 Z1523 32),Z2647,Z3874⟩,⟨⟨(R Z588 u11 11),Z6969,(R Z588 u11 11),(R Z588 u11 11)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2999,Z4775⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7202,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2083,Z3261,Z5173⟩,⟨⟨(R u32 Z1218 32),(R Z7578 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2350 48),Z3616,Z5720⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6441,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u32 Z1573 32),(R u118 Z2775 118),Z4104⟩,⟨⟨Z647,Z7069,Z647,Z647⟩,(R u68 Z1860 68),(R Z3074 u58 58),Z4916⟩,⟨⟨(R u68 Z1018 68),(R Z7258 u99 99),(R u68 Z1018 68),(R u68 Z1018 68)⟩,(R u122 Z2170 122),Z3335,Z5258⟩,⟨⟨(R Z1330 u58 58),Z7614,(R Z1330 u58 58),(R Z1330 u58 58)⟩,(R u112 Z2389 112),Z3663,Z5788⟩⟩,⟨⟨⟨Z377,(R Z6576 u99 99),Z377,Z377⟩,(R u96 Z1608 96),Z2822,Z4440⟩,⟨⟨Z702,Z7093,Z702,Z702⟩,(R u118 Z1970 118),Z3121,Z5058⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z7419,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,(R u48 Z2248 48),Z3437,Z5309⟩,⟨⟨(R u32 Z1420 32),(R Z7776 u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2436 112),Z3761,Z5855⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z6148,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,Z1485,(R u112 Z2481 112),Z3854⟩,⟨⟨(R Z508 u73 73),Z6894,(R Z508 u73 73),(R Z508 u73 73)⟩,(R u96 Z1652 96),(R u113 Z2933 113),Z4734⟩,⟨⟨Z777,(R Z7141 u99 99),Z777,Z777⟩,(R u48 Z2047 48),Z3228,Z5127⟩,⟨⟨(R u85 Z1186 85),Z7495,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2314,Z3533,Z5661⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z6344,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,(R u32 Z1533 32),Z2672,Z3878⟩,⟨⟨(R u75 Z594 75),(R Z6992 u99 99),(R u75 Z594 75),(R u75 Z594 75)⟩,Z1756,Z3018,Z4854⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z7216 u89 89),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R u48 (R u32 Z3280 32) 48),Z5186⟩,⟨⟨(R u96 Z1232 96),(R Z7584 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2361 48),Z3620,Z5733⟩⟩,⟨⟨⟨Z300,Z6448,Z300,Z300⟩,(R u32 Z1578 32),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4152⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z7075,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u37 Z1879 37),(R u122 Z3080 122),Z4924⟩,⟨⟨Z1024,(R Z7264 u99 99),Z1024,Z1024⟩,(R u122 Z2179 122),Z3378,Z5265⟩,⟨⟨(R Z1354 u89 89),Z7628,(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u48 Z2405 48),Z3675,Z5824⟩⟩,⟨⟨⟨(R u68 Z386 68),(R Z6596 u99 99),(R u68 Z386 68),(R u68 Z386 68)⟩,(R u32 Z1630 32),(R (R Z2835 u115 115) u117 117),Z4512⟩,⟨⟨Z718,(R Z7098 u99 99),Z718,Z718⟩,(R u37 Z1990 37),Z3132,Z5063⟩,⟨⟨(R u85 Z1124 85),(R Z7437 u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u48 Z2255 48),Z3447,Z5381⟩,⟨⟨(R u32 Z1431 32),(R Z7786 u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2461 48),Z3765,Z5862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5872,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u96 Z1446 96),(R u48 Z2469 48),Z3774⟩,⟨⟨Z471,Z6650,Z471,Z471⟩,(R u32 Z1637 32),Z2865,Z4644⟩,⟨⟨Z724,(R Z7118 u89 89),Z724,Z724⟩,Z2013,(R Z3156 u117 117),Z5069⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),(R Z7459 u99 99),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,(R u112 Z2273 112),Z3465,Z5396⟩⟩,⟨⟨⟨(R u68 Z181 68),Z6208,(R u68 Z181 68),(R u68 Z181 68)⟩,(R u85 Z1507 85),(R u112 Z2487 112),Z3863⟩,⟨⟨(R u75 Z548 75),(R Z6937 u99 99),(R u75 Z548 75),(R u75 Z548 75)⟩,(R u96 Z1657 96),(R u122 Z2988 122),Z4748⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7156,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2065 112),Z3250,Z5143⟩,⟨⟨Z1192,(R Z7532 u99 99),Z1192,Z1192⟩,Z2340,Z3560,Z5694⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6406 u89 89),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u96 Z1548 96),(R (R Z2677 u114 114) u115 115),Z3976⟩,⟨⟨Z618,(R Z7008 u99 99),Z618,Z618⟩,(R u3 Z1772 3),Z3044,Z4905⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z7223,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R Z2135 u73 73),(R u112 (R u96 Z3309 96) 112),Z5211⟩,⟨⟨(R u96 Z1245 96),Z7593,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2376 112),Z3641,Z5744⟩⟩,⟨⟨⟨Z334,(R Z6520 u89 89),Z334,Z334⟩,(R u96 Z1601 96),Z2795,Z4184⟩,⟨⟨Z676,Z7082,Z676,Z676⟩,(R u37 Z1928 37),(R u122 Z3093 122),Z4934⟩,⟨⟨Z1037,Z7404,Z1037,Z1037⟩,Z2203,Z3397,Z5287⟩,⟨⟨(R u75 Z1396 75),(R (R Z7699 u89 89) u99 99),(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u112 Z2429 112),Z3706,Z5829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6080,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1456 96),(R u112 Z2474 112),Z3823⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6696,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u96 Z1644 96),(R u118 Z2870 118),Z4696⟩,⟨⟨(R Z747 u11 11),(R Z7126 u89 89),(R Z747 u11 11),(R Z747 u11 11)⟩,(R (R Z2026 u99 99) u101 101),(R Z3182 u54 54),Z5083⟩,⟨⟨Z1148,Z7484,Z1148,Z1148⟩,(R u112 Z2285 112),Z3495,Z5459⟩⟩,⟨⟨⟨(R u68 Z185 68),Z6298,(R u68 Z185 68),(R u68 Z185 68)⟩,(R u32 Z1520 32),Z2628,Z3869⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z6962 u99 99),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,Z1712,(R u122 (R Z2996 u114 114) 122),Z4763⟩,⟨⟨Z883,Z7189,Z883,Z883⟩,(R u112 Z2073 112),Z3255,Z5147⟩,⟨⟨(R u32 Z1209 32),Z7550,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R Z2346 u101 101),Z3594,Z5704⟩⟩,⟨⟨⟨Z290,Z6424,Z290,Z290⟩,(R u96 Z1558 96),(R u49 (R u37 Z2693 37) 49),Z4060⟩,⟨⟨Z634,Z7049,Z634,Z634⟩,Z1818,(R Z3051 u115 115),Z4911⟩,⟨⟨Z993,(R Z7247 u89 89),Z993,Z993⟩,(R Z2162 u58 58),Z3328,Z5242⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7601 u99 99),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2386 112),Z3656,Z5765⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6573 u99 99),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1605 96),(R Z2810 u51 51),Z4304⟩,⟨⟨Z680,Z7088,Z680,Z680⟩,(R u118 Z1962 118),Z3108,Z5007⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z7414 u99 99),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R Z2236 u99 99),Z3420,Z5304⟩,⟨⟨(R Z1408 u89 89),(R Z7735 u99 99),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u112 Z2433 112),Z3756,Z5836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z6126 u89 89),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1466,(R u112 Z2478 112),Z3830⟩,⟨⟨Z503,Z6887,Z503,Z503⟩,(R u96 Z1648 96),(R u122 (R u113 Z2924 113) 122),Z4720⟩,⟨⟨(R u75 Z767 75),Z7133,(R u75 Z767 75),(R u75 Z767 75)⟩,(R u48 Z2035 48),(R u122 (R u118 Z3202 118) 122),Z5110⟩,⟨⟨(R u85 Z1178 85),Z7491,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u37 Z2303 37),Z3528,Z5597⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z6334,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,(R u32 Z1530 32),Z2648,Z3875⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z6970,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3005,Z4777⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7206 u99 99),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2084,Z3262,Z5183⟩,⟨⟨(R u32 Z1219 32),(R (R Z7579 u89 89) u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2351 48),Z3617,Z5727⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6443,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1574 32),(R u118 Z2776 118),Z4116⟩,⟨⟨Z648,(R Z7071 u89 89),Z648,Z648⟩,(R u68 Z1863 68),(R Z3075 u58 58),Z4918⟩,⟨⟨(R u68 Z1021 68),(R Z7259 u99 99),(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R u122 Z2172 122),Z3337,Z5261⟩,⟨⟨(R u122 Z1349 122),Z7616,(R u122 Z1349 122),(R u122 Z1349 122)⟩,(R u112 Z2390 112),Z3665,Z5791⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z6577 u99 99),(R Z378 u4 4),(R Z378 u4 4)⟩,(R u32 Z1627 32),Z2823,Z4452⟩,⟨⟨Z704,Z7094,Z704,Z704⟩,(R Z1972 u101 101),(R Z3126 u57 57),Z5059⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z7421,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,(R u48 Z2249 48),Z3439,Z5312⟩,⟨⟨(R u32 Z1425 32),(R Z7778 u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2437 112),Z3762,Z5856⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z6156,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,(R Z1490 u21 21),(R u112 Z2482 112),Z3859⟩,⟨⟨(R Z509 u73 73),Z6904,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u96 Z1653 96),(R u113 Z2936 113),Z4735⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7143 u99 99),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2048 48),Z3234,Z5133⟩,⟨⟨(R u85 Z1187 85),Z7497,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u37 Z2315 37),Z3534,Z5671⟩⟩,⟨⟨⟨Z247,Z6346,Z247,Z247⟩,(R u32 Z1534 32),Z2673,Z3879⟩,⟨⟨(R u75 (R u68 Z599 68) 75),(R Z7002 u99 99),(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,(R Z1759 u114 114),Z3029,Z4878⟩,⟨⟨Z936,Z7217,Z936,Z936⟩,Z2110,(R u48 (R u32 Z3283 32) 48),Z5189⟩,⟨⟨(R u96 Z1235 96),(R Z7586 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2362 48),Z3632,Z5738⟩⟩,⟨⟨⟨(R u3 Z305 3),(R (R Z6498 u89 89) u99 99),(R u3 Z305 3),(R u3 Z305 3)⟩,(R u32 Z1579 32),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4160⟩,⟨⟨(R Z667 u73 73),Z7076,(R Z667 u73 73),(R Z667 u73 73)⟩,(R u37 (R (R Z1894 u5 5) u33 33) 37),(R u122 Z3081 122),Z4926⟩,⟨⟨(R u68 Z1025 68),Z7282,(R u68 Z1025 68),(R u68 Z1025 68)⟩,(R u122 Z2182 122),Z3380,Z5266⟩,⟨⟨Z1360,Z7629,Z1360,Z1360⟩,(R u48 Z2406 48),Z3697,Z5825⟩⟩,⟨⟨⟨(R u68 Z391 68),(R Z6600 u99 99),(R u68 Z391 68),(R u68 Z391 68)⟩,(R u32 Z1632 32),(R (R Z2836 u115 115) u117 117),Z4536⟩,⟨⟨Z719,Z7100,Z719,Z719⟩,(R u37 Z1992 37),Z3138,Z5064⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),(R Z7444 u99 99),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,(R u48 Z2259 48),Z3452,Z5391⟩,⟨⟨(R u32 Z1432 32),(R Z7793 u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2462 48),Z3767,Z5864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5879,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u96 Z1450 96),(R u48 Z2471 48),Z3793⟩,⟨⟨Z472,Z6652,Z472,Z472⟩,(R u32 Z1638 32),(R Z2866 u54 54),Z4648⟩,⟨⟨Z739,(R (R Z7119 u89 89) u99 99),Z739,Z739⟩,Z2023,Z3158,Z5070⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),(R Z7460 u99 99),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,(R u112 Z2274 112),Z3488,Z5411⟩⟩,⟨⟨⟨(R u68 Z182 68),Z6209,(R u68 Z182 68),(R u68 Z182 68)⟩,(R u85 Z1512 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3864⟩,⟨⟨(R u75 Z557 75),Z6946,(R u75 Z557 75),(R u75 Z557 75)⟩,(R u96 Z1658 96),(R u122 Z2991 122),Z4749⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7157,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2067 112),Z3251,Z5144⟩,⟨⟨Z1193,(R Z7535 u99 99),Z1193,Z1193⟩,(R Z2342 u101 101),Z3561,Z5696⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6408 u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1549 96),(R (R Z2678 u114 114) u115 115),Z3984⟩,⟨⟨Z621,Z7040,Z621,Z621⟩,(R u3 Z1774 3),(R Z3046 u115 115),Z4906⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z7225,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2136,(R u112 (R u96 Z3310 96) 112),Z5217⟩,⟨⟨(R u96 Z1247 96),Z7595,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2377 112),Z3649,Z5745⟩⟩,⟨⟨⟨Z346,(R Z6533 u99 99),Z346,Z346⟩,(R u96 Z1602 96),Z2796,Z4212⟩,⟨⟨Z677,(R Z7084 u89 89),Z677,Z677⟩,(R u37 Z1931 37),(R u122 Z3094 122),Z4935⟩,⟨⟨(R u85 Z1070 85),Z7410,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u75 Z2225 75),Z3399,Z5293⟩,⟨⟨(R u75 Z1403 75),(R (R Z7701 u89 89) u99 99),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u112 Z2430 112),Z3708,Z5830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6098,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1457 96),(R u112 Z2475 112),Z3827⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6700,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u96 Z1645 96),(R u118 Z2879 118),Z4700⟩,⟨⟨(R Z749 u11 11),(R Z7127 u89 89),(R Z749 u11 11),(R Z749 u11 11)⟩,(R Z2027 u101 101),(R (R Z3184 u54 54) u58 58),Z5091⟩,⟨⟨Z1173,Z7485,Z1173,Z1173⟩,(R u112 Z2286 112),Z3496,Z5483⟩⟩,⟨⟨⟨(R u68 Z186 68),(R Z6314 u99 99),(R u68 Z186 68),(R u68 Z186 68)⟩,(R u32 Z1521 32),Z2645,Z3870⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z6964,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,Z1723,(R u122 (R Z2997 u114 114) 122),Z4773⟩,⟨⟨Z894,(R Z7193 u99 99),Z894,Z894⟩,(R u112 Z2074 112),Z3259,Z5160⟩,⟨⟨(R u32 Z1212 32),Z7551,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R Z2347 u101 101),Z3613,Z5706⟩⟩,⟨⟨⟨Z293,Z6428,Z293,Z293⟩,(R u96 Z1559 96),(R u49 (R u37 Z2698 37) 49),Z4064⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z7051,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1821,Z3052,Z4913⟩,⟨⟨(R Z1014 u4 4),(R Z7248 u99 99),(R Z1014 u4 4),(R Z1014 u4 4)⟩,(R u122 Z2165 122),Z3331,Z5247⟩,⟨⟨Z1307,(R Z7603 u99 99),Z1307,Z1307⟩,(R u112 Z2387 112),Z3658,Z5767⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6574 u99 99),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1606 96),(R Z2813 u51 51),Z4352⟩,⟨⟨Z695,Z7089,Z695,Z695⟩,(R u118 Z1966 118),Z3109,Z5053⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z7416,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z2242,Z3433,Z5305⟩,⟨⟨(R u32 Z1418 32),(R Z7737 u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2434 112),Z3759,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6128 u89 89),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1476,(R u112 Z2479 112),Z3831⟩,⟨⟨(R Z506 u73 73),Z6888,(R Z506 u73 73),(R Z506 u73 73)⟩,(R u96 Z1650 96),(R u122 (R u113 Z2927 113) 122),Z4732⟩,⟨⟨(R u75 Z768 75),(R Z7138 u99 99),(R u75 Z768 75),(R u75 Z768 75)⟩,(R u48 Z2039 48),Z3211,Z5116⟩,⟨⟨Z1181,(R Z7492 u99 99),Z1181,Z1181⟩,(R u37 Z2312 37),Z3530,Z5603⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z6336,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,(R u32 Z1531 32),(R (R Z2652 u50 50) u51 51),Z3876⟩,⟨⟨(R Z591 u4 4),(R (R Z6983 u89 89) u99 99),(R Z591 u4 4),(R Z591 u4 4)⟩,Z1749,Z3006,Z4778⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z7211,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3264,Z5184⟩,⟨⟨(R u32 Z1221 32),(R Z7581 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2352 48),Z3618,Z5730⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6444,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u32 Z1575 32),(R u118 Z2780 118),Z4124⟩,⟨⟨Z660,Z7072,Z660,Z660⟩,(R u68 Z1864 68),Z3077,Z4921⟩,⟨⟨Z1022,(R Z7261 u99 99),Z1022,Z1022⟩,(R u122 Z2176 122),Z3339,Z5263⟩,⟨⟨(R u122 Z1352 122),Z7617,(R u122 Z1352 122),(R u122 Z1352 122)⟩,(R u48 Z2403 48),Z3666,Z5816⟩⟩,⟨⟨⟨(R Z379 u4 4),(R Z6580 u99 99),(R Z379 u4 4),(R Z379 u4 4)⟩,(R u32 Z1628 32),Z2833,Z4460⟩,⟨⟨Z706,(R Z7096 u89 89),Z706,Z706⟩,Z1977,(R Z3130 u57 57),Z5060⟩,⟨⟨(R Z1121 u54 54),Z7422,(R Z1121 u54 54),(R Z1121 u54 54)⟩,(R u48 Z2253 48),Z3445,Z5362⟩,⟨⟨(R u32 Z1426 32),(R Z7781 u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2456 48),Z3763,Z5857⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z6164,(R u68 Z178 68),(R u68 Z178 68)⟩,(R u85 Z1500 85),(R u112 Z2483 112),Z3860⟩,⟨⟨(R Z510 u73 73),(R Z6908 u99 99),(R Z510 u73 73),(R Z510 u73 73)⟩,(R u96 Z1654 96),(R u122 Z2978 122),Z4736⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7144 u99 99),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2050 48),Z3235,Z5137⟩,⟨⟨(R u85 Z1188 85),Z7500,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2327,Z3540,Z5681⟩⟩,⟨⟨⟨Z261,(R Z6368 u99 99),Z261,Z261⟩,(R u32 Z1535 32),Z2674,Z3880⟩,⟨⟨(R u75 (R u68 Z600 68) 75),(R Z7003 u99 99),(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,(R Z1762 u114 114),Z3031,Z4900⟩,⟨⟨(R u3 Z944 3),(R Z7218 u99 99),(R u3 Z944 3),(R u3 Z944 3)⟩,Z2121,(R u48 (R u32 Z3284 32) 48),Z5192⟩,⟨⟨(R u96 Z1236 96),(R Z7587 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2363 48),Z3635,Z5741⟩⟩,⟨⟨⟨Z308,(R (R Z6500 u89 89) u99 99),Z308,Z308⟩,(R u32 Z1582 32),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4164⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z7078,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u37 (R (R Z1896 u5 5) u33 33) 37),(R u122 Z3082 122),Z4927⟩,⟨⟨(R u68 Z1027 68),Z7398,(R u68 Z1027 68),(R u68 Z1027 68)⟩,Z2184,Z3393,Z5267⟩,⟨⟨Z1375,Z7632,Z1375,Z1375⟩,(R u48 Z2407 48),Z3701,Z5826⟩⟩,⟨⟨⟨(R u68 Z392 68),Z6632,(R u68 Z392 68),(R u68 Z392 68)⟩,(R u32 Z1633 32),(R (R Z2839 u115 115) u117 117),Z4572⟩,⟨⟨Z720,Z7103,Z720,Z720⟩,(R u37 Z1993 37),(R Z3152 u117 117),Z5065⟩,⟨⟨(R u85 Z1127 85),(R Z7454 u99 99),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u48 Z2260 48),Z3456,Z5392⟩,⟨⟨(R u96 Z1440 96),(R Z7796 u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2464 48),Z3769,Z5867⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16836 ok16836)
