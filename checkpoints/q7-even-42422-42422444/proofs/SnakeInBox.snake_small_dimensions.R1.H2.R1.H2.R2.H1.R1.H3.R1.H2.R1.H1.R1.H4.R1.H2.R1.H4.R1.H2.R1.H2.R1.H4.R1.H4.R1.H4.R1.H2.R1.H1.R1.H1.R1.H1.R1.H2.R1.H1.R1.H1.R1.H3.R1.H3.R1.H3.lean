import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s21058 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 7526956208386795044880) (lf 286731) (lf 286731)) (node (lf 16174686383) (lf 108862456250404) (lf 16174686383) (lf 16174686383)) (node (lf 135804116066455) (lf 10066624534) (lf 135804116066455) (lf 135804116066455)) (lf 3359031)) (node (node (lf 774704907479523460) (lf 9298140883638609985564) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4094124085) (lf 630578721870413832) (lf 4094124085) (lf 4094124085)) (node (lf 14967038159) (lf 950308) (lf 14967038159) (lf 14967038159)) (lf 3178869)) (node (node (lf 6715326495144419672198) (lf 9298113875234985246772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1630279) (lf 675616917167456268) (lf 1630279) (lf 1630279)) (node (lf 140204310192311) (lf 115456506396754) (lf 140204310192311) (lf 140204310192311)) (lf 783712101566103580)) (node (node (lf 1315079681447600162) (lf 1107974028146950152) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 936862535504150670) (lf 7748542316153569624078) (lf 936862535504150670) (lf 936862535504150670)) (lf 3326211) (lf 981880382318559267))) (node (node (node (lf 13355835527) (lf 9371765723749927010320) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 141298385092646) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 909809595886157846) (lf 14564384981) (lf 14564384981)) (lf 3293511)) (node (node (lf 113811198697607) (lf 9150512888952648220702) (lf 113811198697607) (lf 113811198697607)) (node (lf 16980091053) (lf 675614718144200712) (lf 16980091053) (lf 16980091053)) (node (lf 1810593) (lf 115459861659686) (lf 1810593) (lf 1810593)) (lf 3375485)) (node (node (lf 972878685320454294) (lf 9371927876426256826426) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 57729259986953) (lf 891789699281633292) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056315) (lf 16778215540) (lf 2056315) (lf 2056315)) (lf 756691603313459230)) (node (node (lf 57727112241161) (lf 141296640294924) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 1125977980356362254) (lf 16174948559) (lf 16174948559)) (lf 3326221) (lf 981884780365135907))) (node (node (node (lf 92918464454789) (lf 6641584554839210524696) (lf 92918464454789) (lf 92918464454789)) (node (lf 9076653869361651826838) (lf 1107994370789785670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139091) (lf 137449020801046) (lf 138003542139091) (lf 138003542139091)) (lf 3277139)) (node (node (lf 114908697059465) (lf 9150503887250951602216) (lf 114908697059465) (lf 114908697059465)) (node (lf 17114325151) (lf 909801898499457032) (lf 17114325151) (lf 17114325151)) (node (lf 8255283307) (lf 9224317901636362715206) (lf 8255283307) (lf 8255283307)) (lf 783705503086960656)) (node (node (lf 4093878293) (lf 9298276018015710412876) (lf 4093878293) (lf 4093878293)) (node (lf 119860593524939) (lf 9396125708) (lf 119860593524939) (lf 119860593524939)) (lf 114852675792889672658288700) (lf 774711499381112872)) (node (node (lf 1417261) (lf 141296774479886) (lf 1417261) (lf 1417261)) (node (lf 119861130461395) (lf 294932) (lf 119861130461395) (lf 119861130461395)) (lf 3424537) (lf 963883575726948387))) (node (node (node (lf 5033287691) (lf 9371657643955939688476) (lf 5033287691) (lf 5033287691)) (node (lf 12416622745) (lf 17247928424) (lf 12416622745) (lf 12416622745)) (node (lf 14832853149) (lf 111057654333476) (lf 14832853149) (lf 14832853149)) (lf 3260771)) (node (node (lf 1243039680132481045) (lf 9371765739143089799212) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 2105521) (lf 7453124193896525578252) (lf 2105521) (lf 2105521)) (node (lf 17181843632) (lf 111057923014730) (lf 17181843632) (lf 17181843632)) (lf 774702703288090648)) (node (node (lf 999903581619609742) (lf 725156514947497992) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1695823) (lf 747675606019506190) (lf 1695823) (lf 1695823)) (lf 1056895) (lf 927836086473162787)) (node (node (lf 11745419407) (lf 17247830036) (lf 11745419407) (lf 11745419407)) (node (lf 65426781003799) (lf 1107996566926999572) (lf 65426781003799) (lf 65426781003799)) (lf 3211559) (lf 1135026961187029027)))) (node (node (node (node (lf 1204357) (lf 6420169578360718196752) (lf 1204357) (lf 1204357)) (node (lf 11879653521) (lf 10805411876) (lf 11879653521) (lf 11879653521)) (node (lf 9076770979996205891734) (lf 7453232285785140805654) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391803)) (node (node (lf 7527046286980976582788) (lf 7379454321087469649950) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8389107765) (lf 78074452492296) (lf 8389107765) (lf 8389107765)) (node (lf 14966972575) (lf 1126035154961088548) (lf 14966972575) (lf 14966972575)) (lf 3252619)) (node (node (lf 7896026205551489900678) (lf 9372026952319524274228) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1468220762757849154) (lf 909804095509135372) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 136356019486902) (lf 1108000964973789266) (lf 136356019486902) (lf 136356019486902)) (lf 918820090991370268)) (node (node (lf 1324087980348203042) (lf 88520081440780) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1712209) (lf 909805197839646734) (lf 1712209) (lf 1712209)) (lf 3482023) (lf 1144009971319988270))) (node (node (node (lf 7305658333200028598407) (lf 7896107262643771342864) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12617973941) (lf 91270270582822) (lf 12617973941) (lf 12617973941)) (node (lf 14564368585) (lf 945838392368316438) (lf 14564368585) (lf 14564368585)) (lf 3539273)) (node (node (lf 927837191354318991) (lf 9298140884738121613342) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228243487) (lf 909801896485879816) (lf 4228243487) (lf 4228243487)) (node (lf 2105553) (lf 137450094542886) (lf 2105553) (lf 2105553)) (lf 3359103)) (node (node (lf 3959676957) (lf 9150512912042392404040) (lf 3959676957) (lf 3959676957)) (node (lf 14027399367) (lf 111060070252556) (lf 14027399367) (lf 14027399367)) (lf 13946306041455445885018) (lf 819741997224189982)) (node (node (lf 101716168335497) (lf 141296640360460) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432081) (lf 1125977980356427790) (lf 14027432081) (lf 14027432081)) (lf 3440913) (lf 981886979388424227))) (node (node (node (lf 110512261177481) (lf 7895963151853741735960) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639543) (lf 111061479784522) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855819) (lf 91266444738596) (lf 138003407855819) (lf 138003407855819)) (lf 3424597)) (node (node (lf 7674638256168252850316) (lf 8855401018067335692328) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564857) (lf 9076707886164538376200) (lf 1564857) (lf 1564857)) (node (lf 68726792478765) (lf 1126008766681907270) (lf 68726792478765) (lf 68726792478765)) (lf 927820693310300176)) (node (node (lf 120958896832669) (lf 9372026966613175435342) (lf 120958896832669) (lf 120958896832669)) (node (lf 1679437) (lf 675618010907705358) (lf 1679437) (lf 1679437)) (lf 140754468946108) (lf 927833887449874467)) (node (node (lf 11879686285) (lf 88520216444942) (lf 11879686285) (lf 11879686285)) (node (lf 119861130453138) (lf 91266444738580) (lf 119861130453138) (lf 119861130453138)) (lf 3244315) (lf 981901273039798307))) (node (node (node (lf 24740957921293) (lf 7379472334386467536924) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622809) (lf 2105452) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 1107996566926999588) (lf 16980353229) (lf 16980353229)) (lf 3211625)) (node (node (lf 47830836387863) (lf 9371864818334892130348) (lf 47830836387863) (lf 47830836387863)) (node (lf 614467) (lf 78074720927756) (lf 614467) (lf 614467)) (node (lf 66528305913909) (lf 1126010965705162826) (lf 66528305913909) (lf 66528305913909)) (lf 918817891968114712)) (node (node (lf 270365) (lf 88519813005320) (lf 270365) (lf 270365)) (node (lf 52232104501263) (lf 9529753614) (lf 52232104501263) (lf 52232104501263)) (lf 2105599) (lf 981879282806915107)) (node (node (lf 3288719401) (lf 17247928340) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415315) (lf 14093533204) (lf 135804250415315) (lf 135804250415315)) (lf 3375401) (lf 1135039055815114787)))) (node (node (node (node (lf 1122437) (lf 8043483056850111528976) (lf 1122437) (lf 1122437)) (node (lf 12282405011) (lf 10805477412) (lf 12282405011) (lf 12282405011)) (node (lf 5973401673) (lf 891795196571336726) (lf 5973401673) (lf 5973401673)) (lf 3408193)) (node (node (lf 25840603766799) (lf 7896026205547059920926) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107381) (lf 747672307484491784) (lf 12685107381) (lf 12685107381)) (node (lf 1827037) (lf 7748542329347709157414) (lf 1827037) (lf 1827037)) (lf 3424633)) (node (node (lf 31337759301653) (lf 8043744286519220420662) (lf 31337759301653) (lf 31337759301653)) (node (lf 118211393151111) (lf 7453232280287582666764) (lf 118211393151111) (lf 118211393151111)) (node (lf 113643749955258445950812216) (lf 884840) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963856087936163868)) (node (node (lf 100067236446375) (lf 88520081571852) (lf 100067236446375) (lf 100067236446375)) (node (lf 5436465169) (lf 945833994321805326) (lf 5436465169) (lf 5436465169)) (lf 3178761) (lf 981883680853491747))) (node (node (node (lf 40134926016521) (lf 6198808653873847435288) (lf 40134926016521) (lf 40134926016521)) (node (lf 11437512784544570728486) (lf 909835985037639750) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564270233) (lf 10067181590) (lf 14564270233) (lf 14564270233)) (lf 3342667)) (node (node (lf 26939175854093) (lf 8855247895680004816936) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819325103) (lf 7748380183268449107976) (lf 12819325103) (lf 12819325103)) (node (lf 194620672196642) (lf 111063962566726) (lf 194620672196642) (lf 194620672196642)) (lf 684626310546522128)) (node (node (lf 6107389983) (lf 8855419050058031251528) (lf 6107389983) (lf 6107389983)) (node (lf 14564270217) (lf 945832894810177548) (lf 14564270217) (lf 14564270217)) (lf 139654890217690) (lf 954849988058570782)) (node (node (lf 101166412513416) (lf 78067741761550) (lf 101166412513416) (lf 101166412513416)) (node (lf 1728595) (lf 945838390622994452) (lf 1728595) (lf 1728595)) (lf 3178773) (lf 1117002666804314179))) (node (node (node (lf 7379454313395251101828) (lf 9371765728147973521432) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3825541145) (lf 141301337882706) (lf 3825541145) (lf 3825541145)) (node (lf 1126021967399051466) (lf 909835981346619428) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3408225)) (node (node (lf 14161207443) (lf 9150666016837537234984) (lf 14161207443) (lf 14161207443)) (node (lf 1548473) (lf 945830696323792904) (lf 1548473) (lf 1548473)) (node (lf 68726792233005) (lf 13288505414) (lf 68726792233005) (lf 68726792233005)) (lf 981863889644052496)) (node (node (lf 2080563215) (lf 9372026971011221946454) (lf 2080563215) (lf 2080563215)) (node (lf 14027432139) (lf 78072305057806) (lf 14027432139) (lf 14027432139)) (lf 2089087) (lf 981877083783626787)) (node (node (lf 26941189316623) (lf 17247272980) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632852) (lf 108858631045140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3408159) (lf 1135023662652096579))) (node (node (node (lf 9887652997286160605194) (lf 9297996768450533867548) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1414197357364871227) (lf 2105460) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 6376054863) (lf 14093533220) (lf 6376054863) (lf 6376054863)) (lf 3260781)) (node (node (lf 1252047979033067543) (lf 9150666019036560490540) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 13758963845) (lf 909804095509004300) (lf 13758963845) (lf 13758963845)) (node (lf 1675407238955171892) (lf 13556940874) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 1080947480969371672)) (node (node (lf 1319069) (lf 891801246032773128) (lf 1319069) (lf 1319069)) (node (lf 114912858300559) (lf 7453232281387094294542) (lf 114912858300559) (lf 114912858300559)) (lf 3162371) (lf 1135001672419213347)) (node (node (lf 3288702993) (lf 82472029421590) (lf 3288702993) (lf 3288702993)) (node (lf 122609976631495) (lf 950292) (lf 122609976631495) (lf 122609976631495)) (lf 3457325) (lf 1135043453861691427)))) (node (node (node (node (lf 11208302727) (lf 9371657637358869921808) (lf 11208302727) (lf 11208302727)) (node (lf 12483739828) (lf 891803996489564198) (lf 12483739828) (lf 12483739828)) (node (lf 5973385241) (lf 7748542320551616135190) (lf 5973385241) (lf 5973385241)) (lf 3547567)) (node (node (lf 9961448981879765196810) (lf 9371783745845017919518) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12685058221) (lf 74773770174472) (lf 12685058221) (lf 12685058221)) (node (lf 1826977) (lf 909818391979180070) (lf 1826977) (lf 1826977)) (lf 3219847)) (node (node (lf 84628054252200188107210772) (lf 7896161328929044070458) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 117661167575174) (lf 747674511742386188) (lf 117661167575174) (lf 117661167575174)) (node (lf 140754200477880) (lf 16509747304) (lf 140754200477880) (lf 140754200477880)) (lf 1134992876326117404)) (node (node (lf 1384489) (lf 945844441829752844) (lf 1384489) (lf 1384489)) (node (lf 5436416017) (lf 78073111052302) (lf 5436416017) (lf 5436416017)) (lf 3178765) (lf 1135006070465789987))) (node (node (node (lf 1188989886728962057) (lf 7895909108658213191704) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12819292327) (lf 108858899480609) (lf 12819292327) (lf 12819292327)) (node (lf 6107586635) (lf 82471157596182) (lf 6107586635) (lf 6107586635)) (lf 3490127)) (node (node (lf 82209907429036952849072140) (lf 7896107275837910876200) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292319) (lf 891787500258377736) (lf 12819292319) (lf 12819292319)) (node (lf 66527500509225) (lf 945864780378947654) (lf 66527500509225) (lf 66527500509225)) (lf 711647908310794256)) (node (node (lf 1270064576834273290) (lf 9298276015816687157320) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 99740291179273090748661770) (lf 9224317869750525509644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139654822838458) (lf 1116979577060089886)) (node (node (lf 12483674284) (lf 891801246435426318) (lf 12483674284) (lf 12483674284)) (node (lf 1522266157846519874) (lf 108856349065236) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3211543) (lf 1080976068271767619))) (node (node (node (lf 1006739467) (lf 9371864807339775852568) (lf 1006739467) (lf 1006739467)) (node (lf 12416639145) (lf 10805411944) (lf 12416639145) (lf 12416639145)) (node (lf 8389369885) (lf 13288128548) (lf 8389369885) (lf 8389369885)) (lf 3539297)) (node (node (lf 46732801155093) (lf 9372062974519473537064) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515697) (lf 135249057988616) (lf 1515697) (lf 1515697)) (node (lf 1974385) (lf 945866979670638666) (lf 1974385) (lf 1974385)) (lf 1143993478645309456)) (node (node (lf 86441664369572614550765582) (lf 9372026973210245202010) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 121509793849485) (lf 7453160223793056235534) (lf 121509793849485) (lf 121509793849485)) (lf 9445881521099733975230) (lf 819749694678155308)) (node (node (lf 1360121175547961358) (lf 111055640731668) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 120960776315090) (lf 111057654333460) (lf 120960776315090) (lf 120960776315090)) (lf 3260709) (lf 1135024762163740739))) (node (node (node (lf 112710479126669) (lf 7896161312436369653788) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564859) (lf 17249026170) (lf 1564859) (lf 1564859)) (node (lf 14967070935) (lf 852004) (lf 14967070935) (lf 14967070935)) (lf 3441009)) (node (node (lf 118208171548823) (lf 9372080991117006307372) (lf 118208171548823) (lf 118208171548823)) (node (lf 14295867525) (lf 675616912335618060) (lf 14295867525) (lf 14295867525)) (node (lf 66528440148023) (lf 1126010965705261130) (lf 66528440148023) (lf 66528440148023)) (lf 711654505380560924)) (node (node (lf 319523) (lf 141296371826696) (lf 319523) (lf 319523)) (node (lf 122609439694991) (lf 891790798524825614) (lf 122609439694991) (lf 122609439694991)) (lf 3252619) (lf 918829986596020270)) (node (node (lf 7583703057) (lf 10805755926) (lf 7583703057) (lf 7583703057)) (node (lf 118211661586583) (lf 909809593067274262) (lf 118211661586583) (lf 118211661586583)) (lf 3440943) (lf 5756068777307456864272))))) (node (node (node (node (node (lf 548875) (lf 8043465042451602014224) (lf 548875) (lf 548875)) (node (lf 11879686313) (lf 111061479538724) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571270) (lf 82471157006358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408183)) (node (node (lf 918820095555379332) (lf 9371927859933582409756) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4094124077) (lf 630578722407284744) (lf 4094124077) (lf 4094124077)) (node (lf 17114587351) (lf 16509747236) (lf 17114587351) (lf 17114587351)) (lf 3277173)) (node (node (lf 7895918115861830975622) (lf 8043744285419708792884) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 47834058006599) (lf 675616917704327180) (lf 47834058006599) (lf 47834058006599)) (node (lf 139654621749462) (lf 1126015363751673938) (lf 139654621749462) (lf 139654621749462)) (lf 810733699330375708)) (node (node (lf 1368103) (lf 1125988426656464904) (lf 1368103) (lf 1368103)) (node (lf 999913480378728590) (lf 909805197034340366) (lf 999913480378728590) (lf 999913480378728590)) (lf 3350935) (lf 1080959575597277230))) (node (node (node (lf 11208417415) (lf 8043618164838932889616) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 91270270517286) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384969) (lf 9076707893861119770646) (lf 14564384969) (lf 14564384969)) (lf 3342663)) (node (node (lf 783713206245908614) (lf 9371873817837565493278) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16980091037) (lf 675614718681071624) (lf 16980091037) (lf 16980091037)) (node (lf 1777873) (lf 11140923430) (lf 1777873) (lf 1777873)) (lf 3391869)) (node (node (lf 7969822190145161576584) (lf 9372026955618059157562) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12101532535098593321030) (lf 108861046964236) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 69827377979483) (lf 137455463252086) (lf 69827377979483) (lf 69827377979483)) (lf 774706000279396382)) (node (node (lf 57727112224777) (lf 10805673996) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448465) (lf 9530408974) (lf 14027448465) (lf 14027448465)) (lf 3211535) (lf 1116992771199516707))) (node (node (node (lf 92919001325701) (lf 6715371531134182948888) (lf 92919001325701) (lf 92919001325701)) (node (lf 1515577) (lf 1126008769299300422) (lf 1515577) (lf 1515577)) (node (lf 138003542139083) (lf 891803990382395428) (lf 138003542139083) (lf 138003542139083)) (lf 3293523)) (node (node (lf 114908697043081) (lf 9371864816135868874792) (lf 114908697043081) (lf 114908697043081)) (node (lf 516145) (lf 909801898767892488) (lf 516145) (lf 516145)) (node (lf 7315742795) (lf 108858899759174) (lf 7315742795) (lf 7315742795)) (lf 783705504496336912)) (node (node (lf 6241361941) (lf 9372062994310682837068) (lf 6241361941) (lf 6241361941)) (node (lf 13826097355) (lf 1107962482066817036) (lf 13826097355) (lf 13826097355)) (lf 114852675792886373586534460) (lf 783718698635870248)) (node (node (lf 59926403915789) (lf 88520216379406) (lf 59926403915789) (lf 59926403915789)) (node (lf 981902380739747986) (lf 7784923156) (lf 981902380739747986) (lf 981902380739747986)) (lf 3522841) (lf 981897974504865827))) (node (node (node (lf 614411) (lf 7379454319987958022172) (lf 614411) (lf 614411)) (node (lf 16711622837) (lf 141303753916520) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 111057922768932) (lf 14832804045) (lf 14832804045)) (lf 3309923)) (node (node (lf 1243039680132513813) (lf 8043618180232095678508) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 2105505) (lf 7748272099076415275020) (lf 2105505) (lf 2105505)) (node (lf 140753663295664) (lf 13556842570) (lf 140753663295664) (lf 140753663295664)) (lf 783709902542848024)) (node (node (lf 8191210140627843072142) (lf 1157502079175065608) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535523139655) (lf 909805195020763150) (lf 44535523139655) (lf 44535523139655)) (lf 1056893) (lf 927836086473351212)) (node (node (lf 12819226767) (lf 10805411860) (lf 12819226767) (lf 12819226767)) (node (lf 65426780905495) (lf 1126010965704917012) (lf 65426780905495) (lf 65426780905495)) (lf 3260711) (lf 1135026961187029059)))) (node (node (node (node (lf 1204359) (lf 6641530507245635469328) (lf 1204359) (lf 1204359)) (node (lf 16174686377) (lf 1318948) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061472918) (lf 91269531746326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3506491)) (node (node (lf 1171471) (lf 7895963155152276619294) (lf 1171471) (lf 1171471)) (node (lf 4094009373) (lf 9076437670186895654920) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 7453376409769309945894) (lf 17114587295) (lf 17114587295)) (lf 3277175)) (node (node (lf 7896026205551422750854) (lf 9371846809433940754486) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 118211393167559) (lf 76973061996556) (lf 118211393167559) (lf 118211393167559)) (node (lf 139654554370230) (lf 14093811794) (lf 139654554370230) (lf 139654554370230)) (lf 927827290380328988)) (node (node (lf 100617059377319) (lf 141296639574028) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465229) (lf 9076707889463073259534) (lf 5436465229) (lf 5436465229)) (lf 3514795) (lf 918833285130903604))) (node (node (node (lf 1122313) (lf 9371864802941729341456) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 1107976778603741222) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 115458787917846) (lf 16711885013) (lf 16711885013)) (lf 3195211)) (node (node (lf 927837191354310790) (lf 9371927861033094037534) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8523341871) (lf 945830694041714696) (lf 8523341871) (lf 8523341871)) (node (lf 1712289) (lf 7748542346939895201862) (lf 1712289) (lf 1712289)) (lf 3383707)) (node (node (lf 6107160605) (lf 8043735289215570313288) (lf 6107160605) (lf 6107160605)) (node (lf 14564270279) (lf 909804098328018956) (lf 14564270279) (lf 14564270279)) (lf 13946297033705294348346) (lf 837756396002107422)) (node (node (lf 828759099802173576) (lf 1107974028415385612) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16174948553) (lf 9224480000436622770190) (lf 16174948553) (lf 16174948553)) (lf 3457297) (lf 954873077803057219))) (node (node (node (lf 110512261243017) (lf 8043537104443686584344) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825639465) (lf 13557309514) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675210) (lf 11140382756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359063)) (node (node (lf 7674638256168252850312) (lf 9150548923247225389096) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564849) (lf 9224281838754483224584) (lf 1564849) (lf 1564849)) (node (lf 68727060930637) (lf 13288439878) (lf 68727060930637) (lf 68727060930637)) (lf 954842291477176336)) (node (node (lf 990895282853224588) (lf 9372026969911710318676) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 51132458688525) (lf 78067741655054) (lf 51132458688525) (lf 51132458688525)) (lf 1153060609606779068) (lf 927833887450095656)) (node (node (lf 12684992653) (lf 1107974028549603342) (lf 12684992653) (lf 12684992653)) (node (lf 1744981) (lf 11140382740) (lf 1744981) (lf 1744981)) (lf 3277083) (lf 1080980466318344259))) (node (node (node (lf 42333143965709) (lf 7896026204447548293148) (lf 42333143965709) (lf 42333143965709)) (node (lf 9150418326558640242840) (lf 10805477484) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832738461) (lf 1126010965704917028) (lf 14832738461) (lf 14832738461)) (lf 3260777)) (node (node (lf 47832447000599) (lf 9150539918246993887276) (lf 47832447000599) (lf 47832447000599)) (node (lf 680003) (lf 639588120685297676) (lf 680003) (lf 680003)) (node (lf 68727329169461) (lf 13556875338) (lf 68727329169461) (lf 68727329169461)) (lf 927825091356811288)) (node (node (lf 270361) (lf 141296371138568) (lf 270361) (lf 270361)) (node (lf 100948774286038799349235726) (lf 78073110495246) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2105597) (lf 1080958476085461027)) (node (node (lf 3288719377) (lf 135250735710228) (lf 3288719377) (lf 3288719377)) (node (lf 119311441748119) (lf 7248609300) (lf 119311441748119) (lf 119311441748119)) (lf 3424553) (lf 1135039055815114819)))) (node (node (node (node (lf 1155205) (lf 9371648630159615164432) (lf 1155205) (lf 1155205)) (node (lf 12550840467) (lf 17247928356) (lf 12550840467) (lf 12550840467)) (node (lf 8120901719) (lf 108861718052886) (lf 8120901719) (lf 8120901719)) (lf 3440961)) (node (node (lf 43432789811215) (lf 9371765731446508404766) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107373) (lf 891787497707831304) (lf 12685107373) (lf 12685107373)) (node (lf 1827033) (lf 909818391173873702) (lf 1827033) (lf 1827033)) (lf 3449251)) (node (node (lf 48929945346069) (lf 9372026953419035902006) (lf 48929945346069) (lf 48929945346069)) (node (lf 117661570236615) (lf 7748380185467472363532) (lf 117661570236615) (lf 117661570236615)) (node (lf 113643749955258445145505848) (lf 7785513064) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981870486713819164)) (node (node (lf 95668787273862) (lf 141296639705100) (lf 95668787273862) (lf 95668787273862)) (node (lf 7583965261) (lf 115458251046926) (lf 7583965261) (lf 7583965261)) (lf 3211529) (lf 1080962874132160564))) (node (node (node (lf 40134926082057) (lf 6346382606463792283672) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639143) (lf 945864784204152902) (lf 12416639143) (lf 12416639143)) (node (lf 16711884953) (lf 82471157563414) (lf 16711884953) (lf 16711884953)) (lf 3440973)) (node (node (lf 26939175854089) (lf 7896026211044618059816) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819325087) (lf 91268592222216) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642313) (lf 909835984165224518) (lf 66528037642313) (lf 66528037642313)) (lf 684626312694005776)) (node (node (lf 1270046982769180682) (lf 9150566955237920948296) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 972891882211819656) (lf 115458116829196) (lf 972891882211819656) (lf 972891882211819656)) (lf 139654890217658) (lf 963857187447529502)) (node (node (lf 828759099802173576) (lf 88520215789582) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12470404365078758056002) (lf 82470620020756) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 3277077) (lf 1135017065582231619))) (node (node (node (lf 7379454317793297612932) (lf 8043618169236979400728) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120639529) (lf 17248698450) (lf 8120639529) (lf 8120639529)) (node (lf 1126020867820241098) (lf 945864778902454308) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3440993)) (node (node (lf 1728659) (lf 9298239969427482083368) (lf 1728659) (lf 1728659)) (node (lf 1548465) (lf 9224317867551502254088) (lf 1548465) (lf 1548465)) (node (lf 13429788193594314407980) (lf 135253218738246) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 1080943082922860560)) (node (node (lf 4228112407) (lf 9298276023513268551766) (lf 4228112407) (lf 4228112407)) (node (lf 114912724082829) (lf 78072573493262) (lf 114912724082829) (lf 114912724082829)) (lf 14093889002893308837950) (lf 1080956277062393896)) (node (node (lf 34637770711055) (lf 91270269943828) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308438262711230484) (lf 108858899480596) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3178789) (lf 1144030862041055267))) (node (node (node (lf 9887797112474236461066) (lf 9371783744745506291740) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1548475) (lf 16510099574) (lf 1548475) (lf 1548475)) (node (lf 8523604047) (lf 1108000964973576228) (lf 8523604047) (lf 8523604047)) (lf 3309933)) (node (node (lf 1252047979033116695) (lf 9298239971626505338924) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1745097) (lf 945832893064839180) (lf 1745097) (lf 1745097)) (node (lf 2023543) (lf 135253487173706) (lf 2023543) (lf 2023543)) (lf 1116976278525206552)) (node (node (lf 1319065) (lf 909815644542287880) (lf 1319065) (lf 1319065)) (node (lf 114912858267791) (lf 91268994875406) (lf 114912858267791) (lf 114912858267791)) (lf 3195139) (lf 1135001672419401772)) (node (node (lf 7583703085) (lf 141297310793750) (lf 7583703085) (lf 7583703085)) (node (lf 135804653068499) (lf 16778215444) (lf 135804653068499) (lf 135804653068499)) (lf 3506477) (lf 1135043453861691459)))) (node (node (node (node (lf 13355786375) (lf 7379454313390888255504) (lf 13355786375) (lf 13355786375)) (node (lf 12215287954) (lf 909818394999078950) (lf 12215287954) (lf 12215287954)) (node (lf 8120901705) (lf 909809595080851478) (lf 8120901705) (lf 8120901705)) (lf 3162439)) (node (node (lf 9961593105864873598986) (lf 7600959365160463040542) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685058205) (lf 675614713312362504) (lf 12685058205) (lf 12685058205)) (node (lf 1810649) (lf 9076707902657212792870) (lf 1810649) (lf 1810649)) (lf 3244411)) (node (node (lf 84628054252200188107210760) (lf 8855419042361449857082) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 117661570228358) (lf 7453376395475658784780) (lf 117661570228358) (lf 117661570228358)) (node (lf 1153058410315055288) (lf 16778215528) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 1134992876326379548)) (node (node (lf 22542605918217) (lf 1157540562351046668) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965201) (lf 9530343438) (lf 7583965201) (lf 7583965201)) (lf 3244301) (lf 1135006070465912884))) (node (node (node (lf 92918464454791) (lf 6198817661073102192664) (lf 92918464454791) (lf 92918464454791)) (node (lf 12282290327) (lf 108862456561734) (lf 12282290327) (lf 12282290327)) (node (lf 8255135827) (lf 1107967979624955926) (lf 8255135827) (lf 8255135827)) (lf 3162451)) (node (node (lf 82209907429036952849072136) (lf 8043681228427855724584) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 17114325175) (lf 108860778528776) (lf 17114325175) (lf 17114325175)) (node (lf 1621361844068098088) (lf 945864780647383110) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 711647910458277904)) (node (node (lf 1270064576834289674) (lf 9372062992111659581512) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 99740291233316286277107722) (lf 76973062553612) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 68727732084845) (lf 1134993975837745182)) (node (node (lf 1425580) (lf 909815644944941070) (lf 1425580) (lf 1425580)) (node (lf 120410953392339) (lf 111055640756244) (lf 120410953392339) (lf 120410953392339)) (lf 3277079) (lf 1117004865827602499))) (node (node (node (lf 106507) (lf 8043744270026546003992) (lf 106507) (lf 106507)) (node (lf 12416639129) (lf 17247862888) (lf 12416639129) (lf 12416639129)) (node (lf 14832853205) (lf 108859436351524) (lf 14832853205) (lf 14832853205)) (lf 3162467)) (node (node (lf 46732801187861) (lf 7822230229749414133804) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515681) (lf 137448081276936) (lf 1515681) (lf 1515681)) (node (lf 13577380161132188794928) (lf 115462277578826) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 702645109250031640)) (node (node (lf 855771900802154638) (lf 9298276037806919712880) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14027432077) (lf 675618016679084046) (lf 14027432077) (lf 14027432077)) (lf 1153061709118423230) (lf 900814488306475052)) (node (node (lf 11879702695) (lf 111059332055060) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 111057922768916) (lf 1761367) (lf 1761367)) (lf 3309861) (lf 1144031961552699427))) (node (node (node (lf 112711552868493) (lf 8043744272225569259548) (lf 112711552868493) (lf 112711552868493)) (node (lf 16845889723) (lf 1126035157578367094) (lf 16845889723) (lf 16845889723)) (node (lf 14967070927) (lf 7785480228) (lf 14967070927) (lf 14967070927)) (lf 3457393)) (node (node (lf 118209782161559) (lf 7600959373956556062766) (lf 118209782161559) (lf 118209782161559)) (node (lf 1679493) (lf 7453160222693544607756) (lf 1679493) (lf 1679493)) (node (lf 69826975031351) (lf 9224480033421971603530) (lf 69826975031351) (lf 69826975031351)) (lf 711654507528044572)) (node (node (lf 10773132750418941878306) (lf 88519813726216) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 122609439662223) (lf 891790798793261070) (lf 122609439662223) (lf 122609439662223)) (lf 3260675) (lf 927837185984806947)) (node (node (lf 11879702701) (lf 17248206870) (lf 11879702701) (lf 11879702701)) (node (lf 135804116164759) (lf 945838390623109142) (lf 135804116164759) (lf 135804116164759)) (lf 3457327) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 141841429446666) (lf 5829873768000938803216) (lf 141841429446666) (lf 141841429446666)) (node (lf 11879686289) (lf 10805379108) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 1107967979624366102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424567)) (node (node (lf 918828891648401540) (lf 9372026939125384740892) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8389107771) (lf 9224002615577585745928) (lf 8389107771) (lf 8389107771)) (node (lf 14967038111) (lf 16778215460) (lf 14967038111) (lf 14967038111)) (lf 3309941)) (node (node (lf 7896026205551489900690) (lf 9150548929844295155764) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1468216364308684866) (lf 9076473701182937939980) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 139654621749430) (lf 14093746258) (lf 139654621749430) (lf 139654621749430)) (lf 837755297094647836)) (node (node (lf 1324083581899038754) (lf 725157614727577612) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 999913480378695822) (lf 909805197302775822) (lf 999913480378695822) (lf 999913480378695822)) (lf 3416479) (lf 1116988373153112110))) (node (node (node (lf 13355901063) (lf 7527172381168909221904) (lf 13355901063) (lf 13355901063)) (node (lf 11363464596172608667668) (lf 11141390374) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16711885015) (lf 9224281846451064619030) (lf 16711885015) (lf 16711885015)) (lf 3424585)) (node (node (lf 927828394321764486) (lf 7896161313535881281566) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228341791) (lf 9076473698983914684424) (lf 4228341791) (lf 4228341791)) (node (lf 2105561) (lf 11140956198) (lf 2105561) (lf 2105561)) (lf 3416479)) (node (node (lf 972878685320454280) (lf 9371864833728054919240) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12101460473106039095304) (lf 7748542315054057996300) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 69827377979451) (lf 783713199668355102)) (node (node (lf 89462576903014139050622984) (lf 17248124940) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14027432137) (lf 135249460641806) (lf 14027432137) (lf 14027432137)) (lf 3244303) (lf 1135007169977434147))) (node (node (node (lf 110511187370117) (lf 6862945483724127797272) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825655849) (lf 945866983227408458) (lf 3825655849) (lf 3825655849)) (node (lf 122610245066955) (lf 909818389160312868) (lf 122610245066955) (lf 122610245066955)) (lf 3342675)) (node (node (lf 6493974569610265067656) (lf 8855364989270316662824) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 96718788214909369626001440) (lf 111059801817096) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8255266891) (lf 13288407110) (lf 8255266891) (lf 8255266891)) (lf 810727102260609040)) (node (node (lf 103364831715468) (lf 9372081008709192351820) (lf 103364831715468) (lf 103364831715468)) (node (lf 14631403723) (lf 137448349712396) (lf 14631403723) (lf 14631403723)) (lf 139105067049149) (lf 900812289283219496)) (node (node (lf 11068316686594672459788) (lf 10805690382) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 117661972979858) (lf 137447141048340) (lf 117661972979858) (lf 117661972979858)) (lf 3162395) (lf 1135020364117164099))) (node (node (node (lf 1155085) (lf 9297915703657241051164) (lf 1155085) (lf 1155085)) (node (lf 12416524441) (lf 137449758998632) (lf 12416524441) (lf 12416524441)) (node (lf 16980353237) (lf 13556596772) (lf 16980353237) (lf 16980353237)) (lf 3342691)) (node (node (lf 1237015) (lf 7527172396562072010796) (lf 1237015) (lf 1237015)) (node (lf 9445588753034933305504) (lf 639588119879991308) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68727597867093) (lf 111058459885642) (lf 68727597867093) (lf 68727597867093)) (lf 810731500307120152)) (node (node (lf 1318945) (lf 725157614459142152) (lf 1318945) (lf 1318945)) (node (lf 44535523106831) (lf 945833992576598030) (lf 44535523106831) (lf 44535523106831)) (lf 1056889) (lf 954857684640227372)) (node (node (lf 855780697969049742) (lf 1318932) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 103366625961301253300994070) (lf 115455700910100) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3309863) (lf 1144034160575987747)))) (node (node (node (node (lf 9798992004) (lf 7379400270195359711248) (lf 9798992004) (lf 9798992004)) (node (lf 16174686353) (lf 1056804) (lf 16174686353) (lf 16174686353)) (node (lf 9076798001593970114710) (lf 7453376400973216923670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935)) (node (node (lf 17043571204107) (lf 7379481342685233922078) (lf 17043571204107) (lf 17043571204107)) (node (lf 8389107757) (lf 675614712372822024) (lf 8389107757) (lf 8389107757)) (node (lf 778329) (lf 7748524314949199642662) (lf 778329) (lf 778329)) (lf 3342711)) (node (node (lf 1253401) (lf 9371864823832450269238) (lf 1253401) (lf 1253401)) (node (lf 113812943986823) (lf 9395535884) (lf 113812943986823) (lf 113812943986823)) (node (lf 2039929) (lf 135254024044626) (lf 2039929) (lf 2039929)) (lf 954848888546943004)) (node (node (lf 100617059360903) (lf 725162012774154252) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465225) (lf 9224281842053018107918) (lf 5436465225) (lf 5436465225)) (lf 3547567) (lf 954862082686738484))) (node (node (node (lf 22541666230281) (lf 8043744265628499492880) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633159703) (lf 909835981346619425) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368537) (lf 945838392905187350) (lf 14564368537) (lf 14564368537)) (lf 3244363)) (node (node (lf 1187857) (lf 9372026940224896368670) (lf 1187857) (lf 1187857)) (node (lf 8523341855) (lf 74774038741000) (lf 8523341855) (lf 8523341855)) (node (lf 9445732885817342951584) (lf 909835983359918150) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473791)) (node (node (lf 6107144203) (lf 8855401035659521736776) (lf 6107144203) (lf 6107144203)) (node (lf 13490512009) (lf 9076707888363561631756) (lf 13490512009) (lf 13490512009)) (lf 13946306040904549089338) (lf 900806791724818462)) (node (node (lf 101166882300070) (lf 1125988426924900364) (lf 101166882300070) (lf 101166882300070)) (node (lf 14027399313) (lf 82465788182548) (lf 14027399313) (lf 14027399313)) (lf 3490065) (lf 981894675969933347))) (node (node (node (lf 6198790635083801870468) (lf 6641602569237720039448) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3825639449) (lf 17248632906) (lf 3825639449) (lf 3825639449)) (node (lf 999920078253867210) (lf 91267250044964) (lf 999920078253867210) (lf 999920078253867210)) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 8855419032465845207080) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564833) (lf 945830695518486536) (lf 1564833) (lf 1564833)) (node (lf 68727060930605) (lf 108859436662854) (lf 68727060930605) (lf 68727060930605)) (lf 954842291477438480)) (node (node (lf 990895282853224588) (lf 9150566962934502342742) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 59928551710733) (lf 891790796242714638) (lf 59928551710733) (lf 59928551710733)) (lf 1153060609606779068) (lf 954855485616971816)) (node (node (lf 103365905588364) (lf 1125988427059118094) (lf 103365905588364) (lf 103365905588364)) (node (lf 64327672045651) (lf 909835981346619412) (lf 64327672045651) (lf 64327672045651)) (lf 3293467) (lf 1117009263874179139))) (node (node (node (lf 42334217707533) (lf 9371765730346996776988) (lf 42334217707533) (lf 42334217707533)) (node (lf 1531963) (lf 17247928428) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 115455700910116) (lf 16980353181) (lf 16980353181)) (lf 3309929)) (node (node (lf 47832447049751) (lf 9298113870836938735660) (lf 47832447049751) (lf 47832447049751)) (node (lf 14295867593) (lf 675616911396077580) (lf 14295867593) (lf 14295867593)) (node (lf 1675407239156768820) (lf 111058459918410) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 963853888912646168)) (node (node (lf 270353) (lf 88519813136392) (lf 270353) (lf 270353)) (node (lf 12322848423588720590862) (lf 1107963581577854990) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 2105593) (lf 1080958476085649452)) (node (node (lf 7583703087) (lf 137449758998548) (lf 7583703087) (lf 7583703087)) (node (lf 135804250415303) (lf 851988) (lf 135804250415303) (lf 135804250415303)) (lf 3457321) (lf 1144046255204073507)))) (node (node (node (node (lf 9597689991) (lf 7379409277394614468624) (lf 9597689991) (lf 9597689991)) (node (lf 12550856851) (lf 137449758998564) (lf 12550856851) (lf 12550856851)) (node (lf 5973401625) (lf 891795197376643094) (lf 5973401625) (lf 5973401625)) (lf 3473729)) (node (node (lf 43433863553039) (lf 8043618172535514284062) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107357) (lf 909801896485748744) (lf 12685107357) (lf 12685107357)) (node (lf 1827025) (lf 909818391442309158) (lf 1827025) (lf 1827025)) (lf 3473785)) (node (node (lf 31337759285257) (lf 9372062982216054931510) (lf 31337759285257) (lf 31337759285257)) (node (lf 963883583378350214) (lf 747674511205515276) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 113643749955257345633878072) (lf 137447141638248) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1080949679992627228)) (node (node (lf 100066833784966) (lf 747686058225090572) (lf 100066833784966) (lf 100066833784966)) (node (lf 5436448785) (lf 78072574181390) (lf 5436448785) (lf 5436448785)) (lf 3293449) (lf 1116991671687872547))) (node (node (node (lf 1188972293469110281) (lf 6641530511643681980440) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12416639127) (lf 108862456528966) (lf 12416639127) (lf 12416639127)) (node (lf 1794139) (lf 1107967979624923158) (lf 1794139) (lf 1794139)) (lf 3359055)) (node (node (lf 26939175837705) (lf 9371765736944066543656) (lf 26939175837705) (lf 26939175837705)) (node (lf 17114325179) (lf 7453376393276635529224) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642281) (lf 9076707920249398837318) (lf 66528037642281) (lf 66528037642281)) (lf 702640709056036880)) (node (node (lf 1270064574955225098) (lf 9298239987019668127816) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 1663051) (lf 945832895347048460) (lf 1663051) (lf 1663051)) (lf 1144052860663316666) (lf 981871586225446942)) (node (node (lf 101166882300040) (lf 78073982910478) (lf 101166882300040) (lf 101166882300040)) (node (lf 1522263958689046594) (lf 10066509844) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3293461) (lf 981896874993221667))) (node (node (node (lf 7379454317793767399558) (lf 7600959361861928157208) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8120639513) (lf 1108000967859552338) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967331868874) (lf 108858631045156) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3473761)) (node (node (lf 29139004497941) (lf 9372026945722454507560) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548449) (lf 9127657480) (lf 1548449) (lf 1548449)) (node (lf 13429734148749316948012) (lf 137452242026566) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 1116971880478695440)) (node (node (lf 6375596055) (lf 9372062999808240975958) (lf 6375596055) (lf 6375596055)) (node (lf 14832738507) (lf 9529622542) (lf 14832738507) (lf 14832738507)) (lf 1153061709118619870) (lf 1116985074618228776)) (node (node (lf 11142112670088899641358) (lf 141298384551956) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14564368595) (lf 13288128532) (lf 14564368595) (lf 14564368595)) (lf 3195173) (lf 981902372551442467))) (node (node (node (lf 9887797121271134789642) (lf 7527172387765978988572) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16845873339) (lf 17248993398) (lf 16845873339) (lf 16845873339)) (node (lf 6375989279) (lf 1126015363751493668) (lf 6375989279) (lf 6375989279)) (lf 3285391)) (node (node (lf 100615582834835) (lf 9372026947921477763116) (lf 100615582834835) (lf 100615582834835)) (node (lf 1646725) (lf 76972793430028) (lf 1646725) (lf 1646725)) (node (lf 69827109511255) (lf 137452510462026) (lf 69827109511255) (lf 69827109511255)) (lf 1134990677302861848)) (node (node (lf 1319057) (lf 945844441561317384) (lf 1319057) (lf 1319057)) (node (lf 122609439695047) (lf 7453376396575170412558) (lf 122609439695047) (lf 122609439695047)) (lf 3219847) (lf 810743594935025710)) (node (node (lf 3288670225) (lf 945844442500841494) (lf 3288670225) (lf 3288670225)) (node (lf 122609976631447) (lf 747680004066017302) (lf 122609976631447) (lf 122609976631447)) (lf 3359023) (lf 1144050653250650147)))) (node (node (node (node (lf 10134610055) (lf 7379472327789397770256) (lf 10134610055) (lf 10134610055)) (node (lf 12483723410) (lf 945847192018108454) (lf 12483723410) (lf 12483723410)) (node (lf 5973286937) (lf 909809595349286934) (lf 5973286937) (lf 5973286937)) (lf 3211591)) (node (node (lf 113809185431687) (lf 9371864810638310735902) (lf 113809185431687) (lf 113809185431687)) (node (lf 16980091061) (lf 7453160220494521352200) (lf 16980091061) (lf 16980091061)) (node (lf 1810641) (lf 9224281855247157641254) (lf 1810641) (lf 1810641)) (lf 3277179)) (node (node (lf 84628054252200188107194376) (lf 9150566947541339553850) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1646665) (lf 7748524300655548481548) (lf 1646665) (lf 1646665)) (node (lf 1153058410315055288) (lf 16509747308) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 1144000075715076124)) (node (node (lf 57727112241189) (lf 88520082128908) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448525) (lf 78073111085070) (lf 14027448525) (lf 14027448525)) (lf 3260685) (lf 1144013269854748707))) (node (node (node (lf 110510650499207) (lf 7379409281792660979736) (lf 110510650499207) (lf 110510650499207)) (node (lf 16577388711) (lf 13288874054) (lf 16577388711) (lf 16577388711)) (node (lf 8255135819) (lf 10067279894) (lf 8255135819) (lf 8255135819)) (lf 3195219)) (node (node (lf 82209907429036952849055752) (lf 9150485872852442087464) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819226783) (lf 891787500795248648) (lf 12819226783) (lf 12819226783)) (node (lf 1621357445551554600) (lf 115462009143366) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 756683906732064784)) (node (node (lf 1286173) (lf 9150666036628746534988) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 76973599424524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 68727732084829) (lf 1134993975838007326)) (node (node (lf 1523884) (lf 945844441963970574) (lf 1523884) (lf 1523884)) (node (lf 118211795902611) (lf 6979616788) (lf 118211795902611) (lf 118211795902611)) (lf 3326231) (lf 1135019264605519907))) (node (node (node (lf 5033271307) (lf 9372026936926361485336) (lf 5033271307) (lf 5033271307)) (node (lf 16711622839) (lf 2105448) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 1126008766681628708) (lf 14832853197) (lf 14832853197)) (lf 3195235)) (node (node (lf 1243022086335823893) (lf 9150395803058917769260) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 2105529) (lf 1125974681821544456) (lf 2105529) (lf 2105529)) (node (lf 111225898279994892218925104) (lf 945866980207509578) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 711652306357305368)) (node (node (lf 999887088878010510) (lf 9372063014101892137072) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14832738445) (lf 675618017215954958) (lf 14832738445) (lf 14832738445)) (lf 1153061708849987774) (lf 918828887084204067)) (node (node (lf 11879702671) (lf 115459526115348) (lf 11879702671) (lf 11879702671)) (node (lf 65426781003847) (lf 13556596756) (lf 65426781003847) (lf 65426781003847)) (lf 3326245) (lf 1080983764853276707))) (node (node (node (lf 112711552835717) (lf 9298122869240100470812) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056379) (lf 6124949611188743929864) (lf 2056379) (lf 2056379)) (node (lf 17114587355) (lf 884772) (lf 17114587355) (lf 17114587355)) (lf 3482023)) (node (node (lf 118209782210711) (lf 9371765743541136310324) (lf 118209782210711) (lf 118209782210711)) (node (lf 1745029) (lf 7748308127873434304524) (lf 1745029) (lf 1745029)) (node (lf 1684412239320891446) (lf 115455969525842) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 756690503801831452)) (node (node (lf 1315075283132653602) (lf 10805641224) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 999913480378728646) (lf 108861181181966) (lf 999913480378728646) (lf 999913480378728646)) (lf 3293443) (lf 963865983540641827)) (node (node (lf 11879702697) (lf 1107974029086474262) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068487) (lf 82470351699990) (lf 135804653068487) (lf 135804653068487)) (lf 3506479) (lf 6862873421732043227152))))) (node (node (node (node (node (lf 1106053) (lf 6198808649475800924176) (lf 1106053) (lf 1106053)) (node (lf 16174686381) (lf 17247830052) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571222) (lf 1125982378402283542) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3473719)) (node (node (lf 918828892453707908) (lf 6715371534432717832222) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4094074925) (lf 639585916293333000) (lf 4094074925) (lf 4094074925)) (node (lf 17114587343) (lf 137447141703716) (lf 17114587343) (lf 17114587343)) (lf 3342709)) (node (node (lf 7896026202252887867526) (lf 9298140896832749518900) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1468220762355195970) (lf 747674506507878412) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1144050661371592886) (lf 115456506429522) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 900805692213452828)) (node (node (lf 1324087979945549858) (lf 1157503178955145228) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 999912930287337614) (lf 111060204470286) (lf 999912930287337614) (lf 999912930287337614)) (lf 3449251) (lf 1135002771931029550))) (node (node (node (lf 13356032135) (lf 7600959357463881646096) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950966136868) (lf 17248337958) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564384921) (lf 945838392099880982) (lf 14564384921) (lf 14564384921)) (lf 3457353)) (node (node (lf 927837190414786694) (lf 8043744273325080887326) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4228309023) (lf 747672307484622856) (lf 4228309023) (lf 4228309023)) (node (lf 1777825) (lf 11141021734) (lf 1777825) (lf 1777825)) (lf 3441021)) (node (node (lf 2080612363) (lf 8855365006862502707272) (lf 2080612363) (lf 2080612363)) (node (lf 99135754527527676485877768) (lf 909804097522712588) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69827243499579) (lf 783713201077731358)) (node (node (lf 89464347826477860678582308) (lf 88520082227212) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 16174948557) (lf 137448483930126) (lf 16174948557) (lf 16174948557)) (lf 3293455) (lf 954865381221548067))) (node (node (node (lf 110512261111941) (lf 7379454317788934766616) (lf 110512261111941) (lf 110512261111941)) (node (lf 3825655833) (lf 1157540566511796298) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356819) (lf 945847186716147748) (lf 138003676356819) (lf 138003676356819)) (lf 3391829)) (node (node (lf 7674566190327676371080) (lf 9150512894450206359592) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1564861) (lf 909801899304763400) (lf 1564861) (lf 1564861)) (node (lf 62129722712109) (lf 108859436630086) (lf 62129722712109) (lf 62129722712109)) (lf 918813493921603600)) (node (node (lf 120957017759884) (lf 9150666037728258162766) (lf 120957017759884) (lf 120957017759884)) (node (lf 14631420107) (lf 9224479999337111142412) (lf 14631420107) (lf 14631420107)) (lf 140754468946140) (lf 918826688061136936)) (node (node (lf 11068532865974057410596) (lf 17248141326) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 119860996235410) (lf 909818389160312852) (lf 119860996235410) (lf 119860996235410)) (lf 3195163) (lf 1144027563506122787))) (node (node (node (lf 15944059559947) (lf 6641602571436743295004) (lf 15944059559947) (lf 15944059559947)) (node (lf 16711622825) (lf 141304022384744) (lf 16711622825) (lf 16711622825)) (node (lf 14832803997) (lf 111058459639844) (lf 14832803997) (lf 14832803997)) (lf 3178857)) (node (node (lf 30238650343447) (lf 9150503889449974857772) (lf 30238650343447) (lf 30238650343447)) (node (lf 581699) (lf 639588120148426764) (lf 581699) (lf 581699)) (node (lf 68727597867061) (lf 1107996566927245386) (lf 68727597867061) (lf 68727597867061)) (lf 900803493190197272)) (node (node (lf 270367) (lf 1157503178686709768) (lf 270367) (lf 270367)) (node (lf 43435743043599) (lf 78072573624334) (lf 43435743043599) (lf 43435743043599)) (lf 1056881) (lf 963864884028997667)) (node (node (lf 1450033) (lf 2105364) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 115455969345556) (lf 119311441748167) (lf 119311441748167)) (lf 3326247) (lf 1117024657037197379)))) (node (node (node (node (lf 9463472261) (lf 7600761199080276983824) (lf 9463472261) (lf 9463472261)) (node (lf 12550856885) (lf 2105380) (lf 12550856885) (lf 12550856885)) (node (lf 1777753) (lf 7748524306153106620438) (lf 1777753) (lf 1777753)) (lf 3375425)) (node (node (lf 43431850270731) (lf 9297969747952281223198) (lf 43431850270731) (lf 43431850270731)) (node (lf 8389107741) (lf 74769206771720) (lf 8389107741) (lf 8389107741)) (node (lf 106390194915959185433296928) (lf 108862791794726) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408249)) (node (node (lf 13745439023113) (lf 9371900852629469298742) (lf 13745439023113) (lf 13745439023113)) (node (lf 118210990497927) (lf 76973598867468) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528440393833) (lf 137453047332946) (lf 66528440393833) (lf 66528440393833)) (lf 963856087935901724)) (node (node (lf 819750800968704134) (lf 1157507577001721868) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7583965263) (lf 945833994053369870) (lf 7583965263) (lf 7583965263)) (lf 3383707) (lf 963869282075574307))) (node (node (node (lf 40133852274697) (lf 9372026932528314974224) (lf 40133852274697) (lf 40133852274697)) (node (lf 11437260579666835849238) (lf 909835987185123398) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16711885001) (lf 9224317875248083648534) (lf 16711885001) (lf 16711885001)) (lf 3260747)) (node (node (lf 9346855575561) (lf 9297933724652820332584) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819325111) (lf 9127100424) (lf 12819325111) (lf 12819325111)) (node (lf 876611) (lf 909835983628353606) (lf 876611) (lf 876611)) (lf 3539327)) (node (node (lf 6107389981) (lf 9150548940839411433544) (lf 6107389981) (lf 6107389981)) (node (lf 14027399305) (lf 945832894541742092) (lf 14027399305) (lf 14027399305)) (lf 140204578660539) (lf 927828389891694622)) (node (node (lf 96768366002312) (lf 88520215658510) (lf 96768366002312) (lf 96768366002312)) (node (lf 16174948497) (lf 909809593067159572) (lf 16174948497) (lf 16174948497)) (lf 3522833) (lf 1080973869248479299))) (node (node (node (lf 7379382255801213173892) (lf 7527046284777389129752) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8120639541) (lf 1126010968322555978) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967399051474) (lf 1125991174495322148) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3375457)) (node (node (lf 1237139) (lf 9150566937645734903848) (lf 1237139) (lf 1237139)) (node (lf 2105535) (lf 115457848393736) (lf 2105535) (lf 2105535)) (node (lf 62129722466349) (lf 1126008766681940038) (lf 62129722466349) (lf 62129722466349)) (lf 963849490866135056)) (node (node (lf 1302559) (lf 9150666042126304673878) (lf 1302559) (lf 1302559)) (node (lf 12249052440094493458444) (lf 909805195020632078) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 140754468700348) (lf 963862685005709347)) (node (node (lf 1433647) (lf 10804822036) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 945864778902454292) (lf 64327135158293) (lf 64327135158293)) (lf 3359007) (lf 1135023662652096547))) (node (node (node (lf 42334217805837) (lf 8043618171436002656284) (lf 42334217805837) (lf 42334217805837)) (node (lf 8254906427) (lf 137449758998636) (lf 8254906427) (lf 8254906427)) (node (lf 1826911) (lf 115455969345572) (lf 1826911) (lf 1826911)) (lf 3244397)) (node (node (lf 1252047977422454807) (lf 9298140892434703007788) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1679561) (lf 76968230027276) (lf 1679561) (lf 1679561)) (node (lf 1675405039931916340) (lf 1107996566927278154) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 981868287690563608)) (node (node (lf 1319071) (lf 747686057956655112) (lf 1319071) (lf 1319071)) (node (lf 114912858300615) (lf 1125977980355772430) (lf 114912858300615) (lf 114912858300615)) (lf 2105585) (lf 1116987273641484332)) (node (node (lf 3288703017) (lf 88520752660502) (lf 3288703017) (lf 3288703017)) (node (lf 119311441649815) (lf 884756) (lf 119311441649815) (lf 119311441649815)) (lf 3391789) (lf 1144046255204073539)))) (node (node (node (node (lf 10134560903) (lf 7895918111459421437968) (lf 10134560903) (lf 10134560903)) (node (lf 102266796671122) (lf 141304022384676) (lf 102266796671122) (lf 102266796671122)) (node (lf 8120901717) (lf 9076689879462610255894) (lf 8120901717) (lf 8120901717)) (lf 3522881)) (node (node (lf 43433863667727) (lf 9297996769550045495326) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091067) (lf 945830694041583624) (lf 16980091067) (lf 16980091067)) (node (lf 2105567) (lf 111061815083046) (lf 2105567) (lf 2105567)) (lf 3187075)) (node (node (lf 48929945329673) (lf 9372080996614564446262) (lf 48929945329673) (lf 48929945329673)) (node (lf 113263121064070) (lf 91268860657676) (lf 113263121064070) (lf 113263121064070)) (node (lf 140754200477912) (lf 950376) (lf 140754200477912) (lf 140754200477912)) (lf 1116978477548462108)) (node (node (lf 100067236438150) (lf 891801246301208588) (lf 100067236438150) (lf 100067236438150)) (node (lf 7583965257) (lf 9530310670) (lf 7583965257) (lf 7583965257)) (lf 3326217) (lf 1116991671687995444))) (node (node (node (lf 1188989886728896521) (lf 7526974227183351070744) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 101717107859607) (lf 141300532576326) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694859) (lf 10067214358) (lf 67626072694859) (lf 67626072694859)) (lf 3457359)) (node (node (lf 82208726765350394861289480) (lf 7600959370658021179432) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12819292335) (lf 7748524298456525225992) (lf 12819292335) (lf 12819292335)) (node (lf 62129453998121) (lf 9224281872839343685702) (lf 62129453998121) (lf 62129453998121)) (lf 702640711203520528)) (node (node (lf 10404369013426501156874) (lf 9372026963314640552008) (lf 10404369013426501156874) (lf 10404369013426501156874)) (node (lf 50033081278475) (lf 9076743917160580661260) (lf 50033081278475) (lf 50033081278475)) (lf 138555311210682) (lf 1116979577059827742)) (node (node (lf 12550791341) (lf 747686058359308302) (lf 12550791341) (lf 12550791341)) (node (lf 1522266157712302146) (lf 91262015537172) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3326229) (lf 1080976068271767587))) (node (node (node (lf 7379454317793767399556) (lf 7896107267041817853976) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416639157) (lf 1126015366369067090) (lf 12416639157) (lf 12416639157)) (node (lf 6241869901) (lf 108858899480612) (lf 6241869901) (lf 6241869901)) (lf 3514795)) (node (node (lf 46731190542357) (lf 9298275998224501112872) (lf 46731190542357) (lf 46731190542357)) (node (lf 2105533) (lf 9127690248) (lf 2105533) (lf 2105533)) (node (lf 13429788191944845393964) (lf 945866979402203210) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 1134986279256612880)) (node (node (lf 52231030431767) (lf 9150666044325327929434) (lf 52231030431767) (lf 52231030431767)) (node (lf 13758980237) (lf 675618011847245838) (lf 13758980237) (lf 13758980237)) (lf 1153061709118619838) (lf 1134999473396146216)) (node (node (lf 1360121175547961382) (lf 108862456250388) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14832804051) (lf 945866977925742612) (lf 14832804051) (lf 14832804051)) (lf 3227941) (lf 1117010363385823267))) (node (node (node (lf 95118293082253) (lf 9371864809538799108124) (lf 95118293082253) (lf 95118293082253)) (node (lf 16845873339) (lf 16778535034) (lf 16845873339) (lf 16845873339)) (node (lf 8523603999) (lf 7248609316) (lf 8523603999) (lf 8523603999)) (lf 3375473)) (node (node (lf 118207768879251) (lf 9298276000423524368428) (lf 118207768879251) (lf 118207768879251)) (node (lf 1745101) (lf 9395404812) (lf 1745101) (lf 1745101)) (node (lf 69827109511223) (lf 1107996566927343690) (lf 69827109511223) (lf 69827109511223)) (lf 1134990677303123992)) (node (node (lf 303139) (lf 88519813693448) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 7748524301755060109326) (lf 113813078204559) (lf 113813078204559)) (lf 3227907) (lf 900815587818102830)) (node (node (lf 7583703081) (lf 141297311350806) (lf 7583703081) (lf 7583703081)) (node (lf 135804116164807) (lf 891795194289356822) (lf 135804116164807) (lf 135804116164807)) (lf 3408175) (lf 1144052852273938467)))) (node (node (node (node (lf 11208351879) (lf 7379481334988652527632) (lf 11208351879) (lf 11208351879)) (node (lf 12483739794) (lf 91270270484518) (lf 12483739794) (lf 12483739794)) (node (lf 8120901657) (lf 111060741341206) (lf 8120901657) (lf 8120901657)) (lf 3260743)) (node (node (lf 113811198713999) (lf 7896134291938117009438) (lf 113811198713999) (lf 113811198713999)) (node (lf 12684992669) (lf 7748308125674411048968) (lf 12684992669) (lf 12684992669)) (node (lf 2105565) (lf 945847188461338662) (lf 2105565) (lf 2105565)) (lf 3309947)) (node (node (lf 972865490711134344) (lf 9298140900131284402234) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 57730333745223) (lf 891789699013197836) (lf 57730333745223) (lf 57730333745223)) (node (lf 140754200232120) (lf 16778215532) (lf 140754200232120) (lf 140754200232120)) (lf 1144000075715338268)) (node (node (lf 31338833174537) (lf 88520082161676) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448521) (lf 1107963581578444814) (lf 14027448521) (lf 14027448521)) (lf 3293453) (lf 963870381587218467))) (node (node (node (lf 110512261111943) (lf 7895918115857467949080) (lf 110512261111943) (lf 110512261111943)) (node (lf 16577388695) (lf 17248600134) (lf 16577388695) (lf 16577388695)) (node (lf 121510733439179) (lf 135249997512726) (lf 121510733439179) (lf 121510733439179)) (lf 3227987)) (node (node (lf 79724190736521) (lf 9371846801737359360040) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325167) (lf 7748542312855034740744) (lf 17114325167) (lf 17114325167)) (node (lf 1621361843598065704) (lf 945864781184254022) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 774698305241579536)) (node (node (lf 1946329101) (lf 9372026965513663807564) (lf 1946329101) (lf 1946329101)) (node (lf 120410416455883) (lf 1107962482066784268) (lf 120410416455883) (lf 120410416455883)) (lf 68727329366109) (lf 1144001175226703902)) (node (node (lf 1523886) (lf 88520216346638) (lf 1523886) (lf 1523886)) (node (lf 120410819158163) (lf 7248052244) (lf 120410819158163) (lf 120410819158163)) (lf 3408153) (lf 1135019264605519939))) (node (node (node (lf 122891) (lf 7895918118056491204636) (lf 122891) (lf 122891)) (node (lf 12416622761) (lf 10805477480) (lf 12416622761) (lf 12416622761)) (node (lf 16980353243) (lf 945866977925742628) (lf 16980353243) (lf 16980353243)) (lf 3228003)) (node (node (lf 1243039678521868309) (lf 9297969755648862617644) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1450145) (lf 639588115316588556) (lf 1450145) (lf 1450145)) (node (lf 17181843664) (lf 9076743951245441122378) (lf 17181843664) (lf 17181843664)) (lf 756688304778575896)) (node (node (lf 999903581619609750) (lf 9372081028500401651824) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 990906280989769868) (lf 9076473702282449567758) (lf 990906280989769868) (lf 990906280989769868)) (lf 2105473) (lf 918828887084392492)) (node (node (lf 12819226791) (lf 10805379092) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 111058459639828) (lf 47834326425623) (lf 47834326425623)) (lf 3162407) (lf 1117012562409111587))) (node (node (node (lf 112711552966797) (lf 9371909845535072895004) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548349) (lf 7453115184498247565320) (lf 1548349) (lf 1548349)) (node (lf 14967070879) (lf 7785512996) (lf 14967070879) (lf 14967070879)) (lf 3506545)) (node (node (lf 118209782145159) (lf 8043618184630142189620) (lf 118209782145159) (lf 118209782145159)) (node (lf 116561924391044) (lf 675616916899020812) (lf 116561924391044) (lf 116561924391044)) (node (lf 1684415537855774774) (lf 14093713490) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 774704902311346204)) (node (node (lf 1315079681179164706) (lf 17248092168) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 8191291231262545068174) (lf 891790799330131982) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3318163) (lf 963865983540813870)) (node (node (lf 11879702673) (lf 91270269943844) (lf 11879702673) (lf 11879702673)) (node (lf 122609976533143) (lf 82470620135446) (lf 122609976533143) (lf 122609976533143)) (lf 3391797) (lf 7379382255796850196496))))))
set_option maxRecDepth 524288 in
private def p21058 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5c1bf48e19b4e230c06788e100191806355860091c3129417182dd001e0492461c2e305ba1294090489381f6362a144c4e7051121de2b7856910ee12cc44948778ade15a443b8936917f173c327489d89520b8c170809d0191194e24785c10d26194a2e7c6ab0b9d21b617082d701060732428c56f0ad615a4428886d12bd224e25c88d490ef12d445f486d899e23e2428c56f0ad2214242cc56f0ada15a44ae885d11aa24dc25c803312f1214626584d111e92086069800c8b1b16342d7408985c20b5c04481cd00262144006856d0ad2250c2b7893f1042230c25a8a07092e0b8c167886d1442066c4bc8017002a2162436c56d0ad2250c2b7893f1042230c25a849705c60b3c011801f10b327dc0af89c102a22272428c0090ada15a44a1856f127e208446184b501120b5c17081cd093e125c17182cf019e243c4f0814913ee057c42c8083021e227442889789043022416b82e1039a15a42b689430ade24fc24b82e305ba0b3c0da81ad0032003c0068821124a12cc067890f13ee057c027889d10a302fc415c1511381208616b82e1039a003c24f82e3009219060a48082811315a42b689430ad625142b7893f05c20b7447484cd14b612cc25a8925118606d402480471056022443b80850c8100fe25484a505c20b7401f8a168d2b009c0d946798cb612c2044c13d0382133403480891341189e34a867d0c4d16ae31286930cf1162e17082dd0359055e2b4856f122615b448a856b122e055c47084cd14da139c47e858985ba0b5c11441578ad215bc489856d122a162c48584b30ad6245c6d985690ada2454449885104aa05ac2c5890b083615bc489839714c235a403f807b10da20840fc8a470b5216ac2c385890b82185432a8157023535a617082d7039929862b4889310a2162c485802b005e36b4410489394c2224c252849f05c60b741ec81211b4e35dc6b44a618ad215bc489856d122a162c48584b30ad6245c47084cd14b5243e25282e305ba04846d3890d819e003245ac0cf1af1224e2b4856f122615b448a858b121612cc2b58917121e1394530458b8ad215bc489856b122e0bbc48684cb0b1600ac2b6891505c20b7452d84b5036a22d233fc0250019162e2b4856d122a15bc48982e105ba36bc25a88b5036a15a42b789130ada24546d784b5116a15ac48b855f1b6e012c0248851104205ac1cd82ef121a132c4498065017a16b42c5867f09b5224e2b4856f122615ac48b84cb134201ac320886c82af03942b58569122e157c24b82e3059e1164147848f058a055c0af88929b5f36bc6da8dba9b5f15a42b68915094a0b8c16e82551b7236ba6ddc9790ad215b448a890f082e15ac48b84e50abe145434885870b5215bc4898a5b0996243426688e105c20b5c6db81cd148f019403d882102da291a6dcc25304aa22d402588509b6f07dc0fc88b5009220826dac5690ade244c2b5891705da36ce48684cb14b5291e1cd80bc8a8710f452342898512150a6d8c68f0d4a1a8a6d7c12510a136b625482e305c201ec0664dab8b1a170a6d4c6970cb5369e25282e305ba048400b81248c83127c17182d7029915ee00286410cea15ea2c8c6970b21179e2f38d739ae60c1a6d2c3f90635368e11181809b43080c0d54d9f82e205226cec3c50899366e24b849905c9138e2b784e293a327444e782e491f70cfc1bf489b8c220b12446c89b012a024c446489b9136024447d4d99861a00326cbc58d0cb117be35285ee829705c4235807f0295365619f844c8b8f171c6c9c6990b7117fe35285fe942f06cc01383328a3b10bc28e45c98d12172213dc27b0472087a4c9c99313220b9250aca15142e0b926c8c1731b1612941724d8f8532080c172415b82de056a4eac9d313aa0b926c6c4690a9d10c60b781731075048e0b984310245362e0b981229b1305bc159815a9b0f18b431f4d85839e360e13e81be9b03158423985529aff15842a9467b858a19ec33e86148d371a2434d464b8d56192a6becd59030935ee32e84b095e7034c57945bb8cea16ea6bcc0171ad5359e21d8d669aef0b8416b80130399188632686208bbf35342ef494f8ade15b44a745838b06179a6bac5e7061235ce2c186228aeb15d4173861d061135c61758d649adf054409d809b0b8e168e34c85a29adb15ec0024d6b802200326b3c2eb1acd253e25b84b9129d35a6068800c9acf0f746b2c3090772358e30e86990c7918b6344862c8ae315c400245dd8b0617726abc56b0ad2355a1dbc2eb076d34fe0028d3f0301171602d813f0272038c2e285b18d2e16c26b0c05b027e04e2321c64d0c85198633084b09abf12c41db86618cc2357633a86409ab707940df4d598962178434c865c9aaf09f42994d55833a061a6a9c0130019354609f80e29a9f19842584d4d8d2e174a2ccc6970b3115de34485769a9702fc00a80a69a5b34b419e4d49804200322bcc33b0c5a15e46a3c577000934b6696862c8c5734c43154d458ada15a41fb85029a87034c10f4d339a6617822bfc4b10cc615f62bf857d00093506067801d001934fe2e986970ae134f603181c3069a34ee09f80749a7300540064d37861234d630e8d338aea15ce2b980049a631a6430e4d2f949a10e45294d2d8af2197e32f84b09a571a642f04d29833a283a693c17903110ece17583b29a4b0b8416e818b0359) (ReplayFast.packedGroup 6 0x174425b893a8c530b9c69b46118cc20ee22f6cd59030d179e46288c7096622da2e8c56d0ad221dc46c45c38966232a2e0c665096116fe4ad88d3097224d22d7c0151ad516b6471852511dd16a621e8a788b4b05e46be4577911a209a02bc151013600142bb85a480ab015c00380548233047419381190b85163e01781f100d223f226ec56703ee12dc26e4589840a03222c3c47d0ab916161d7820d01951536151854c8a830e7447d4515874a1174256451188ca152a0a6c171029913e606983c8891b124424a835e882f108c240839f0959104e00e80a287a7123c45f815887a3109c09043bd802e24320b4c5e7030d055e1af82fe82ab07840df412f86ae020a08dc5af0233186431440fb8cae16b205cc1f9073602e207cc3bd001903d6007800c816b070404340b387f2040a029c32d00a500f601e888310e604c4430403d807a22640958920811312d4129867b09b901161968050807b04bc09488aa807715bc2b4849f05c60b5c01d803d029a221201ec5690ade02244a5804501ca15bc2b484a5092e0b8c16e82cf02be22b4094812b124600f44ac408981120114072856b0ad215bc4af828f08b215b44ae855f094a127c24b82e305ba0b3c272841702be22b4095895908a2113429083b10a821a9c2c3864907a2035c07a4089808a03942b78569092e0b8c167815f115a02240958958811302cc05a8088807b00f407ac12110b90226044800c807b15a42b782cf092e011407282e302be22b42b5895f0ada25742af84a5093e107c12a80e901ce25440ab83bb080e113c279852101ea139c01e40f5851e11642a08db10a2102ce2b4856f059e125c02280e505c6057c45681290166248a05ac5690ade0b3c24b804501ca0b8c0af88ad0252248c0a980f51296004405a40f58ad215bc167849701ca0b8c0af88ad094a127c16e812110ba03a44a883bb04fa113a05ac5690ada15bc4ae82e305ba011407284a50242217412a84a905c200ec066882f0ad6257c14781690abe03ec07a8585131625ac30880b5058902ce072856f0ad2129417182dd042a055c09080f8811315a42b782cf092e011407282e302be22b40a8803b05c20b7416b80b301120d0c44e882f00d6261c00a801f1b22258c0d5811910b902ce19a856f0ad20cfc4a485690ade0b3c24b804501ca0b8c0af88ad024e05540a8803b09520b8416e82d701661a8435186a70b1e16142c386350ca20f4c00a801f019a36440d5882f10ba235408d885887a715ac2b4856f12be11640b4803b0fde1fb42b6895d0abe12a417182e1019220bc1c88005091e0dac2c08413083635ca059c5690ade00ec2b5895f0ada257417082d70166073447a85891212139c50981c3135102ce2b585690ade02ca07cc0e710b901161e980450b0a00ec2b78569091a263c27c8d7901f603e44a582ed126d13e601d80cf131d123624685690ade00ec16b82e1039a23d425482e300d2070c41789f3116a0332246c5690ade01142c286a30ad602ce4af84590ada25742af828901650f4e01d856f0ad20b8416b8089039a23d4428806f1341093e2278344823300b446a40fb8ad215bc323856b12be11642b6895d09ca105c1e980f58ade15a425282e305ba035c07a40f98ad215bc25482e105c600ec066882f094a0b744b1802f01eb049442e40458ad215bc02280b38b122422022c6110ba216fc2b585690ade257c1478169007615b44ae855f09520b8c170824f02322174022848d0826106c4a88937118603e407d88ad02ae0a9c16281590116032441780f501650b0e25282e305ba03dc09040f58ade15a425282dd058607d405888d502b2012c45680f91b1502ce2b4856f0ada2574022841b126e104c4a8848d0b7e046442e824f0c2217442b5895f051e05a401d855f131e03e407d88ad02ae0a9c162815903ea02cc46a804b12c501162b4856d0ade2574127856b12be139c2af868f0a2214542df811910ba129417182dd024a048402285a901ee03d44a884f902ad0116022804310ed16a66d3800c8233093c0b4841f01aa04621cac56d0ad208f428241498cfa17b205bc613058900ee01d8013121a15a42b788e110ba27ec01d8013001a15ac4af856d12ba127c17182d7016e2424273814913d102de2b78569092e0b8c167821102ae057c07388ac807702dc470803b0042005400f88f8807b083c484403b8ad215b42b7895d0952125c17182e1059e032c00b803d0076058c43b88ad105627da05bc0b7072a00642c543958ad215bc41788e110ba0e5449b802f12fd0e5601f80b6829303540a440b78ad215bc417800b000e238442e816b00ca235401681f50c82216408d85870b5202f405b8391011625246cc8394823700b42b4856d0ade257412a841f02d612a425285c102360394199800b000e15bc2b4849705c60b3c6cc80211292259c0b18093115919062b4856f105e23540fa88e110ba00b4003856d12ba095420f816b00ca15ac4af855f093e0b8c16b8015002e006c00c8057121602f42d485870b821a4408d88e909e61444272894b05da1902485c5690ade12a424b8391070a25220a4c149110923f60b5811d017a170434985a891f312a425282e105ba06cc199885891d315bc2b484a5092e0b74167840b048225440758156872b15a42b784a905c20b8c065882f092e0e441ca89490112)) (q (ReplayFast.packedGroup 6 0x18ac19e46158c6e1852417c4250a351aae21a83b88d4f0c8418346a5845606640ca46a18a1e13ba32ec65d09611a6608780f10b7635b234bc3a901951a4e1b386288d130f741f08bf68d07068c0be468187b60d8418d467d88720c5c18c836107b619ee19e8d870ca119d632185da8cdf0a842a7466987960bfa333c0cf0cc708ec10f466185d6001232ec6430769196e33086508cb315cc69883068caf0cb400d804e8cab033c10f465188720ee2326c367061113fe27f83b90aa210d429c4119883a0462044c1f70111163e1cc858e80a7004402940458022011231cc25f1b1d144e2b2851282fb05dc0be430785ce0c1a0bfc17702fd05ee0bb817a817b05b405e411d82d6047219cc2e906710cee174833a867b0ba419e44db8ace136a306c6570c71001630680048b7b18342de45b78c1a16da2d0c60d0b41165e30685968b9b19342e645b58c9a16d22cfc64d0b3d165632685948c6f19f431b45fb8cfa17ea2f8c67d0be1189634986248c0b1a4c30246098d4a1822327c6750d05172e33a85ca8b6719d42d946498d1219ba2cdc6890b35191e34c86688b271a642c946418d2e1a0231ac6970ccd12c633184b0891f196424746158caa123a2c0c64f091d0b1630a82c4800b160400243b585d60ed21dcc2eb077102ee0b680ba830f05e40c3418582f20612184c2e7061105660b3815889bb0e5c26e454188f615022c3c5690b0d14462b585108a3b15b428e454d8ad615322c4c1750b1104be009812e87a305cc1e840b982da02e230ec1771b4518660128da48c2f097c6d046138ad63632066c1750199031e0ba80c6818b05d406240cb82ea032a064c1750191051e0b88146828b05c40a2416382de058a0afc16f02bd13862b784e089bf15bc26f412582e6049208fc173023d04860b981208a9f15ac2a7451f8ada147a2aec5690ab9146e2b6851a8a3315b428c45178ada145a0aec16f02b905860b781608ab715a42ad45598ad215622abc5690aad15562b485548a9715ac2a545498ad615222a3c56b0a8d16160ba858482970a7c0a5460f858a184c2f5c6930bd517d6162848f1b2e185a2f3c4b10cf6196a2f0c60f0589174616286190c2d170e05f8084870f05e46aa42e385ce0f741714381870e12541c0416985ce05a22dcc6ab0be916a669885d482d305e40b4403b807628fa2c5c1c10379010e0f0801f015500ee021803b072a289a171c4371ac9010e02186a88313008c32040438312162c069803b144e0b8c252849705c20b7416785a90816008c11d800d03b206540b08043036916a6069803b144e0b8c24b82cf078a16a43238023047607640b0810a8b530bcc52e803b144e12a424b85c30b520e1417b83428b530b8c24b82e105ba0b3c0f0801f03b2003411d815f036a0104051458b831200ec513852101a60b8c252849f092e0b7416784510792102c011823b03b206540b086488513008c08541e980fa00320ecc1e1003e065a0c4c4a5092e100c52e8a750c6a06242878a70831314842b6856b0ad2127c24b895312aa148c227894c80771aa451f81e905c20b5c144803b037a06fc0e7882f06c20d0c1ab81cc807729742b68569051214141078503047e0f6c11584f305ce05e44fd858b10a229c4258865d0d3218742dc85e110b20c240798189030e00ec2398151033207622c5c56d0ad2140c1ed850504560b9c0bc831d1a5205a2144c5a914ba0a24069858b07b60b9c0bc88510962197434c861d060e0c846bc897e8b17060c2c5828901a60f1417985c30ba215b453a84f50bce0c0c69488bc8bcf12a424b85e7070a00742e9c2fd001916a614480d30306129424b840b078a0bcc2c58a5d092e129420586470b8514f617b83c68513129424b840303d2148424f844f068e0d141b082ef0a7a18d4144453d8d42298a144c18305c20b740d685c283d328fc252856d0ad207a428184970a0a08fc20280d30a42060c24f8451051107a624b85210306127c22881e9019e14f4144c3c705e6297424f849708a215b452685a90b16174c32884b5051114f60c186350d4d07a624f8521092e1144252840b09f2125c24f852108a214f40f4485982f218742f08307096e061a428c4c114d10c1669a8304905f15b42b485050a0608ac1ed86a28b4f19342d3455f82ee157a415c33305fd192608086490019010e021810080af017c02b47ef803235aa27ec50f09f9179e2b785e70fde12e425a89268fdf15bc2b68947096e24a23f6c56b0ad21124298468b8cea1a2a0c0c17703011a7633a869c8d53355c53c46358c6a29d22f3c56f0ada179a2e9c56d0ca2233c25988ba8b8715b42e185d28c6b28fc1ee8a528b8715b431a894f0b851a8651b8a671ace2942348c2e70609174e31a892f096a22e22afc1810aa712c46d485d28a870ddc4e3453d8876150a144c4b7126507a65298a75144e129424b82dd059e0904203869113f507662e8856f0ada157c15585530d521ab4355867d0d4217ec0ec81ed03d216fc45888d10a7614f414446a785ce289c5298d2f149a05e41dc80630af51a8e1738d751a4d1a4611683e112211a3e114821a8cf71a5c2e9817c8ccb0be41e346518ade15b4498895709722332324c0430249191e53a83e313f518d62b786348c8308ec08545bf8ade15b42b585be8c6b23244a7892c8ba315b42b4803b10ee) (q (ReplayFast.packedGroup 6 0x9c49c493b83760abc12c89249273064c12c81bf055e24a649481be926b0ae407e8931890a058a497c1df037d24a60dd892584060a4c1724917876e16de2db86449227007c46148e786160dfa471c17702f2238c004800b019e27fc16d817502de05c416a82df059a05cc0bb88cd11ce27bc4e789b312da054402786f90dba04fc06b89930e620bb404148e782ee27bc466816f02e605dc4e788e7136523c64ca849f131923be09f89d291c705bc0b9817702f227fc4e788e3003e008c00c89b313de25b4473c151021e1b72471c00d02ee273c0bc89ff05b605bc0b882d505be0b340b98007119a26cc24f89ef02a21be436e813f021e264c007896c893f05bc0b9849e919b05d40b788c383c2028a460c3df1ae122ce0b781731a6234ac184818701d603b441d48af892a12746a1844c91330eac26f4887890a05722dec0f3061216f43114881884221c624084ac90db00240038d310b2634ac1838039030e0f6c086822b020d21a6159847f02bd217e262843d067921461748d2c892f02fc00784971087020c41cc29f1b3d207606883fb07891aa6133851e8d2b120c15d85010ab11a060df81bb052608140e646398542152a308c43304d204922f6c5ed00d601bc40e45ed90d201b440645e788660482084c4330a3d0416082800b0211170e22483448b7f117423183c68adf021c041856d840a032a04dc5a31b26026c34080f2807700ec466456b8076230a2b4c03b1131145601d8514882f00ec20b4553807618e2256c03b09590b9601d82e4808f011c45444a9825621c2252c0590af90e5627883b70c861a12170c01306bd0b7623b82ad0be90b5e42f80e710710b0e05f804e81ef05e42f6407d910e22cc0748842808f247c0948880807f0fe41e4403b81ee0b7416182e1036a00ec16b8047035a00fc03e83950376003449489130635127e11d810085af0b0c07b82dd05c206d4024804705de127c16b8d9f10d9125e00785c28237046c19340f785860b8416e81ad036a006416b803b0aa6073400882c300fa12a4252849705ba1a5418c8383017e354c07b804e8aa70b0c03e803b0d2a24a40dd44d38c92134a25dc02703290b0e50782c314ea12ec53c81770ada15a428183db14d201f452684c305d200ec308892e897715a403e856b124a14c2161ca5d14d201f452684c305d215bc2b6856b0ad2283c53881770a1e19e431a82c30aa6134429d84cb14f223c425d8533036e23ba2a9c07d149a29a42618a5d05d2283c0bb86790c8229c4276822313cd0b0e52e807d149a0ba453484c3141e05dc32f862d14e2143c2b6856b05860bbc2a98a790a7616fc49c455394d201f452684c30ad615a4298843500c60cea161ca5d14e2143c5078a690ade15b42b585691282230449e853b11de133453c891711cd01f649882eb00fa070401d8a691aae29e42608a0f02ee0b0c00d802712fe154c51342c38076283c0bb82d705c201f40e685e71262355c53c8a69098207041758a5d0cf23534341897f001e0034196805305860c622f3c07d141e05dc0cc89311aae29e453484c103820bac2f3407d8d5201f44988a71141e05dc53482eb0ada15ac428853b0cbe23dc34d81c311c60d5c4d2407d94e2297450781bb14d201f42b68569093e125c2878a750a0a34946ab8a790a7622bc0e189a506ae093a498c07d14a5238e0de83450fdb09b421a852a8b8f073c0dd454382a2017c09d85c701e514f66a6818080fb01f429e85428b4f0064006453d8b4e14f421a89310fda29a44fd8a790982017c0a888e28b4f01f41b0893104da06f40df81c113f6283c02f8151116208840c081cf0136169c2ed490f80be35ba471c13b0b9a1a7c295853b14e1150e2a1803a8a7b0d1403e82cf867e034c29e407d92620ec424b82e105ba0b5c167815f126a00ec0698d450686243c0db81cd00f601f44fd892f015200344e3801b004e054412081ab11c6289c1168886921f00ec06981bb121e24de17d800c926b0b8416b8933039a06f2499c357068524c649883f9007524c606883c50ba6009401d492f94ea3514529492d804e0c6207bc0f7024124a6254849703c20e0a34ac2e105ba0c5c00d8694808b006c02248d7833a06122dfc31d0ada15ac2df84b70966235a493c22302fd249601d8d45093e125c226492386c21a8a490c19d02fa177c0c24917836e14ca48ac22b11e7088410d40f5803603d2457c56f0ad622bc25a88f29227129424b80d3019e101a355c6ab068d243e17082cf0042009c0f2490d80be15f2485c01b0631242621b83b88c2310dc30848fd82fa23ee2ea8d2b030d23e6699818691eb1a442cbc5970c4523be0ce81a30332289c4bf88e98032064a471ca0f12fe066c51348e188b6114246cc20109c52356013819691a70af40b045a18b4218c2468c4270249233e2448160919b0a640fd82e49197266c4cc82e48c17183430544ed8a1e13b2103c20709c5178e34585e291930c8434848c787ba0c1a462c3a1062d230e1e383c507ce226245fc5370a660aec2c342978a7214c414b854e917b0a742a748bb84ba146a458c0d3043922b61ed8306915706840c3489d886a0f6c1e448998882111c25648858a6e153c163855c8aa7154c31b4883887234b243bc3a109c521ce1e783b490c310e433d485d8022014242cc329062d18de0cd817c8c57) (ReplayFast.packedGroup 6 0x35f612b8d429af316a43484d77856e00ea6acc623060d0d662618d5886a70d4c1ac484386a60d0c1d18842855f0abc15888d49aeb0f9c4cd83c492af0f8c27e4871868e285c4384237804608dc4ab81949ae711fc0ae4d6f84b604826b4c2bd02c535960ff80ca9abf117c2a34d5b81a608f410d4455847611526acc0630afd18de0bb85c10bba066c31b85c70b49355e03189389aab034c10d4843908602126a2c443068934de2ed817e9a67116c23183449a5f06742f14d2d9a5219143284d2980c600122f1c22d030e178c27e4a4b94962d3a692c3090d570d843554b5384fa22c25a5c19b0c6e06142e3c1c10b8d29e622485c3110322041a34a7788b612b22bcc43900c615e253ac6310675196603186589497130c5a94949927217024a2c945098a13045c24945971a130c5d049438396250a1acc359095904f6249844e816b038c30e813d01690b762b082dc8cbb0bac32e467d80c619f2349c0610d2505ae0b68948823305ac08c40898aca022249ec3291279163e0bb857c883b10742c74823873a208a49cc2e7146d247e49c88d48587003c16141b1803e292a0d7c1b105b206ba01fc0d1007d127e067849e90bf018c42f40538036014a2d6c0cf0b59123e15a848e81fb0ae407e491d8856291a059c0250165246e21786a8821309a408448ff81a60f122f3c2690bcd225e23486388a9b11b42a6489584ca0482437c3a30191214e148822890471274251839f07b20bfa357c27303b91156067821a88a7115424884528ba30f3c4fd45ad847e086a289c41b0966144a2c6c45f0a9514be1cf8342891f14bc23e855a808f00bc1cc8047091d14d66a885b10ae1149e0b78173000e002408140a9839e02a2254c36110a1116616682df1ab5107e1fb83c884ab251419d424d898615fa023cdab0b1a093201ec25509420b540238255007a14d453b4255883e12641668254883f0b54250854e84ab14dc2ad424d823a04fc05e40478a72152a01ec499059a14842ad84a105aa14842a5817502de05c4255803d008e12a4411824d03e207e42d68207123509360b8886f09420b54290854b123e1164147816f112a11dc156856102ca12ac16f824d0ba21abc6bf84f304aa138c48d425582ca05cc42981751046129c16d839b0bea107c28d891c849b05cc42984a704aa093448e8a4711fd011e0b781710a4e149402344a982de05c429184a9112d29c60ba817105aa0b7c0e68013010529b612b824094d328dc311869094cf266c2564a6383f60732530c4611b3d10362068bac9073118441c4a5d845208622bdc57b076d296e13981bc94a711e42024a518b9204d2526c261085a0492525c1e1032503f607e848502bd291e131851e947f017c0024a3782f20012430c06310c1289e18c839f063528860bb861d044612c426484f0942f0d141ce83469427004417f4a0f88ba0d7a323c6470ba9242e196890a83c718c419e41dd83c607741724881873a16fc1e48881078d281e2d985d893fb003c69c49fb85d6357a2bac5750c7927de0e1817c90cf06042ef8d26909b05c40b9884d01ae219a4f9c1e51b0527be1ed81029327040408280250805263600e80a4930b016c02f898491e30f741ef89fc907b20f44784847908e03a444448f982ea05cc008804c91e3016c4d148c382ea05bc0108377014920f641e886382ea05c4097483d80c6292a059c16f02e6034405947ff85b60b7c0da801903590236008801312c20b3416f82db05aa264c0468199033627bc4ca408d8022004c4b08989011a043c003800902e605bc009898d020208ac00888e305b60b7c24f88f110c606ac3a288f8811b00440098961000e238c16d817502de0b7c0b986e70ffe211c41e81ab0072164c2b9808d118626124f7c013059a0b7c16d82d51326060c004800713de068c4ce49ef931205cc423810f11e1218e16d816f02e20b5416f82cd0026264c0d58961132a066c4318127111127a613a853293cf096c0ca495d874625724f0c25f04ae06524e7c43b077110360a88b4a881310342498408938f09640fe818b0365270600b810a9353034c4d4821f134b3624159816107ea26924d4c0d3057224d40b089a588fe0f224d0c43b076d266e214842106312666013845308a211ec1f8831a931f1184227498b8576120c280855c8a230a7428848c586ee0d0a1d5c3ab118a138a4c3c1fb05c925fe1a6833a92f3109428b496b8b2200da4b3c3df0769258e23d83848ef711b46cf47258742137a245c5490a9e124422f855d0a710b06160848b02c11b06360872f0e4a1ae2360c77b0d82025c364477b81221c943bd495f88d2151a4aec1ff013e03223e3c5250a4e1f8236cc7c70e7e024c36c495b890e0aec2ac495986860d1c18b831b0a2b11e428a47f5890a234a392c09501261c923f4c1bd03760ac40fe82e48faf11ac0a647bd804e0c5a1d5c3ab09c51ede20081068ee3009c18d476b852206f23aec76b0f6e1d7426687bc8ed71dac26784cb0ee11dae3b584d10fd11e8e3d187d709f61fd24abc2650201255608780388cf710dc33d495388f612041e4495188920f224a7c1bf052606ea4a6c4870ab5252e14f81bc929305dc0bc802d04a2183e30781a4928f0ebc10684e28a2b108c28a49459b0e0ee24a1c2770379250639d85250e7d24fe14a8d9e927b0d5419584ac9273)))) (q (q (ReplayFast.packedGroup 6 0x171c46b466d8bbe15ea32cc3cf144119260cb8259032518d61ef86210c861aac18445df85ce28fa2dbc43b098227ea08ec0ef01e6091c08e4597800a15ee31186451a4913be1ef84ef1b5d15e646681e103b206c449d81548aeb064c0cb8259036914f663e84c11909143632484d480ff00241a1807f0746032c2b782d31b5913be6b183b880ff00240428083053e01fa263c82307090ece4998357068a11ec00483b2897b002424bca711b210efe29d8900876710fc1df8843095a0cc61988a1286e30edc4fd83950c76132429e40bf838213042af40358bbe0b0c05f837101a600d46298cab179e2adc65f8cb905d2018c11181a306b3163c69b4035819e0dc405f82eb076605dc24b84bd006a0d645e94035806a30546088439079e068c1db8675124d00d6087817705d6002421c8063153634a42c78571198e333431885db0b22068c261833b0d0600d41a48b76897b05dc55e8a931b662ae224bcbcd156a30346598cad01c3043c11183cf03460384503892687670bac6288c5b17720f3c2bd81791496310a05fc0cf10c202fa161c5df06e2033c2ba80bf0586034c06782e716b205dc1d98497185a2ec454f80630afa176c49381a3184d125e06980cf16b20ecc0bb82e7092e12f41ac8be6897b018c0bb82e70ae216445bd8cfe892f034c56743b399ba2f5c55f8c191b1e335a161c0cf0bbe0dc42ba80bf05ce033c1618177024e09ac1d98063000a2ecc26185c08767049c06783b302ee0b9c0318a9b0afa30cc61c85db0cda068c1908683098612f42678578876705dc1738a9b154509ae0bb821387be0b9c696412782ee0b9c0678127153a30845d78223079e306c0d189270bb616d4321857d01c604b41db412782ee0b9c0938a9517b22f6c0d183211b5e186c6988d4d0c6a35ec34184c70979049e093892b19ca0c845bd85971b5d049e1ef817705ce2b1c4b98223079e16dc4b3810d0c7a18ec3228d930b623534320800501c6249c30e84ef024e06640e0850d01e606f40dd822b042609ac35742c3819e2abc1618c0107be0ecc21c83b90c7a34c43538bbc8767043c1ef83b302f2194431e8d311b260c1c0778321029e010c62443b387be0b9c1d983cf18f60c8432c42c385ce2eec5fc8c6707be043c1e783b50c7a18ec3228d930b6203bc06f814f024e010c51b8c44817f2d342488493092e0bbc05f800b00120b0a2bac57506c20b9c1b880cf01a621844158177151a2a5c44a8c2d1762018c2be8d470bb618b430e885f0382220c617489582ee0b9c06988951a52188c4648be4912b05dc17380d311ea34040318d290afa18c42ed885f0c3a22546814a9797ae306466b88f5864223d45bd4a8d82ee034c54b8ad1157e018c694857d0c62176c42f861d15a622560e0888384fa06f2415c0d318be2d6c4158aaa90c30dc406780d3112920ae1738d290c461a441908c6c8aeb20ac0bb836106e2033c06988950aea21844418baf1766130c21c806310a1220e0bb82e7151a2a844418c3895430b9c54d457b8872018c2bd4a8d983630840d183211af2249a430c86117ba24ac546886119c92a365bd8597061115d60bb857515422a8c5468db3153915d62ba8861152915d62ba886187be21822bacac7079e15d254dc43900c60f3c2bd492b821e16da441c4c300c6220a2dbc3cf0446259c2db80e090c310e46b8482b86c20dc406780d300122254430882306c20df44158493090211ec17b82ef023e2a6c5fe8bf918062eb419083cf087224aa54dc3df0612187c6ae8a9b0642215c0878651177520ae4118db506fa124c1ec882a95371944630486195362aa455683df0986218244ac00b017e00244118db506fa125c24982ef05870b0c44a80509b6b124424e837c9b57034c65e4d8f83462dec4a1cd8f124d0dc6499837106f2034c004894306ae0d142278dab093634cc05f882a9b6306740d18ab09b57034c004833f089e11840414d4b898234124a1c009128609f46c181bd013e01fc041833f0c2614da5ccc4c119952dfe11e81d8969b002c5a64b7b8642068c4aa430987be0c225bbc1c1015a021205ac009044602d25aec12d01c515d61ef857512cd2d6e06981791496311a5acc0d318e12d3605f8d4b1693029415e815e9497055410a81d88cbb033c60045df81a62ddc6d58b6902ee177c5c08063049a2e422efcb6902ee36ac2ef8b7f169a2dd41e784391b622dea2efc0d3019e36ac5b4817716ee177c525865d16b22d745a484390ba119761ef865c949725144a1827d1b06361c0ef8219047a122c45f45df82ee034c5bb80cf0bbe2d6c5ac8b5d1b662d222efc3df02ee2e6432e8945149609f46c181bd039e07046968b8916e218742ef88d68cbb170432e8d2917120f3c5a74b9997322e0c5a88b951b670f3c21c8db1898627ea1d9c4391a5219141d94daf87be0c1a6d5c0d3001224cc1ab89639046258c1a24b7785ce0bac5bb407f9b3e01fc6d54dad9b3e01e46d5c461068936a6248849b0809369e040808508d6367a529c40514a612041a34d9b85ca366c25384049b4b11ec4704da386a612b41b783429b430d1c1a1847908ba113a34bc0810d2e021a6cbc385068536460b881750101363e2ca85da9b1b08f40c84d878016084c4f081bd053208a23b5c2990ed50b760b382dc9aff14ec29541818302135c324c6490bad) (ReplayFast.packedGroup 6 0x10e403184a88b8f018c02f8b808b6f33ac2628d1e89530f6c254831a8b4731042628c1e8a1b14340be45a18b061774109458b8906156a079c05f02a203cc6b640df80be054406f8d6c82631cc43d3813102521f244c7870c81e716ec07944bd80b6017c57443cd898233d21bdc9e105c90da64f0803a8137054404d4339856a157219bc8cd03c2247a193c263105d0c7e0bc890085872da408e8c6484d7189c19342558986325a04dc00b032a064c115809a849b0dec1b984ac8427067433a41e39106360c0e081cf12410436072808b02a20434398411d801602fa086c48902b903be00580bf16a9037e2e5813a8137073c04d40bf86ee230c4ac40ad868e02641a1407f801601fa04cc33f0f7a14543b8407f9a66299a01cc321021e068401c4035806a02fc04c80cf17fd00d605f8099006a034c6374035817e026403f8301001600241ef8c7718fe318c0318439118213bc3288367063a0c8431f863b006a2ab42cd85c90b622c2c5df83cf027e358406f826d021a013c056858b00e102fe04c80ef023a034c05f411d813203bc0678c39023a05dc03f82e71536307208ec0cf176503be04c81e3023a034c5f38d0702ee0b9c005806301de34a42b8868d1a9a249c0cc819d193e0654115823d12ae34220f1c26b023b026403f811d01a6336208ec177013201fc08e8bdb19da232432286430bbe20ac525411d80fe338404cc07f0602026406980cf023a235c5d68bf90872130c03181e3067a0cec1b3834d006a2be20f1c62f1aba300c093c3cf076d047604c80d318e2047403184c301320c041ef84390c5600d409381e30772174431f81790c5a25fc50341e38132047418084c308720f7c031862b006a2c3c3368212824f10e403184c315de0d3412a411d9296026603f83010132047406980cf183212f43878127006a2bf4550893b1a79049e1118063098605dc173800906ce22542ef85711a7e176c31186310b62070c34883390c6a0c741a486690169047604c81770602033c09381e30986018c21c811d006a1744581834d1a7a168419d41e3824e0264067817700fe0c041738c2104460f3c32c85b5112a354401a8afa824f0264067817700fe09345d7411d80c60d9c2ef81e28133298c04c40ef81a605dc18082e70b6e34042e38be4813302640698652813305dc17383df0132130c32d4099858601fc18082e7023a026401a863302ee01fc173800b00122e24595812700b6070c09f8a530afa15c418e85db0b3205f447a807081330f7c0bb82e700be22540a885df14a635b42b98645063a0c842dd85a3139e03bc0868659001600245638cf9009e02b46c28098823b01fc5ef89db13b20b0c0bb830105ce047401a8af100b6070c2be85db125605f208ec3df05ce017c0a885df0c52294c6b6864506d20d9418f83210b76259c1e6811c85870b0c2618337058705dc03f830105ce33945ec83cf119214d432282c3164d2a3612e851e8587177c16145c7965e088c16183670b8d18ae1b3862b0c990cde0bb83df066d298e0bb824c8c6723243218658866f0b9c25886210c860c241dc83370afd189631286328ca701fc66d43cd879a194a525cc9514962e12529c2e71a6a36ba126c0630499252e03f8c649277167c2ed492b969e06745258bc6849b0b9c126407f81a601fa46bc0cf17f521865a480a686e30544495407f86e201fc63844bd819e2ec205fc0cf185101fe069807f06e202fc02d817705ce12f42be85db019e2ec45508c288e1f033c616407f817e0dc403f863581a6033c57e40bf81a605dc17380bf06e216dc25e805b0afa20ac31a817700b615c46a68223154224ec64f8a4b172118d61b88be88b6f034c0bb8d0119fa070c5f2822300b634fa05fc37100fe0b9c06980be8b2f12240af40bf8b2e05dc59a8b3115e6088c49d8ae314962c4c0ce89270baa34ac46b81cf1b0606ec05f8b388b2f034c59744bd9a160dc603f84bd019e0dc457c83b106020b9c5d68c03027e016c4a583cf0b2e05e43868a9d1a660f6417b808b0946124c6cb4597819e2ffc00285b70c8a301c1db8d8304fa220c21a8a6286e3033c25e807f06e20b9c61e863517690dc60bb82e716062c0455182230cb20f3c1b885b510c112f625e8a970b2e2a341ef80e5076201fc180894b178204fc1e7870f0e1a10845294a8d897a01fc54b83df0b2e19b60bc80e5178631344a58a93027e292c0a8870f110e1be231ac3cf0a6912f60bb859705ce18d41ef807f156e05dc03f82e7105612f455c8b150cda2a3255cc65915ed12f603f866d0979196634285db0cb12ade34285db15ea2cf432c8b3a8b2f0f7c173805b0b2d298e53182a10a6d14d602d8177044614d2551c0cf15d92a860e1861c9297051414ac295129521be104886e953b2fd45258b56952f01fc5864a9396d6292c6264a8d94962b9a503cadf14962c1a464c3cf12cd12f658c8a4b15d50ece10181cc80ff0d5c25e8a07011623241d9807e919324cc1ab834508f6281c045830111920e12503c301006924ee2e3805f02a20d846a38d3f068e17240e08435037a09b409d492b87c603ca486c5e51a4d210e0bb82e71085171e02f85c691f723ec0bf45c79a7e171c02b490180be15fa47ac199015a0142464c00910452256173890c90c3038c096857c9087177c2e0482b833a176c2f2867582fa)) (q (ReplayFast.packedGroup 6 0x8ec119823916fe238c0bb827305ca300464180b701fa028c10481b0816f05dc27c87d507c231c2058c04103b218ca040c17702f20784625406f803e063a020c17702f202e45b08041038e24d411d823d09f21f545ab8b6d07c22d92020c17702f202e45b080b100de238c0208b57019e08ec10f8273046e0b92020c0b902ee1cd44da817916c226c40588041010201bc4718153017a0b9412182330f42039c377826904c209943ef87910ea202dc14082870f5206dc3b440b782ee05e4162889b016e05242ff8605034e089c2878230817b1cd413987a902520a5438940b9816201bc4718159017208cc172876b00de02c44718159017208cc172808103161d4411e823b00821e44125815b04e61ea413f81770e6a059c15280bd1136182409482710e26148415185570f8e1f9205ec15113e102e60ac80b10082020403788e302ee1e840e38735054e02e413981b705ca1da412181b90c0e180c0a485f10bfe02f43c88287038a0894032813f028902f612182a702ee05e4130826304be1bbc3ef875101ce15940d281a7017a00ac25a86d10b0a1f7205cc159016201bc471821f0016072c17280b90329072e3b58218838f02c4091821f0162048c3d0808100de238c0bb82731b121fd416082e500461f543f2810709f609a42838c8282b302c4040806f03c9048e067815a81f71dac10b40b1810205dc0bc8279057a0adc0ef873516c2054432a8bf480830204037817702f2010436881f90fba02c415e81df0e6a2d8404988770f8502c602086d103ea1d4404081f10ed206dc05c87a900de238c0bb81790aa60b9414f81cb0e2603ec10b818b16c202c458340fb819e056c0948734817305dc16482d104ca097c12c86ef0f22085c067815b0e6a103406a80d90e261f242338d9e808302e43ee81f303ee1da43a88081036e238c020818b03be154c10c404180de05dc0bc8041018a06ac30b807704ca1e4438986ef01aa2eda020c17702f22d840408041077a2fd40a88735057a056a040c781010207b40f587dd01721b42040c78101f601bc471817702f2020436881230e6a02440ea85f90bd618140ac827304f20b9412181b90f42096412d87510dde00b40d241b9848605e4117823101da039c27987d50dde09a43ef84f70fca05b6241833882b31e040bc80fb01021b440918735012207542dc816d00de360c47187a902521c4c0dc854d0fc2158c14285e10486056417241b9853e06e20acc78101f6048c39a817901021b4404881d50f5204a438985b902da360c0ac87a10caa1ea42a687e10ac60a142f08249048e1f7c2f386ee82b31e0407d80810da2048c39a809102ee05e411c8b6082471e0407d80810da206fc07d806f11c605e413982791b120b940b080e5048608d424487a10f8608bc04a86070bf6075207dc2ab05521f94160873481031e040bc808103ad02e603783af09c502066c185b90cee01bc0dd8081019201ec0e587b5128e1f742dc86770726136c26585490fc1020624e838907520ebc3da87dd09b6132c31c87e080df05dc0bc82cb03ce0b4c04080b90da20834102820900de1cd40ad8201189501be3b4878102ee05e415481d70bee01bc2f78065038a220c146828b0fc21534389406f8fba1da40bb85f70bde03ec389828b038a071c03784cd0f6a184c3f040fb8ed205dc0a6846b08da1f843ae828d038d02e6040878105a6079c0bc81230ea2080c10587690fba056439a8091055207542fe80fb01720194034806d0e261f5c3da4123859609440ad82d904a2048c0cc80810f0205dc0bc873501222d844748a86824700b409186ee84a30664040817702f208045b080810f0202440ac87348403008c11d818e82b302043c082cb13520b040b087e508de122424287c306da1f52040c2cb03f602040ac87e51106156a0a2c1450e250566165808103f607fc36881fd0ea208043ee856702c21cd4156876902b2039412886ef01ce05ac3d0828705060e443c8425183f607fc36881fd0ea208043ee856702da1da416c82d303ce0944091824504a6179c3ef424582ee05e43074123805600c409187ac82b311dc15686d102da1da416981e702ee05e412882450f22092c2f082c50b9e05242f88159034a02bc0e2424585a61da40f386d1055a02f4377825105b209143898d9f028a126c6d3800f02490916156816d02ee01a40e285ef1136091409487a10723083c3d44251851a0a2c3f0877b0e2502f60bb8179005a09440b581a5050e0a0c2f487910f521804107822f0f410206249849103fe1b4410087dd073607f43a881fb03b60b6416980bd1b3e1b440bb81790102003c1c88aa6817b124c24887690ea20b6416981e702ee05343898069051607142f980fb017a00ac1c8c02d024a1bba1b6c39103ce05dc0bc80950556075c2fe85fb0c1a1ab41b68d8107ba2d92417c42f0a2d1c3e04183a3013a15ba386c881068910862108870860b0c84182468d8876037a342c2e91a5119d61738a6882d707d40b5466182f2198232bc0110cad127e011849e808f05b4023466d8d0a28822bac0410ae919a60ce88fc8af3007c2bc4337804e0cda32dc63d077102fe01080be8cb3033c6094653923221e409488a48c7f13046bf4635887632da109cd2b1a9a084a319c1790c5f05dc625462b8412032a313c4830aa912a625886430ca2) (q (ReplayFast.packedGroup 6 0x56c0a4852318ea301c6438bc5079e04320a4c1770e7e1f4c3ce81590e39051621a84f9026305dc0d2409b816e02640df809b031a087a04dc1bd016e06fc04c806f11c60da410e4099800210d402084f9016e285c1a388e30016026c0aa80991a6602e424983d88173299c1c2409b8016000421a804109f202dc0378345068e238c0bb8273042a065c0ec8195129a076c091803503ce0b9413381a7013624b41ba893c813710ec62940998016000421a804109f202dc0378345068e238c0bb81bf037a05540ed814b112e0da4091894d02b6079c04c809b0262322463a8c87178a0dd4344814881330264249851b1176099c0ca4099942e0e14496842f06a60734168851a808302dc0378001086a0d141a388e30902026402080bd0016033c0a280b9037e06f40aa814b112e0da44a6815b02621094203823d043104c60bb809b18ea321c0988bc4813705dc04d8153037102e60008435068e02dc0378041001608541398481028a033c00488e30132285c1a2819703b206540ed81b7070a0b94185824304ca06a40658da70fae07cc0bb80b8808302dc0378040834b069c21d8bfb18e606945b241a782ee32246038b6f034b05440d3406f84f224ba020c8e3000210d41a281a5068e120405b81f103d6098c12b8261043e01bc4a680410a0a05844c9840683d702dc0f881eb11c6000421a8345034a0d1c24082e503b6247c0df8929041e0804037840483e307ac4718001086a0d140d2821b08aa08cc11e840905ca076c48f41eb84e61dac10e406f884e10944718001086a0d140d28347090202dc10d821f0ed609e44a68505008205840f58409123e009c0ed837a80830784020806e83d7008c08041a78e521cdc27b873e816f000421a88e302ee05e4627843d0876311405b8c46834b02f42df8420817b034c1e340b781a61c3204ccd330841011e069881d07f608fc2d689c1149a0412021c0bd08a500060bc81770002312a020c27911c6097c35789288003010c00082790082011c434816100f708ec0ec404780f615e4023407b8002123c02040478086000413e827904e609b402088e302ee01ec0e781b703b60b94119816b008e009c4f08d550756114c22780ad0132117c1b0875d16ce243c5ff4047800209e413988e300f6076c172816b036e010c13e8041016e011c227845101a616340d2834307520324065800f0b4d05ae0678236808f000413c827311c601ec0ed82e50466090c0db804304fa010405b844f08a2034c6aa826104be098c2c68d9f0a0a05ac1e281a506860d44256840f0852075c36c856102ee02e439787230d721cb436e86f908e607c40238143083906961c2854107421d740d3416b808601041dd840b09460e1402088e3068614540eb86d90ac207cc0d282ad03d61d8436487490dd60a340b541f38e621c8c35c872d0dba1be406b841c83d705dc20680930d621ad406b86ca83af05dc5b440b78466126c24e845b08ba0e141a1845301a60f146aa840b04c6141203dc8e3016e247c03d40b7800209e413988e3019e08ec0118101040209940f5407b80f602dc021800104f209cc4718405081608f46ad85050322098c2a987e880f7010c000827d008205dc24d84a308a20e141a181bb16d201ec36040b78086238c0bb818903ce02dc0ea83a3073e24b40f681770e661df4367809116d1075648f8384816f079c0c481770ee2075a021c00104fa09e4139804111c605dc248847b08fa11fc23c81d5088a02dc6aa8633008626640c481e704660b940ed81d783ae07b66008c8307c6316205bc001008211ec23f849504f2238c10781ed036e154c3198043031e00642b680b683db010423c800103da075406982730922367c23f82d9078a09f4288847b088a1254319804309c6069c3ae8a0f05f2169c34b41ed800209e413988e305ca06ec0ed863283d724943f441d5808211e423e863303aa079e11e850a83ab0104319847b11c6000413e8453015a05dc63881771906010423f8479031211ec021817703aa1a240eb4189819e06220ebc1770e661f043be809716d10756020847908fe11f4000827904e6238c0bb81b703b60b94121823303aa1a241dc87330fb61d9c3cf863d02ce158415684f71a621e8c131826704d21e3c3a786ed050e07bc12280e700660c1c5fb41d5819e0a2203dc07b0b1104c61e781308397350c53688b0838f00ec441400182f2000431741c5858e0b2415b8a5c834f05dc63e41a582ee1fdc3d286f50fe2039c0d24001837e077c0ed88e300020b9411981a7043d06e65b581511805069e00581bf03be076c471800105ca08cc4f08218834b13dc602400183961dac00040b996d20544600409b92821caa000c1bf03be010411e8587000227a4040c2a114b5000610e88b1037e077c020823d0b0e062c11d82d1017202040de8035053e0a84000813d02b622c428c813d034900060bb800116de31d46448c0718ba026c1f0865a834b05dc0a98c8082b705dc39d87190f9e1e640acc0db0819054e0a984eb09ca1e5209ec45b027a0f620a9c7a70a4a1f4a040c081037d05261e78652817306fc04080b8828b033c0af40bd889e11741a140b9837e0af4091804108fe058c33181bf057a07940fd81bc816f05dc23d86c116d102c615c821e814f028c2cb80a6808318cc02081e1037e01040f0801f0162) (ReplayFast.packedGroup 6 0x127c0a08a191402066c0b4819f0026003400e89b900be07440ba81711402033c0068d9101fe07046aa8221025e0a3413f41d18116025c0ba8171009a280424f8a1903360b7c16d802b0356149c27c88ff01061504176837b06d9067e24f8a19019e129c24c816f02e628cc2018993020608ac00e81871372179402f813082d3033c0b78173047e011c1598105043e28cc00e83db04fa26e4521805f02d1050606780251aa5025e02681410026025a0a0c14102cb013451e4141819e05d40b781730166009408183db028202344c2865702c905a621d839082cb25d41c884350876079c01e408d82de05cc0678025020602cc0ba81eb08260c2c04688c3058206dc17d83528283033c33f4097819e00341de802512e1013604b816f02e60134115810507b6108204bc16f02e6033c026822b0202007420784a70932264c003811b12ca127c4db810507b60c1c30d8d4d1aaa08842178d91075e26ca026c49f144a013417380cf02de05cc0b483db0206007404b883d046234ac45589be812f05a4026840f03aa188c34889e506ca11c40b9816f093205d40b282cd04ea17946938187039e07440e98097012a067c6c182bb0ff615640a18141082a20642b085f483ab017c49c4169809a05a40cd82a9084226ca026c41d081e0c0416981d5019e127c0b78173009a25944b7801d13de0aa2026c0cf093e05bc0b9801702060f6c026800f144a10be1548985058901360b9816f019e005c08183db093e34e402689b685a7033c253849902de05cc20182d312e90756067816f02e610841ed852709f2040c47f801712d2127c4b7805f06020b9c0ea896103ae04fc2f286751a4e02540e782ba83ab127c045817502e20b7c16680830a820bb40ea4421860e099c31142a9819e05bc0b9801d055208ac080441d881e10741ee8a72883b05cc0b780cf094e0c0424c840f0762100c081801d132608ac24f83070c3e188c6ae868b0b06107413e8d8309fe073c6938a2a881f05bc02380cf081e188c159801d0842099c4de442182de05cc11f810507b6033c10f827d081e187c6ae86230566007420e43af83820eba20ec9cf04ce2732207c16f047e05cc4568104881b275c09f899683bb10340ee8a1e867b0cf450c440d8336068450243d18b9635821dcc1d70bc90ebe0cd817a87230bac1c843ab83ae2432154c01d02ea05bc20982a901490e6e69881f287230be41dc43859ac21724113437b82ea05bc40d809311110db60ba8173104e215401688b6853f05d40b9829e86d302341a9c17502e217b443a882500d22392162c2e705890cf64be8321143d0c16136863e83ab07940ea42f9800a1912178c17502e202bc09f880a809b05d40b9804d009e066418e816885a7005c08142c5800a3562160c4990942113401e42bf800a29d2159c16f02e60aca15dc17502de05c4404809710090ae61ef83e314a90a9e153833c856708fc08042ab89fa1a2c10242a9839e248a153c62d044d0a7e00b804e8537286c21c8a1c852b0bac1748a44851b0b9c1748a2e800300042524131800204c2145c00106090a2600089488507000425440f3800203ca140c001147d09fe0008d3e84eb000444a42678002177a128c00114a5092e0008684849300042e84247800215fa122c0010d25090e00089fa846f0004428423580021a62118c0010ae508be0008570844f00046a34225800235b2106c0010b8108160008d4e8403000433c41f98002197a0fbc001096107ce0008d7a800b000400240578002015a0f8c0010c5107ae0ba816f1319037e00080de83cf09f44c141dd834606844ff41d980021a320eac17502de07520ebc0010af9075644681d5103e025c40a41d582ea05bc2bb41c786fa02920dcc43504da00f20d4c0250f6d069e13283d082bf10b408f40b181a60acc058412182be04820d2c47d09f106462a4854f0882119405e418d8c9e19aa0c4c19503fa065a0bcc55d0b0e120c27c417784c235520afc427085a0f120adc50503ce05662128a4682ab0824066411b802e040205dc41b006212e408d80ba82a709d410e4149829218d46554149887210f4660407780ee162203cc3a900f211ac1af41458536053204dc25b013504c6175857c821b0f3c48b8d50816f095c4418d771b05026e21388928083116c23e84ac8003238c000804104fa02dc04d81551b0607740868131016e0104000843504fa14dc3098344813702dc0208001086a09f429c88e30136051410c82bb037a261c0df41458082360c04d8041000210d413e853911c60afc0e3409b8136010416482d913e504c60bb8179188a10e4623410d808209f46be8b52813702dc020827d11c6026c0ef81db05ca08cc07dc21f1b0e086205bc041000210d413e80810a6d026e6c18041808200040bb8099990a10f46324041808202dc0378001086a0d1c2bc8099119e062204cc0b70af2026405b806f000210d44a68346813302dc03788e3000210d41a38a170136043404c82e5046601040f3815f09f20e14013819504ce04c204cc0b7000210d41a38a170136010404c834504e603ec4a7818d070a0034178892c821b076c0ea409b8132000421a804109f202dc0378345068e238c24884930912121c1bc809b04e6051417281db037624a444b8191041e04320a2c1e704660514131821a821b0f640bb8d9f03ae))))) (q (q (q (ReplayFast.packedGroup 6 0x5ea0d6c0a50ffe002c00382db02ea05c416a80bd09f208a417b82f307ee086c6ad808314e2015411581eb03de0d4c0f3833c82f7126405284a705b6147c00782d505be0b340bd80211b36156c281417b89321284228803d04da06b40eb869f038e27344e189c903a618fa052c4a705b6147c24c82cd02f600f405282150ab614120d6c295038e018c4dd40a5814a004c6c881e9092d029616d82df05aa08a410d823d035a08ac16680a302ea05c40b980a50cae07ac0f781e713fe28a44ea896f11de088c087883483cf0b54250854f05b605c416f82cd03ce282450a8a1113a2130402d853b027e1c6c12341ef85b60b7c0d682d50942153c0b88a5f14b229944bb89df0a76077409f886483cf0b6c16a8229014605cc334819d0386079c4f18a6b021e088c42041eb85b60b7c0d682d50452028c0b9824e814b0b5416f82db0452086c11e81ad045605ec47c80a503d607ba127c989133a26544c889a712c2088c0ce810f108107be0f78937028107be25084a707b20b6c16f81ad11f20b540e684ab052a055c1af83690376013419e81cf130a0eaa0f5c5d3017905ee051849905b605d40b882d509421144227812f01f6034c114821b1ab608ac00681bb00220bec17e82f506d2073c1a183c506c2067c1ed833d0d46265c206897113ae043c0bd41e792c2070c4bd41d98012199202ac17502e601543ff804e80cf028c1ef817502e20cfc1c8887b00ce20b20eac4c103ed05ee0ba817102e605ec419806d0ff104ce05182250b9604ca0dcc3df03e105ee0b88173106e05d40b9884f00d22002099c151026606e40bd41d3937610f44e641d1886e0afa0e3c0a3038e29140d98a56838f028c06f81d90872293a0d9c43d01bd06a61f08390833f0b7c16688c303c905ee0a88a51044d05a6262867a82cb0d84153414189321284127411b827e1ada07dc17502e20b5416f812f039901c66c1807105be0b340f2827d05aa128407d823d0a9e22fa039c07100e5028e00789f880e301c400a817502de244c16d82df035a23e204bc27d058101c60ba816f122628940ba816f122625f403880211186028c04b88c300421264250827d007a11340698d528153075c415409783ba073c0548a49012e2672054c0a903c62642054c0a903c6280a054c1cf012f06142f282e900ba075a038c00f13f225f4038809705ce05d40b7891305b60b7c0d9833d03ba02a441e8230815305d40b78d2b116606141b080a8812f025c052897d02ea05bc48982db05be06cc08d814103ba05bc0b98846828305d40b9882910ae00b445c411b801e129c24c82d509421014059850104fa153c29940a5894e12ac199409780e205d40b78913012e05d40b7891305b60b34007824104fa087c41e800b014a0d840f840ff84fa087a04bc2db059a003c1208097016709f46a14097801e23c415c89f480e325f40ba816f1226286413e8d83007a073c41e8071089228cc17581d70bca06140d08a3480e300f441e8499094211341468d4304560eaa026c49902ea05bc25581c6808f130c2db400f80e2033c24c816f094205cc007823f008e0acc0d481050236087c4ba801d12e20f6c13e8965089e260c21d8d7106c20d9c0a0400f812e01c4059800f009a09f432a822b019e087411088831b0607040e7886712d90136026831d01fd02ce026831d016603fe008829e81670bac173807112e202cc4ba400f80e2013418e80cf02de05cc0078527020a040c14f822b003a260c4b2816501fe25a20b2c04d063a149c14f807102e605bc0678103003a25940128971130205d427c82d30876359c1ee88a7012620b207fc071009a0c7414f805f012e1264250843508a2075c2f28d27039e06fc1368863070a2582007c071094e12641ed800f000e009400e801701fe25c42018965130635546a1805f044209b44b4816512c236444b681c104fd05964b2805f070a07c421a843d06c205061a38972801f05bc0b980cf020208ac00741179a9a249a08ac05b03ad003e04b8071009a0c740ba817312fa0a7c02a800f0332268c0c3805b0771025e24f8a2480e3013424f849902ea05bc0b884a102e601c404b803100661fe43fd812b025223bc40187fd022a265204bc04d05be127c16d802b0356025c03889ff02ea274c4778995022e00bc06a86bd107a0d6208bc04d012e12640ba816f02e212840b9883b025604a44258845022b09f40978450812f05d40b88173100e00bc418407384fa1162038ca0b107a01340cd82df093e0b6c01581ab02ea01cc01786bd00e101ce0b986df00e3075c06784a7093205bc0b985db0bca061c0c2822b039e06ec0e0817b044216b46aa8992809b033c24f816f02e601340b280b3004a040c1ed807100e626144de89b70cc219141c889cf086a2734046c27d007901ce0b28025019e02340064071809a022c4c2817302de033c0b2802502060f6c059807113ba0e4421a843b007a09f44f64071809a022c4c2816f02e6033c0b28025020208ac08183db0166127c16d82d505be0b3403888cb132a04c41c885e51a4e10ec0e78d83135901c604b816f02e6033c012810102060acc059849902ea05c425080af027e1adc40287f9101a08bc08a8117061616442cc880f006e01c4039838b03de0d241a1844d007a204419c820f08ae204c178828705b9013604b804d019e) (ReplayFast.packedGroup 6 0xd3402e81d086470e5c25b84dd0b560c8a135c41b04d5079e1f680a483bb03ac1e4416183ba05840f3439b88ba11e4052439588ba11ec6ca4391982e308c1b38b5e871711ec221836f01490e161fb83128707123c28543099ab608f4184437f816602dc5a94193804e064a145c2e705150dee1738246857b0af449841618336068c5e4410582c204120eeca9903ba2a3a0f4c37b03d22aca1bdc19b033a2b521b6cd1717da0f3c67f436981a2008c11d83658612086a1afc37300420ca418a435386a2029219ec2eb04010a8e06882a280ab0bac02a43399aaa0c261268d42860f0b9c0fb407386de01ca16ec5090a0a0ad42c5424d8312065c4f0824c855f0a4401382af03120b7217ec3c9078e0bc61f883d701490ac615886a085cb0f3c111839485bf016c1c24083810620e404242dd93c2028a0cfc4c5033d0b6e00e8d52813f0e8c04f42d78012001c16ac3f700e90b4e2c0864b07c90b36175823082ef10e41db806305d60be2090c121085a35bc0bb42c18c76190c6a6866c857f09f401dc21d0076087a04fc09f1ac900ee12b81bf007606f2107c20f117d031610480c4831b143c276818d097d07ae469810a8157104c0f580aa8577191c25f42b9804a0c5a159cd4b1a1d0a8e1fc82a285631904100407580ea0f22154c2a718460fe465a42a787ee0fec60642a38792009403a429f88f6002c003854105fe0e7c1bf8217878a10fc07340d5842e03540de421588460c2c10a41ff80360cb418b40c983fe032214dc47b070502060408548852b0f5c1e0828d06160d146da428d85fe00241e3426b896609ac289428786060daa134c47507a5096e13484331b15093e23183a50149093614882b10145089e1ea80a4842b0e7c19941ef85ce0e6c46341eb874605520f4cca30346312a0f3cbb703422ef20eec19d1521074e174824680770adc01d41c78ee2289c23d80a48207040c085842d00cd06b623682a31b3d06a61e28da50791067e21b823682f7087c10d82af0522028a0bac05f048d003e0078870816f003c05b40b9801e02e2056c00f015905ce007824c80ff003c03f4171801e29e20b7c00f1b45059600785148293003c4944141801e1fa2099c00f124904be007893c8257003c4ac40fb801e247a01dc00f007503b6007856a81d7003c2b440e7801e105a06ac00f0aa5029600784ac8147003c1724041801e0104050c50b151a140a03ac00f063611ec51383c51aea29da039c351068501c6081806784b60492026c32d07f20c6201ec2e701d500a61748164801f028c00784a7093212840148073081601c4033845109f200f45208a2f029228cc03181a8807b1264250807100ce114401484a7001e01cc205803d09f2028c15c826d051a071c03a806700e60a3424c84a100e2114401484a7001e102c166803d09f209b40e380a305720b6c0ba816f02e205cc0e989130482013416b886a809b019c039828d0932128403884510052129c007840b059a00f427c826d038e074c026801502ea05bc489829b05b6090405182b902e604b409580a1112220fc40b802f045a260203ac2cd00e21264250806708a200f401484a7001e01cc20580a305b605d40b7817102e6216c453887b01ce2444120820f1226240c06a89ae80cf00a40b88175025e01d44d5806713d604fc02d807314820b9c05282270b92129c007849908160b6c0b782cd1226090427c8d43086a09b409c4067805205c40ba812f00ea26ac0398a4100e229ec253800f0932102c250844f14aa05041a3843b00cd01d60b88175025e01d40768029094e003c24c80730816028c0b7817102e6103436d86fb01d21c42076c07302e205d40978075132e016c0eb807300e201d452181d5147501d605183e3107a07c41b082e703ae05c40ba812f00e20d1c1a18435069203b403884a105aa152c113859b03ae00a4253800f093201cc205817101f627b4537813f00ea21f426481f681f701c425082d50a96075c07d81d513c503ee24c82cd005201c42ac84a7001e01cc2058171027e0e1443f852510f903b64d681d5133d03ae002857a814b26ac4e589eb027e04ca050c0a305720b1203ec31305de0d0a039c17302ea195c014800f094e126416d82df00e6101c07581ab00fa029405080a281d7126400784a7005201cc203817502de12ac489892d0ee20e0c03882ef028101f624c800f094e101c0b981750cae0b6c16f82cd048206ac03e80a583ba25dc4b6819d12dd01f6051816f02e601f2050c0a101da03ac21840a1814605bc0b9884901ce222a039c2db05aa08a406981750052003c16d816f059a22c46aa826d045609044898027001a0bf41e383c5086a0f6c0518543138900a616d82d5045200a45a98072812f1124046c0bd05ee0d12039c029012e023403984a705b608f407d851f0a0a123c0de408d811a00a204bc097005101561cd83088053028c16d817502e20b540b980a5000e002c3ff817b025e03ec01481ad045210d4458821b1ab609b411581bb039e028432b8055002a0bbc1798343078a0d841ed819f0d46150c4dc419f8146243c4db40a185b60b5411482df059a07ac0f781e7144627fc51489d50386088c42685c4805305ec07d80a50016001c007849905b60b54250844f02820d1c17781bb00aa0284114821b047a067c014417b8932128422881ad052a)) (q (ReplayFast.packedGroup 6 0x31a40e18b2c883b338463081c3164d101e3e6879709d61fca1fec409080e0ff41f883f708920a5e14b816d11090ff62048407017e0ff403981e705d63434685850f19fd0ff62048407083a0bac03983fd014a12141ff87391726054461543fd85d610240398407083a079c68683db084e0fbc00486f305d6342c67f8c2b18e234bc6508027001a2fa4008810f159d079e1fe81e6883b01cc21280a508f2003a20dc6cd09d2139436288bd0dad105e69d8bce882b0b9c1748bcd1636051c207c13f0df510261da800905d60b9c0b88cbc88070b9c1758cbc87db0ba4175834719b50d4e1aa835287c30d0c1c5834485770d0c1a2836f073105f61748ac9158e2b0428787cd0de6035c38b8461017901b6174806d15522b24563817d158101b6174806d18ce31845fc8c690a1e043c379406d85d20f840368c21183605f615d892680db0ba408789550dd21b7c2c981550baa1acc0be892700da2caa1f0c2e905ce0aa467b894312a90f3617482eb19b507d609f8bd881770b9c37e87070e2e1bec38081f5012202ea1dfc10f0d6501a61df806900d61d7a1dfc70900da1bfa1dcc39906890ede1738cb08577143c15d43b585ce0ba465843af883e0fdc0e383c48523087c148821a873311141d7437d87360d1a184c1a10bc50c0e06782be85f30f743264047808e0f342db421780120be41be82ef042e0f1a17cc00912a50bbe699842901490b965888afb15c22cb4171c22d0a850b5602f837a8147076c13980a2838f009c0e342d3844208ac6aa42c7898a08320e5c21d043e072c12b82c704510b2e222843f044e23fa161c5a90d4d0b0600c830885070ba41dc425582a216f20c8c00905a9054e0698191053a054a126c3dd04230c1c32189ce83f71a544ad831a83d30d9c17141e387ba15ea0bdc4c51a3505de11588f302fd05d62ed85e5169504b6009835b05fd048e126821a823b109c1cd40f188e20c0c20882d2816b096412f8d54814f0b2c0534035804e0624004817b13c2086a004c009006a02d45e0403581e2130c01a80090a7a319408e8d83038a076c0378d870431043619583e7063102d605a800916b102d605a833505d605d40868034816b00d400480b5011632041e78177021902d6004812316d602d45b1412380123194640843900be0bac17c8126806b00d40048c58821b002416140f198fa0026004803517aa03c401a80090cb103c6004803519a2002401a8dab044603940788009006a002c1d8812d033204340ca8233047a084428c840919a6143c1f08904821b04b40ce800907d903c601a80091989029e10480a681df03bc07888eb09d623da078c4e909ce23b2077c8df11ba139446d40b5879e05da03fc06316e1002600480b502460bac03f81e31056075c2d0820d008e017c077407f816a00240ce812305d620ac0eb805f00c604b45d1811d19e100260788ca5024603c4005800904aa329c5e58c97025a19f419681e8801303c465380f1179603c408e81c50016048c1d88009073204b41118123079e02d417580f10016068c03f82ef06320f6c16083b480ff0edc1ba807f023a0ec4004834505fe10d42278461065a043420740b581e2328c09182eb03f6344c5f58403079e14d40eb822f02ee2cec2ed85b119c20d5c05a41fb83f6047409180f1038a0a0c166c4c11a350a0e175831f172d07ee6718283024703c4091811d01a6336c6508cff0153018c17480a88247048c0698b92824703c409141c59b06220c13e81fb038a0792091c2cd0246034c65081e319fd0b360698d0a82470204166812301a632846878d0519fe06743b5853b0452097c3ab42cd81a63284159831e8247034c6878be91a0a14ec111879a81e315e46c380fb03b6077c06980cf0246086404080f105d62e4c1668d0a81e3361c07d81db03be08642bc80d301e22e4c1598174859b2fa46158d0f1a0a088c0a8853b111d03c66c380fb03b6077c10c80810016034c00483990af2048c06781cf05ca0edc1ba807f06c20b340788057176903c60788c3d186e310411183cf077d0b3619a80ef17462e9c1668b9a85cb073c229841505ca03c45d18ba71736088c29d843b120d0b9661e8c3705ca310411184390a76241a172cc2518423074166c53b08760b92078c05f0016015c1408361059a191418d831707b60c7419689cf01e221cc56e441597ba2ed45f78bf316aa2fc421c853b02a222a2209c26513cd0866441827d043208cc11e88bf01461514337440f8ade29f2206c35d05fd101e1aa8d448807018c02f840319c106b63c9878d0f161b9426580d70f3606b4381440591321c9418b40ef806a2f740778bd4880700d4661811d17290fb601a8c8e87cb0bac0ba428389860a0a0e9c06303a504b611189270bb616d432183cf024e038c096813087a70ba4031823485070bac005828287830ba403181d6877301840eb43b780160c5c005831b068e05941a143af887e0292126c24d043d0eb622e848d08a10e5624088e6849f11ec12783c50729071e22d899b038d0e664118858872f068c0bf40ab803a02aa135c39704d50a1e238828683670ba40d9415b847a056a05dc3990175071e01381c6809b006c0264047866a011a127c429049d0eae2ed866c85130b9c1444049875a0124315434d875a031a078c10f0016164c6c989550d4a03c20e8c2eb0982) (q (ReplayFast.packedGroup 6 0xac024806d066e06ba024c3cd01820f5c24e849100da012405d82e905ce32dc6578ab501de055400483c7196601941998d5f0a7609aa060c2e901820b9c1e6802b00da05146068ab5009202ec17482e7195e095c65b414587e200840b98859014903e607c853b19f6178c64e40f999de178c64a40db842a308206cc2e905ce03e460640c180560f3405d82e905ce0fe4068801d196e32bc06083d71966151c5e6853b1aa62c6c0a38112818300ac00e83cd01a2030424e8d5305d20b9c1e683f9195e02ec65b80491966151c29d86f70fa22f3406b80d90e3605143cd40c185ce01b417483cd07f202ec65b80e505520fd40778bcd19660ba41738caf03322c6c62889f70bb2193c29d822309da32b2027c011002a0cbc060804e80db0044015804b801234e2024c265084e04941e681a707f6012402582ae80930fe40d3402b879a036c1f383f900da0bc40d3802b0cae0e8c0ff402b81b60f341f3806d05e20ca41fc81a701760f5c2a3802b00920ba4062815702be097c130826b042a043c4bc81810de6143c67d853b19dd09ae37b802f0f65098617480bb15962b0c29d8ac912f209dc560425f85d21b5c3598215021e2b2c29d8ac2842b307429d8c2482af0ba45c48ac7165607d405786b280db0f340ab806d035b059405e415f85d22f6c5f18af1152a2d3c29d815e80db00ac06d8157079a0ca44178049025a0c741fc819905d2069c0368bdc82af00ac06d83cd009204b40628157079a0fe40d38007001202ec17d8317078e25e40d78d5f031a0e840d6418d85d205fc0c0818d0de61b9c25986f0831b0ba40fa818d0f621b543dd87e7005e132c561418d89ca06320facc21158e043c5ef418d8f9612cc3d5418199d2338429d8ce482ff0ba437b87f30dae1ecc3f5802f09662b020abc009025a0bfc0d785bf0f7a0e740ab412d80220cb4130800905fe16fc0ab40db80560f340cc82e905ce32d409680db195a05fc65982af12f2143c18e804b0f9a1bcc0c680d9179905fe17482e7195e02ec0bf8cb681b704b417482e700922c6c5ba8caf017632dc55a80c5015e036c36b817f8a7632ca06dc6cd01760ba4173854d0d6e2f3406d80d70d8a1acc12f88d0825b00ac096415f815e1b5a096c2e905ce32bc05d8cb7079a32cc29d83d70a8e0abc17482e7196632d4417840a8223088c0c0402b80920f3405d82e905ce13cc1fb83f307f60fa41538cb7195e2c6c09683d701f232cc0528547179a069c015853b065e1bdc3d9811103320ba417384af0d5231443f981c313ee09ac26985d6825b0ba41738049079a0fdc58d8caf017632dc1f48cb30d5214ec00483c718a2357c0e187f30fa21dcc2748203039a0a643cd4113827e1c6a061c151081d019617482e7195e32dc659853b0dae357c05e4049879a02ec17482e701860fdc1f983fb07d20a9c65b8caf16ea32cc29d806501f203bc24e8547009103be0528333081901263e8812d042a012448d87c50dae03bc04a82bd0f0d03e617382e9156a32bc65b8cb30a760f5c0af854703ea2f32032c2e905ce0f341fb8caf017632dc1f983e9196614ec15383fb00ca00ac07c83bb07ae02942a38bcd034e0e241ad832f0fc61bdc3df87b30226115c1928625069d03e617482e7195e32dc659853b033212bc3548009078e314421a8d5f0fa21fcc274817f0bae1a6c29485510a0a08ac47d82c11915030e1e682e301f2030c14b83f507d6034417382e9196a32bc05d8cb7196614ec20380a5081a0c24417845f081709dc6564407865e0aba184c3d7078d0a5e17382e9196a32bc05d8cb705a2108c2058cad092220bc14b40c387ce0fe41f8832d081a029406181a70cad03e61e682e905ce2ad418480f885c70f3401582e3080e03e620681af004e03e2206c01307ae103207cc01307ce0fc405280f90259101e1718309861e0b96009816c85c700ac05d82e905ce32dc6578cb5195a0b442118333093a25e414bccb30a8e0a5a168c3cd055f0b9c1748cad196a32bc05d8cb712f232cc29d850f0fe6357c2a3846508d20a3214bc53b04ef143c3f942578a8e32cc5e6853b03eb043c37b41ad89c62364105819282db002400640bb85d60ba41fe80bb19b505360a687e70f6212dc3aa414d829a1d142598752829b12e425a87ae817710241fb80bb093a11040a68465001203b20a6c53702da14c2077c0ef01261b5427286d681df1ce4272873c817710241f383f1014a0fdc1fe82970176262c0b688ae817710241f883f7052e054c299827708120f9c1fc83db07fa0fdc1dd897907e20294194812d04ae0984429886904da10d4174814d01de001c013802105fe06bc17282d1075202ea077c3bb08120fe41f383f1014a0f6c1fe83f712f20ca4096825710a609846c58869035902ee077840708360abc0db81f501750b466108cf717120b8c64c41ad865204b41748859080a0e8c1ce81ad19e20abe0a682e901de101c20d81b7039a080c28780bb165204fc5f041ad85d233846728c6117b2088c0d642618652006c509839d10b1095e17482d905a213840e6842101de098412b825f055e014c1848c1b19ce1074649822d0eb10c261748429085e31a46228bf906122aa2217c42f038633bc64a8d2f183910be57d8b2d1a5e2c42214c76d0ede12d43a0442185d233c2077c2e901de101c20e850f19de) (ReplayFast.packedGroup 6 0x1ae1ea832b00120bfc0038d74802f005c03984de802f005c0e7806b00e20d7c26f406b802e073c038806b004a006c013858500f30ba46718ac5192e06845c381af0d7a024404a87210e961224058816280e30ba467183db003a0fdc1fc819319e6307c64b8cf11a5e3192035c31b144e052a021c0710215005e17482eb19b600543928342802b010c17482eb19b6005c0a0801709f2005c03580ad008602f423f844700860b9c1748cb7002a15046598b75146228b41758bcd195e357c29d87b30fb21f1439e838d0126054407886d7028601e438d40bd88ba04bc0048d9c80d702b4174804305ce0d6c58d83a9073a125424e801516ea2f340a3813f0e161adc0498095082a234c380401780860ba400a82e7015a2dd405d801d02ae32bc65b80bd00d612741d485471966036429d8ab50dae1f1442e8093002e221c39e40ad828a02b405ec3a5017902b600a80430266051444383f7003a02ec174806b093a0e9c4bc8547029a2e0c60d81810159055e00a8043073a0e540354155829a338a0a7cc231836143c6104145828a0e74021801502970a6c27c41458626050617688fe8267186406883f902660bb412783c28267009418c412f88c6089a00ac015073a02f4097804305d20b9c47f846307aa05cc6584015802a04be02183cc825305340a2410f821e1b7a06cc2e705d202ec65b801d195e32cc2a3853b02810056094812f02961024097814b074a0d6c24a838901a616fc045804308a207641e381331a82005406c414b892a0d7c01083f910c105160c0817e8267034c2df804305d20b9c6598caf026602ec00e8cb70a8e014429d8ab502831b5c3d980310ead04ce02182e905ce32bc58d8cb3146228b406985bf09f20eb40a98147179a04fc38587110e0e1c6c2388411050e14fc30a412f875204a609788211a82008400a813311fe0f540944133808602ec03580d9035904be06985bf00860b82094c04309f223fc07580d881cf034c01d40c185d62ccc5c98c2b0182050206bc2eb184e2e3c5668b2f02662f92061c3d50731010e02180d7018601f2021c0c301ae010c1a882cb068d010e1ab82eb05ce32ec58e814505d60b9c073843519760d541ab80c301ae0d24257812f0a42010c4af847d08fe053c26b87730e7a19c40a5869d0e3604a4295414f85d60b9c58e8003179e051c09f8d3b0e3e167429283d0825f0b9c1758435163a0ba400184af19820c0c13e8c0f028e2f3c09f8d3b0e161c44382859d0b3e11c42e58673026a135c26a82a502a20a141c782710c160daa073c34701870d5c0738491025e035c061814705d60b9c65e8b2317aa254409f854701561c6a061c35701ce0de42448491025e0bac1738cbd16462f545be80d1028e030c60941458386314a073c0d7067e0d4c07382e705d604bc65e414182a21aea099c0af077d04660048118825f0ddc1ba833f073a035c1ab812f06a624b40738009023204761758cff022306bc06381108233006c6b5411185d62b3c6508b33172602bc0d086bc81cf0f5400483c281af0d441aa806b01ce05941a340bd80d6059405e835501ce0d1a05ec06b01ae0b9c17482ed02ca0bac05e8caa81af01ac1768165017a035a077c2e90e9a1d5c3aa86df09ca07d206bc06b061605941f6406b85ee01aa056c1510e7901ae0358009015a283c1e383cc815b02b406b87bd00d6002405d82e905d60f6c1ae81e7062e0ae400d80ef078e317c66b8c9119be337460c8db10bc503be23c844b07ce0e6a06bc06b00120ba417582e719560f1c15783e9073501ae0568349003a02ec1ab835501de00ac1a38399023a10940a3806b05ce035c0dd88d9029a315458f81c31985035e17387630e821d943ad876f0dc21bfc1c68253097200cc06b811881df02b41be8425003a0bac26f8136815b007417582e7090202b40778353084a04446298311080a0534636411189020d4c212811106ae0d2400e82eb02660c442028137829a33fa099c2eb05ce12bc58e8cb90386053426c82070a1a1d6c25c876e8223007417582e719760c44202814d19f903be1e680ad815a117405e40c585d231ac5fc8aa918ce2eec08786f70a76318a056c481014a0f9c1f482cf055d01ae17384af0382081c0a68cc919862f446638c550a76044200ec06b003902ae66a8ccb0a763342036c4cb0ed900ae1f383f106a600ac1f883e706a60dbc18582f107320a32015c07307320d0200ec01d005600240368311001a00440d780fb138e00d2036c12b015a006c0d740658012004c00683111265007601582e705d606646298cbb003a36a405d80031b421204227834506920d5c58e89f70386176c2cf8416803b00ac17582e700ca00740368cbb05ce0bac6298c8d0332000c17582e71a82004c0088b1d179e27dc0e1813f0baa176c695859f0b9a061469d81cf069206fc055834504da053c21a813680db019401583ef07fe0ddc1a98342803b019400e82e503c206ec4a783b280cb100c01282e505d62ccc01583ef07fe0d4c012806d00ca0314008816c818b0bac68280c501821b1c26784cb0d7e1b5c10182a1039901961758065018a1b4c060cb93015e2b3a032c7b9065a07fc509886f07b2119c03286d280db082c270406b81a60126024803a80cb01ac38a4049816a09cc13c8133028100ae1e6802b07ce0fa421182d08057)))) (q (q (ReplayFast.packedGroup 6 0x5c035803300360bc41f880a50176000c00e8051005a047c174800905fa108428b845f04c203bc06281a319c5006e01980bb07b600bc00a801700d6000c00e8051005a047c174849d06521ef421085470a2e01f413080c50036068c07c8756806700bc0198329062500ce00a8017003a000c028802d00d6047c28b802f0ee2137c03e814d05e623fa017c017008600bc01940438066005400b829508be127403580eb07ae000c00e8051005a047c185851709be06340a6809f032601f2019c015002e01ac001801d00a200b408f82e9006602ec1f8830b0a8e02941d183a10a2e04a2019c015002e01ac0b98003005a145c0a58031802a005c0358003003a014408f8329074224b40a6807c805b00540018017003a014403583f9004a00b430c84890062289c0524031802e0fe4017c3d711fd00b61fc80d1004a010a00ec01d121606bc04a80168037000c174814f01b61fca00bc3cd0007000c17382eb197a005446280730036005c065820900d9005e00a83430036005403982eb00060dd400b8007004e0c3426f82ff035e0474699816f085604da00bc02d06ea006c00b800300620b9401788d5031206d41648413020a35a40604031802e12ec017c01b006500b600d801700e6000c00e80650976047200dc01b121600740408044802f04640018031004e01c417280c7002e062c01782eb005a1af467f81a318e100be1758ace805b0bac01680af172500b61758b32802f00c4013807105ca031c033802f03f60bac00180170c9200b43c486c3125a1dfc5c98acf015e147459b84f50f0900ce1728052805b0bac0018017003a019404d87430dc62b3c01680330d860d343bb4067847a00c2029c00300e60472018c07700a60114001801500ce00c415b81e500e604740e4808480cf000c003801300e20472018c077002e1b0c0298743008a0bac0018087006200b43bb86e30656019a043cab1159a06745554053803a014a03bc06d003a0964104890b035501b600a8081003601dc0368073018d01de04f834280db020400b87431266006c2c280170f0601943bf8007005e0054173836f061a1c3c3bb80770a9a1044036832281030b9403880c90d0101c61b78858805f00541a1802f002a01c4003830d05fd01c61b783fd0006005448582e5023a24b419583e0805f00541a18d3306de0dd405c83fd002a0d0c1ba836f05de24b40178345071610b400180250036027c034811101ad00be00a834506860e2c216837506de0bbc69983fd0006005c3bb86e3005e01c4003801b0e1e24fc0df407180060ff400a83431a660dbc1ba801705de1ddc1a2838b085a1b8c172802f802e1dfc17580b9004a006c0ae80c70e4e1b0c074802f153d000e001801500e101a6009808280930ad42ad4003802a0d0c39280ad010200541a2843f06860b9c00181bb037a24fc024895d00da2c845e98069023501b600a806d010e133426887b8810f00543df84cf0fd501260098086800702b404082e7038202c462b8a39199a333c5e982230c3a176c2eb85cd0d3600541a28435002e000c25780d30092039c13681b7052604ec09c852b0a5a1de43c187430eea0ab41478393011208a413187848163005400b80e7036e1de43c384cb0f05003e00780c301060e8c1a1400f87aa0f5c00784f881570bfc1cf821681270a6411482d9039901b600a877300da1d7a03ec2e919262f646308ac11836066c087405180d600440ff832d0036014400483a301260bfa038c06b0575014e48581ae802f01c40298017002a0bac1738cbd157602c403e80bd0a5e030a03ec2e715760b9c00a82eb197a01f405680ab0a8e0b9c62c82eb197a23fc00e875703463312058c2eb05ce32f4056801501620a3417f843f0026051c2a380ab1646044c5ea40b185ce0bac65e80ad05ce334462c8bd504460f2c05584f1198a1a1c2ee8396815b00542e1407180a6005c00a82eb05ce02b465e8cd100e2284c62c83cb00122f5449382230bb2193c2788171015501c6173801505d632f4038832f05ce005417583b9197902b60cc8017039e0b9c4748cc5191e067462c407d887e0a541a0407187aa0cc2029c3b5002f005417482eb00e2014c03e801719b501f6195801b1336284a00bc01500a60cac25181cf00e202b400b80b1125a23140d7814d08560bfc009811c80a701c400b805301b2002417a83cd1b3201f206cc90b015a24b40d7814d0012291c28f807984ba086a029c071015a005c00e8079065a014c084814c80f3073c038801700f102f600a8344816300740c980bb015a05340588611017902c600a82e905d633646488abf03421d4c3a384cb099e1d5c3a082a10a9101e600e80ad05d20bac058840100f2053412d8cdb017b00740c980ad05d601946508acf03421d1436f802f0d021af203cc30f00f102c605682e905d602c41858cdb002a0d0a058c01d12f20532056c2eb19fd01e600482f5001901c60e7801505d201ac15d807106520cb400482f305460f141e380ed003a0fc41fb8d5f0326029428b807919c5025627c81c711fd02460688025020611fc01f4079823e03140778161034605f2038c01500d60aec00b82e900120a8c04880070042006c01382ff035e024c03c8313070a01c203cc3a300f1024e17881dd03520c4a048c01500d60aec174831903220074038c97902a9) (q (ReplayFast.packedGroup 6 0xd4048801f16d20d9c030803101a603ba00fc03101a616bc557801f006a312c5e080431802018c04d8593007231e2021c0310116007c01a8091066a312c6428a0d01ca0404586809900ba032409f80a504da09bc04282370c6222c42d985cb06c60cec11080dd026a0d2c0718419027100d60188301006a319200fc0310602010c0278c65003e2da401f806106ce07b40f8401f8062034c18085af00f62abc00f8c0103da2f0411583d2809f00c418080348087034c07b403f81a6115411d8d43052226940b58228803f007c0f0818f016a029c0da403d80c203b41224031801231c401e8c65006230041ef803f16d20d9c0308169190a03fc1158254807f0f7c15f85af190a2abc484863d1a621a9c63c403198ca00c45b48043190608fc07f803e80870f7417c861f1aba1942018c031189616bc16d8aaf161a017404d812f18f100c611d803101fe320c64281e900f62da201ecc7106020cd400382bf007a03dc641403f98ca01841b3819f190900f6087853d00e100d6073808d001e09b421a8bc101922c32003c029000d00ae1ef805b007900a6028853c802f01c432183df0d560152003cc6518f2312c0148c5900a232140038011077a30041ef8210800f0144642843b155e0c842778c010cba2abc0d08321002e073c4a780071a820b6c4368b0d00b6026a003caaf16d2044c58683571266354c1a28a61000d00a60148c64801f0d5c009800f015624ca014cc7100a232146408c7d0a7601f434e80e70fda0232010c321058900362618d048007000c010800d07f223fc0148377118a0bb418a4029801a00fc00680d1057d003600180210322000c01080d30056354c01a82bf001a00a402180cb01d2338c0848b288087005402d8b171612010c53f40298056000c0108035001a018c06982bf014209cc13c80c705b2354c086809f00ea011c17e80cd07e210d40148860801b003404a403581a6000c0108d53005604b419683d707aa04840b9804f02760c52006c0d30006008401a80fd0019005e0d0801681d3024463240cb826e325a056cca5098232a204fc021025101ce02d8014809b011c065401d80b20052001c02b003a000c5c3401d80560144001804d19e6000c00e8051009a00fc60f8183014209b4083811d09f10076001802b18ca00ac0018301003a0dfc0268c9b012a0504154402b80e600ac16584f8803b000c00e837f007e03a4604401d8266009c19c822b06d2007404a83db00be050404f85a3015904ce27980b2823f039c08f808c8257189c0d2855481d3017c02985e5192e08b41c38ce280af04ac07d836100ad032e05c8080818f090434740a181a6072a03fc8871ae60f22026c0090141000e1bf833501a60284001807f03a5000e00180e9098a348a001c04d0006018419a80c7007e168c00a40038496000c64240c7845a092c00182830bca0e1c68d4091898a321203fc4c5174d01361bf8335008e013401380d3024608ac04a83db05460ebc099807f012230fc056c0cb187902460998063009a009c0698123045602541ed83af028202445d58b6d015a031a048c0cb174501fe01380d3024608ac04a83db05460ebc03f81411876032c61c407f973e032c5ce404d86fe01fa01fc3f911fe00fc470804d012101fe0a1833500fd015e0e78056828704dc00a407f80c201fa0a0c027012a0ce41ed822b0179044e02c8112801f004c007409187f20242053c1fd014d028e0ef80a282770f54178412181a60482003c0070e1d04e60b38268826f131465441339946034c0138365045602541b483db186202f45cb409f98622b5404f8bec825f0684190886d1a8104a61b98858824f066c493411f84da047621a80c0820f0f6c083411b89862e6a08ac10519fd044e0578321034202264b5808882230c1c087c6430c420f74692410b96ba049a034c35712660d1403482e4813b06744fb406785fe10d40334069813a01a206dc0db030d01ae0e1806a8213016c0814107845a02f2082c05f0207014c415410181a20b6a07cc00901ef08f410d821f01be098c13c80a302923632079c4c501d100c601180cf006103c61618682803b009c00e40ef83e203b644e823681d708f407f400d922607840d882090aea0032074c061002902ce0a98b53041e02ca050c3f7083e0f141ea88e108fa028206fc2dd043d036e02985e4816f070c05b406d80da084c03c400380060b1a06cc0030561035e00183588197000c15540c980060b7a063c00303a9031600181148003000c00040c18006037a05ec00301e502ee001831e8173000c14040b7800609fa058c003075502b6001858e814b000c51b409f800608d204dc00304610226001822e810b000c11240818006083203ec003040901e6001820080ef000c0fc4071800607da036c00303e50016001800480af000c02b406b8006157a033c3cb0485010e001820d0bba066c0bb804280cb000c31b40538006075a028c045001209f405b821c805f06740174045801203fa021c19b005d010608087f5020d00ce19081ee806308f4091402f800603da016c4f90706350a00ec0111041006e5cb8ce306ce331200bc0030b4900561238003802a0ba400183b6802b005c00a806b00360fdc16b82a3003a0ca41c2800905fe00c428f891d00f1007600b801b07ee00540358009083e01041e2401b802a) (ReplayFast.packedGroup 6 0xc028835712660b940098345061a04f417f4007800e00340058017002a010c55d400b800e00c45be4007802e007c18080350056003c599808d01ce10d41368007008622d40058275018220ac57f4007803e005c0288039002a1a6c5418a85000e2a02007c00f00ad00d601580550042005c00f83b1060200d402b80411679015e1ab8933002601a44b14035802e088c1e780b1004600d202ac021003e005c0208035004e344c1118022804300845f6404f809e012601f800a8077005400b4021802e01045e04017802e00dc010824b192d0086010800f0091008600b8ca7004e00ec34e80170092025c65480c5000e2c52004c009004100b6004802c809f00244fe40498092005c6504049802e2f2c00482bf195210ec024401b80a2006a026c0091a9100ce08b8032809300f46534047807e2e8a022c06300b62c6a018c05f00490086010803080830084036403f804202ea01ec021049100ee010807c8073008403b403780420202015c05b005500d601082888067008403c4027804201c200ac02100c9002e010801500162dcc00080d3174601e46a68927004e2d4200ac02100162dcc000819d00e2031400a8ae500c6003c5c1402b80420dea014c063004b0054010c017006600a40108025017e323c04b8ca1060601a4605802b162d00a60e28025802e02b4010c021004a00cc014817500a2031400780a4804300d40128033005205d402882b30262017c04d80bf004100d60128033005205d402882b3026209d402d809b00d20292012c02500a2026c01b84c1006a0094000805f0206344201bc051004a2e9c02f80350002040c68d403580a2005c056402580a2010c012403380a2011a012c05d15ad006e00d801d004a018467a4025803a018c5c6401b8036005200ec01b17e6009464280bf168a00745d48ba1044601aa012cbf3190a000c0048d5301ea009468d8d0f1a422b6c0708c40803700cc67a80bf190a026c082801a80673214054817a80630cf46a68026805f2fa46858127159d00b606d891501ad009e0ce8177005d008e1e7808480432e6466a401b859a345200cc017010d003e001800e802f15e40054007811a039c21a830480032da400b8c7100a232140798c65000e14f401a853d000201c2003c00b000d00060008b0c802f000c006c01f18b1002e005801f18b20024006400b8016005c04f400b802e2e1c00580190006003c25e4019802e002c04b809b06f6000c5be40178016006c00c80d3002e0dfc01f8c1f0b4600f200bc00b0036006404b8017188209d418384c1186d006e005801b047a00b41f9823d1a86034c6ad80eb0092056a00dc00b0042006c00c837f017218c4691808919e5006e00c800b00060f8c00d833506ce19341c0861f0b76009c09583e31352008a013c00307020f8c07280d304f601fc0bc802382a20dc4451889f045613dc6aa83271141006e00d8ceb0043047c005401b8016006c05980471086006200dc00b012e00640058003001e0f8c00d806705a9006e04882d301790066010800b00360064069800319a6356c11e80df02b200b200cc00b003600640018cd5098a000c0d9826d1a8622c41158221017a0f6c47f83cb19a203646624019803200860058003002e304a00dc37f001500660058003023e32c200bc0cf0476008c0cb819500de03540208413014500360138123046603ec051803a8017005c005800d0b8e0052005c01700160c040288031056600640398ae28033017c1598014802f002c01c801700320284049809f171609345c640198126013200bc00b003600e400c801100a20b941de8016803700e400d4017804200cc5af809b002d00ce0198017002a016458240338602025402c80050af60f7c61f402180ea0c0401880568037002c022801b00422e9456c804f00e20054141803719cd00860058021128a2e5c0198a8880430f7402f8054803709f433380210036017c0318b8a80370c0403d83df03720944041801b06422a2a010c3dd0042017c03188831512022c5c1402187ba01545448021172d0156122809905890116005830100a200c40228ba506022b6402a801500b200dc04740558602015404a40758136044202bc1e3021e001402c80a5060d01160f18111000a026c02c80a4807308f402280f88017002c5be800b00a200e401382e5097900e604d8014801700e40058cbd19aa2e641f240398072002c02640398016015c01c80a7004e033c11d8074814f30dc02f80150982310202bc02700ad024e13e8045117e002411c848b053a0872005c06f057e360c441800b03b60b940498218814b019c5a040a182362e1a04fc0630236005204dcba709822e6a01ec36700790266562832119c5015602a8d18806f01c43108595006d025604a84c100622d0a04ac031168d023e0188b3e806f068c1908037011e1a42048c059016d0156190805481170704078408986ce217a042c5b50c86042a041c2670c461934679407b860230d45528391051501d60cb804108260494249842703d500c60098357126600246a98031068a0a7c06183a3010500c61ab8933068a11ec01840558346016402a406789822d1202ec4c115b501560578088801b003466d404f99e6130c68e4043801216ba01cc0090fdd00d6172801306ae24cc1a2830d00cd00c600984c71265007e01880d3057e))) (q (ReplayFast.packedGroup 3 0x335c0848b248013000c08a8c708003002c00680210006002400b80010022088c0028027006e00fc49c8023170100460188ba2801b002400b8d57006d002e0058017001a0022005c0430012007c0058ad4801b005400f4009801a00146588017004a0074008804b004e0a0c0048b78804b001401d802500c62ad200ec0031979003e0ce80328007009c1e080050006007c01d8ac5002e004402580488017010400b40038006001400580450049002e0018005002e314400580151569002e0278016800f066c0164005800e02fc0008007000602fc00b8051003a002c08c84bd00a6040c00285db0c8a00bc1b689a08017) (q (ReplayFast.packedGroup 2 0xc0038001009a004c001800500a200246328c8518fa07445864009809a004c08c8017000a00a401d8037158229fc56185dd0139001e00b801b0876008401e8046800700140008003002e00846388009000e2e8c0078b8e800f000c00b8c710042013402180130016018c0038003003200cc568400b8006) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21058 : (runProg 6 (evenMask 217) (s21058,get4 s21058 0) p21058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h50 h51 h55 h57 h69 h74 h77 h85 h89 h98 h114 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have good : Claims4 f s21058 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4742,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1236 96),(R Z6366 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2235,(R (R (R Z7316 u55 55) u82 82) u119 119),Z2235,Z2235⟩,Z3572⟩,⟨⟨(R Z294 u69 69),Z5185,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1520 32),(R Z6726 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2432 112),(R (R (R (R Z7561 u55 55) u82 82) u119 119) u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3842⟩,⟨⟨Z559,Z5636,Z559,Z559⟩,⟨Z1765,(R Z6927 u118 118),Z1765,Z1765⟩,⟨Z3044,(R (R Z7820 u116 116) u122 122),Z3044,Z3044⟩,Z4135⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z6022,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R Z2026 u119 119),Z7145,(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3327,Z4401⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4848,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R Z6428 u116 116),Z1307,Z1307⟩,⟨(R u112 Z2269 112),(R Z7374 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3649⟩,⟨⟨Z345,Z5289,Z345,Z345⟩,⟨(R u96 Z1560 96),(R Z6774 u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2480 112),(R (R Z7614 u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3873⟩,⟨⟨(R Z614 u74 74),Z5746,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1828,(R Z7004 u118 118),Z1828,Z1828⟩,⟨Z3105,(R (R (R Z7850 u55 55) u119 119) u122 122),Z3105,Z3105⟩,Z4191⟩,⟨⟨Z999,(R Z6084 u118 118),Z999,Z999⟩,⟨(R u112 Z2064 112),(R Z7166 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3380,Z4493⟩⟩,⟨⟨⟨Z179,Z4939,Z179,Z179⟩,⟨Z1411,Z6594,Z1411,Z1411⟩,⟨Z2327,(R (R Z7394 u55 55) u119 119),Z2327,Z2327⟩,Z3703⟩,⟨⟨Z386,Z5387,Z386,Z386⟩,⟨(R u96 Z1608 96),(R Z6857 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2686 49),Z7781,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3993⟩,⟨⟨(R u13 Z677 13),Z5814,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R Z7027 u55 55) u118 118) u119 119),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3181,Z4255⟩,⟨⟨Z1095,(R Z6148 u116 116),Z1095,Z1095⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R (R Z7211 u55 55) u74 74) u82 82) u119 119),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3434,Z4625⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5072,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1451 96),(R (R Z6664 u116 116) u122 122),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2378 112),(R (R Z7540 u82 82) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3771⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5453,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1656 96),Z6893,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R Z2888 u116 116) u118 118) u119 119),(R (R Z7803 u116 116) u118 118),(R (R (R Z2888 u116 116) u118 118) u119 119),(R (R (R Z2888 u116 116) u118 118) u119 119)⟩,Z4063⟩,⟨⟨(R Z774 u77 77),Z5954,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1977,(R Z7082 u82 82),Z1977,Z1977⟩,(R u48 (R u32 Z3274 32) 48),Z4337⟩,⟨⟨(R u85 Z1186 85),(R (R Z6212 u74 74) u116 116),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2205,(R Z7270 u74 74),Z2205,Z2205⟩,Z3500,Z4701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1244 96),(R (R Z6382 u82 82) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2239,Z7324,Z2239,Z2239⟩,Z3591⟩,⟨⟨Z299,Z5198,Z299,Z299⟩,⟨(R u32 Z1532 32),(R (R Z6744 u55 55) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2436 112),(R Z7566 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3854⟩,⟨⟨Z563,Z5649,Z563,Z563⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6951 u82 82),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7825 u118 118),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4155⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z6034 u74 74),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z2030,(R Z7149 u122 122),Z2030,Z2030⟩,Z3335,Z4419⟩⟩,⟨⟨⟨Z139,Z4862,Z139,Z139⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R Z6438 u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨(R u112 Z2279 112),(R Z7378 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3660⟩,⟨⟨(R Z350 u69 69),Z5305,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1580 32),(R Z6798 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2484 112),(R (R Z7629 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3880⟩,⟨⟨(R u13 Z621 13),Z5765,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u98 Z1845 98),(R (R Z7012 u55 55) u119 119),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z3126 u57 57),Z4205⟩,⟨⟨Z1023,(R Z6092 u122 122),Z1023,Z1023⟩,⟨(R u112 Z2071 112),(R Z7171 u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3394,Z4533⟩⟩,⟨⟨⟨Z186,Z4946,Z186,Z186⟩,⟨(R u32 Z1420 32),(R Z6606 u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2338,(R (R Z7495 u82 82) u116 116),Z2338,Z2338⟩,Z3710⟩,⟨⟨Z403,Z5404,Z403,Z403⟩,⟨(R u96 Z1644 96),Z6861,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2743,(R Z7786 u116 116),Z2743,Z2743⟩,Z4017⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5834,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1924,(R Z7037 u74 74),Z1924,Z1924⟩,(R (R Z3206 u118 118) u122 122),Z4281⟩,⟨⟨(R u85 Z1124 85),(R Z6158 u122 122),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7221 u74 74) u116 116),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3445,Z4653⟩⟩,⟨⟨⟨Z261,Z5092,Z261,Z261⟩,⟨(R u96 Z1458 96),(R (R (R Z6676 u55 55) u118 118) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2388 112),(R Z7544 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3794⟩,⟨⟨Z519,Z5480,Z519,Z519⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6897 u55 55) u119 119),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2962,(R Z7807 u116 116),Z2962,Z2962⟩,Z4087⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5962 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1995,(R (R (R Z7091 u55 55) u82 82) u119 119),Z1995,Z1995⟩,(R u112 (R u96 Z3300 96) 112),Z4349⟩,⟨⟨(R u32 Z1206 32),(R (R Z6224 u74 74) u122 122),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2218,(R (R (R Z7274 u55 55) u74 74) u119 119),Z2218,Z2218⟩,Z3508,Z4713⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4763,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u89 Z1283 89),(R (R Z6390 u82 82) u122 122),(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2247 48),(R Z7364 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3615⟩,⟨⟨Z308,Z5252,Z308,Z308⟩,⟨(R u96 Z1546 96),(R Z6751 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2472 112),Z7605,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3860⟩,⟨⟨Z568,Z5693,Z568,Z568⟩,⟨Z1809,Z6963,Z1809,Z1809⟩,⟨Z3075,(R (R (R (R Z7833 u55 55) u116 116) u118 118) u119 119),Z3075,Z3075⟩,Z4167⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6046 u82 82),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u48 Z2039 48),(R Z7153 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3351,Z4449⟩⟩,⟨⟨⟨Z160,Z4905,Z160,Z160⟩,⟨(R Z1382 u25 25),Z6571,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2286 112),(R (R (R Z7384 u55 55) u116 116) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3670⟩,⟨⟨Z356,Z5348,Z356,Z356⟩,⟨(R u96 Z1600 96),Z6811,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7772 u55 55) u119 119),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3973⟩,⟨⟨(R u13 Z634 13),Z5779,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u98 Z1859 98),(R Z7017 u118 118),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R (R Z3152 u117 117) u121 121),Z4225⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R Z6113 u82 82),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z2083,(R Z7181 u74 74),Z2083,Z2083⟩,Z3412,Z4579⟩⟩,⟨⟨⟨Z190,Z5001,Z190,Z190⟩,⟨(R u32 Z1430 32),(R Z6632 u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2345 u77 77),(R Z7531 u82 82),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3759⟩,⟨⟨(R u65 Z447 65),Z5412,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1648 96),(R Z6866 u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2754,(R (R (R Z7791 u55 55) u119 119) u122 122),Z2754,Z2754⟩,Z4029⟩,⟨⟨(R u13 Z735 13),Z5859,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u98 Z1951 98),(R (R Z7047 u74 74) u116 116),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3211,Z4293⟩,⟨⟨Z1154,(R (R Z6180 u74 74) u82 82),Z1154,Z1154⟩,⟨Z2159,(R (R Z7259 u74 74) u116 116),Z2159,Z2159⟩,Z3462,Z4667⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5146,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R Z1488 u21 21) u25 25),(R (R (R Z6692 u55 55) u119 119) u122 122),(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2406 48),(R (R (R Z7548 u55 55) u82 82) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3814⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5503,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u98 Z1751 98),(R Z6909 u74 74),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7812 u55 55) u119 119) u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4107⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5994,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2007,Z7099,Z2007,Z2007⟩,Z3317,Z4361⟩,⟨⟨(R u32 Z1215 32),(R Z6239 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2226,(R (R (R (R Z7287 u55 55) u74 74) u119 119) u122 122),Z2226,Z2226⟩,Z3531,Z4721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4783,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z6414,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2255 48),Z7370,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3620⟩,⟨⟨(R Z321 u3 3),Z5267,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1556 96),(R (R Z6758 u74 74) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2476 112),(R Z7609 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3868⟩,⟨⟨Z588,Z5732,Z588,Z588⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6968 u122 122),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R (R Z3100 u116 116) u122 122),(R (R (R Z7838 u55 55) u116 116) u119 119),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩,Z4181⟩,⟨⟨Z989,Z6074,Z989,Z989⟩,⟨(R u48 Z2048 48),(R (R Z7160 u116 116) u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3372,Z4461⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4915,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u89 Z1397 89),(R Z6581 u118 118),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u13 Z2313 13),(R (R Z7389 u118 118) u122 122),(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3686⟩,⟨⟨Z377,Z5376,Z377,Z377⟩,⟨(R u96 Z1604 96),(R Z6851 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2648,(R Z7776 u116 116),Z2648,Z2648⟩,Z3981⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z5786,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨Z1894,Z7021,Z1894,Z1894⟩,(R (R Z3157 u117 117) u121 121),Z4243⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z6134,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7206 u74 74) u82 82),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3424,Z4607⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5028,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1444 96),(R (R Z6654 u116 116) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7535 u55 55) u82 82) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3764⟩,⟨⟨Z475,Z5416,Z475,Z475⟩,⟨(R u96 Z1652 96),(R (R Z6879 u55 55) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2840,(R Z7798 u118 118),Z2840,Z2840⟩,Z4045⟩,⟨⟨Z749,Z5865,Z749,Z749⟩,⟨Z1959,Z7060,Z1959,Z1959⟩,Z3260,Z4323⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R Z6201 u74 74),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z2185 u74 74) u122 122),(R (R Z7266 u74 74) u116 116),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,Z3493,Z4687⟩⟩,⟨⟨⟨Z288,Z5172,Z288,Z288⟩,⟨(R u89 (R u85 Z1503 85) 89),(R (R Z6700 u55 55) u119 119),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2428 112),(R (R (R (R Z7553 u55 55) u82 82) u116 116) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3828⟩,⟨⟨Z545,Z5508,Z545,Z545⟩,⟨(R u98 Z1756 98),(R Z6918 u82 82),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z3009,(R Z7816 u122 122),Z3009,Z3009⟩,Z4121⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6008 u116 116),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2018,(R Z7139 u116 116),Z2018,Z2018⟩,Z3322,Z4387⟩,⟨⟨(R u32 Z1221 32),(R (R Z6278 u55 55) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2230,(R Z7312 u82 82),Z2230,Z2230⟩,Z3539,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4746,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1238 96),(R Z6370 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2236,(R (R Z7317 u82 82) u122 122),Z2236,Z2236⟩,Z3574⟩,⟨⟨(R Z295 u69 69),Z5186,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1521 32),(R Z6728 u122 122),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z7562 u55 55) u82 82) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3847⟩,⟨⟨Z560,Z5638,Z560,Z560⟩,⟨Z1770,(R Z6929 u122 122),Z1770,Z1770⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7822 u116 116),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4139⟩,⟨⟨Z936,Z6026,Z936,Z936⟩,⟨(R Z2027 u119 119),(R Z7146 u116 116),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3328,Z4407⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,(R Z6430 u118 118),Z1327,Z1327⟩,⟨(R u112 Z2273 112),Z7375,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3651⟩,⟨⟨(R Z347 u69 69),Z5291,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1561 96),(R Z6776 u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7619 u55 55) u116 116) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3874⟩,⟨⟨Z616,Z5749,Z616,Z616⟩,⟨(R Z1839 u34 34),(R (R Z7005 u55 55) u119 119),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z3108,(R (R Z7851 u55 55) u119 119),Z3108,Z3108⟩,Z4193⟩,⟨⟨Z1005,(R (R Z6086 u55 55) u119 119),Z1005,Z1005⟩,⟨(R u112 Z2065 112),(R (R (R Z7167 u55 55) u119 119) u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3384,Z4501⟩⟩,⟨⟨⟨Z181,Z4940,Z181,Z181⟩,⟨Z1413,Z6598,Z1413,Z1413⟩,⟨Z2329,(R Z7492 u82 82),Z2329,Z2329⟩,Z3704⟩,⟨⟨Z392,Z5389,Z392,Z392⟩,⟨(R u32 Z1629 32),(R Z6858 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2687 49),(R (R Z7782 u116 116) u118 118),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3995⟩,⟨⟨(R u13 Z678 13),Z5815,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7029 u118 118),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3184,Z4259⟩,⟨⟨Z1114,(R Z6150 u118 118),Z1114,Z1114⟩,⟨(R Z2131 u97 97),(R (R (R Z7212 u74 74) u82 82) u122 122),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3439,Z4629⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z5078,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨(R u96 Z1452 96),(R Z6668 u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2385 112),(R (R Z7541 u82 82) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3773⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5459,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1657 96),Z6894,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R (R Z7804 u55 55) u116 116) u119 119),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z4067⟩,⟨⟨Z775,Z5956,Z775,Z775⟩,⟨Z1978,(R Z7087 u82 82),Z1978,Z1978⟩,(R u48 (R u32 Z3280 32) 48),Z4339⟩,⟨⟨(R u85 Z1188 85),(R (R Z6214 u74 74) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2209,(R Z7271 u74 74),Z2209,Z2209⟩,Z3503,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4755,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1245 96),(R (R (R Z6386 u55 55) u82 82) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2240,(R (R Z7328 u55 55) u119 119),Z2240,Z2240⟩,Z3595⟩,⟨⟨Z300,Z5202,Z300,Z300⟩,⟨(R u32 Z1533 32),Z6746,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2437 112),Z7597,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3855⟩,⟨⟨Z564,Z5671,Z564,Z564⟩,⟨Z1796,(R (R Z6954 u82 82) u118 118),Z1796,Z1796⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R (R Z7827 u55 55) u119 119) u122 122),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z4159⟩,⟨⟨Z967,(R Z6036 u74 74),Z967,Z967⟩,⟨(R u48 Z2032 48),Z7150,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3337,Z4435⟩⟩,⟨⟨⟨Z141,Z4875,Z141,Z141⟩,⟨Z1360,Z6442,Z1360,Z1360⟩,⟨(R u112 Z2280 112),(R (R Z7379 u55 55) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3663⟩,⟨⟨(R Z352 u69 69),Z5306,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1581 32),(R Z6799 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2485 112),Z7769,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3881⟩,⟨⟨(R u13 Z622 13),Z5769,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u98 Z1846 98),(R Z7013 u122 122),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R Z3130 u57 57),Z4209⟩,⟨⟨(R Z1036 u82 82),Z6094,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u112 Z2073 112),Z7172,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3395,Z4563⟩⟩,⟨⟨⟨Z187,Z4947,Z187,Z187⟩,⟨(R u32 Z1424 32),(R (R Z6614 u55 55) u119 119),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2342,(R (R (R Z7497 u55 55) u82 82) u119 119),Z2342,Z2342⟩,Z3716⟩,⟨⟨Z404,Z5405,Z404,Z404⟩,⟨(R u96 Z1645 96),Z6862,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2748,(R (R (R Z7787 u55 55) u118 118) u119 119),Z2748,Z2748⟩,Z4021⟩,⟨⟨(R Z721 u77 77),Z5849,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1933,(R (R Z7039 u74 74) u82 82),Z1933,Z1933⟩,(R Z3207 u122 122),Z4283⟩,⟨⟨(R u85 Z1129 85),Z6162,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2136,(R (R (R Z7223 u55 55) u74 74) u119 119),Z2136,Z2136⟩,Z3446,Z4659⟩⟩,⟨⟨⟨Z262,Z5132,Z262,Z262⟩,⟨Z1463,(R (R Z6678 u118 118) u122 122),Z1463,Z1463⟩,⟨(R u112 Z2389 112),(R Z7545 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3797⟩,⟨⟨Z522,Z5491,Z522,Z522⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6898 u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2965,(R (R (R Z7808 u55 55) u118 118) u119 119),Z2965,Z2965⟩,Z4089⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5964 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1999,(R (R Z7092 u82 82) u122 122),Z1999,Z1999⟩,(R u112 (R u96 Z3306 96) 112),Z4353⟩,⟨⟨(R u32 Z1209 32),(R Z6226 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2219,(R (R (R Z7278 u74 74) u116 116) u118 118),Z2219,Z2219⟩,Z3510,Z4715⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4767,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u89 Z1286 89),(R (R Z6392 u82 82) u122 122),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u48 Z2248 48),(R (R Z7366 u55 55) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3616⟩,⟨⟨Z309,Z5257,Z309,Z309⟩,⟨(R u96 Z1547 96),(R Z6755 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2473 112),(R Z7606 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3861⟩,⟨⟨Z569,Z5704,Z569,Z569⟩,⟨(R (R Z1812 u97 97) u115 115),Z6964,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z3077,(R (R (R Z7834 u116 116) u118 118) u122 122),Z3077,Z3077⟩,Z4169⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z6048 u82 82),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u48 Z2044 48),(R (R Z7154 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3352,Z4455⟩⟩,⟨⟨⟨Z161,Z4906,Z161,Z161⟩,⟨(R u89 Z1388 89),Z6574,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2287 112),(R (R Z7385 u116 116) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3674⟩,⟨⟨Z359,Z5357,Z359,Z359⟩,⟨(R u96 Z1601 96),(R (R Z6814 u55 55) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2645,(R Z7773 u122 122),Z2645,Z2645⟩,Z3975⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z5780,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R Z1869 u116 116),(R (R Z7018 u55 55) u119 119),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z3153 u117 117) u121 121),Z4229⟩,⟨⟨(R Z1040 u116 116),(R Z6114 u82 82),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z2105 u9 9),(R (R Z7183 u74 74) u118 118),(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3417,Z4583⟩⟩,⟨⟨⟨Z191,Z5007,Z191,Z191⟩,⟨(R u32 Z1431 32),(R (R Z6640 u55 55) u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2346 u77 77),(R Z7532 u82 82),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3760⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5413,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1649 96),Z6868,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2756 u50 50),(R (R Z7792 u55 55) u119 119),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z4035⟩,⟨⟨(R u13 Z736 13),Z5860,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨Z1954,(R (R Z7048 u74 74) u118 118),Z1954,Z1954⟩,(R Z3236 u55 55),Z4299⟩,⟨⟨Z1165,(R Z6182 u74 74),Z1165,Z1165⟩,⟨(R Z2162 u34 34),(R (R Z7260 u74 74) u118 118),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3488,Z4669⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5147,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u89 (R u85 Z1497 85) 89),(R (R Z6694 u55 55) u119 119),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2409 48),(R Z7550 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3816⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5504,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u114 (R u98 Z1752 98) 114),(R Z6910 u74 74),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨Z2999,(R (R Z7813 u55 55) u119 119),Z2999,Z2999⟩,Z4111⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5998,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2010,(R (R Z7103 u55 55) u119 119),Z2010,Z2010⟩,Z3319,Z4363⟩,⟨⟨(R u32 Z1216 32),(R Z6240 u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2227,(R (R (R Z7289 u55 55) u74 74) u119 119),Z2227,Z2227⟩,Z3533,Z4723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4789,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z6418,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R u48 Z2259 48),(R Z7371 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3642⟩,⟨⟨(R Z326 u3 3),Z5269,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1557 96),(R Z6765 u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2477 112),Z7610,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3869⟩,⟨⟨Z590,Z5743,Z590,Z590⟩,⟨(R (R Z1817 u97 97) u115 115),Z7001,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R Z3101 u122 122),(R (R (R Z7839 u55 55) u116 116) u119 119),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z4183⟩,⟨⟨Z992,Z6076,Z992,Z992⟩,⟨(R u48 Z2050 48),(R (R (R Z7163 u55 55) u118 118) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3375,Z4463⟩⟩,⟨⟨⟨Z173,Z4921,Z173,Z173⟩,⟨(R u89 Z1400 89),(R Z6582 u118 118),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u13 Z2314 13),(R Z7390 u118 118),(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3697⟩,⟨⟨Z378,Z5377,Z378,Z378⟩,⟨(R u96 Z1605 96),(R (R Z6852 u55 55) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7777 u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3983⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z5787,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨Z1896,(R (R Z7022 u116 116) u118 118),Z1896,Z1896⟩,Z3163,Z4245⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6138,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2110,(R (R Z7207 u74 74) u82 82),Z2110,Z2110⟩,Z3427,Z4611⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z5042,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨(R u96 Z1445 96),(R (R Z6656 u116 116) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2375 112),(R (R Z7536 u82 82) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3765⟩,⟨⟨Z478,Z5436,Z478,Z478⟩,⟨(R u96 Z1653 96),(R (R Z6880 u55 55) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2864 u55 55),(R (R Z7799 u55 55) u119 119),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4051⟩,⟨⟨(R Z771 u77 77),Z5869,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u98 Z1963 98),(R Z7063 u118 118),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R Z3261 u119 119),Z4331⟩,⟨⟨(R u85 Z1175 85),(R Z6203 u74 74),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2189,(R (R Z7267 u74 74) u118 118),Z2189,Z2189⟩,Z3495,Z4689⟩⟩,⟨⟨⟨Z289,Z5178,Z289,Z289⟩,⟨(R u89 Z1505 89),Z6710,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2429 112),(R (R (R Z7554 u82 82) u116 116) u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3829⟩,⟨⟨Z548,Z5543,Z548,Z548⟩,⟨(R u114 (R u98 Z1757 98) 114),Z6924,(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨Z3018,Z7817,Z3018,Z3018⟩,Z4123⟩,⟨⟨(R Z905 u50 50),(R Z6010 u118 118),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z2021,(R Z7140 u118 118),Z2021,Z2021⟩,Z3323,Z4389⟩,⟨⟨(R u96 Z1229 96),(R (R Z6280 u55 55) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2231,(R Z7313 u82 82),Z2231,Z2231⟩,Z3540,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4751,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u96 Z1241 96),(R (R Z6378 u82 82) u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2237,(R Z7318 u82 82),Z2237,Z2237⟩,Z3575⟩,⟨⟨(R Z296 u69 69),Z5189,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1523 32),Z6730,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z7563 u55 55) u82 82) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3848⟩,⟨⟨Z561,Z5640,Z561,Z561⟩,⟨(R (R Z1788 u3 3) u51 51),Z6930,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7823 u55 55) u118 118) u119 119),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4147⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z6030,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z2028 u119 119),(R Z7147 u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3331,Z4411⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4859,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1328 u25 25),(R (R Z6434 u55 55) u119 119),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2274 112),Z7376,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3654⟩,⟨⟨(R Z348 u69 69),Z5292,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1575 32),Z6777,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2482 112),(R (R (R Z7623 u55 55) u118 118) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3875⟩,⟨⟨(R Z617 u74 74),Z5760,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1840 u34 34),Z7009,(R Z1840 u34 34),(R Z1840 u34 34)⟩,Z3109,Z4197⟩,⟨⟨Z1010,(R (R Z6088 u55 55) u119 119),Z1010,Z1010⟩,⟨(R u112 Z2067 112),(R (R Z7168 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3385,Z4505⟩⟩,⟨⟨⟨Z182,Z4941,Z182,Z182⟩,⟨(R u32 Z1418 32),Z6602,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2332,(R Z7493 u82 82),Z2332,Z2332⟩,Z3706⟩,⟨⟨Z400,Z5393,Z400,Z400⟩,⟨(R u32 Z1642 32),(R (R Z6859 u55 55) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u49 Z2698 49),(R (R (R Z7783 u55 55) u116 116) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3999⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5816,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z7033 u55 55) u119 119),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3194,Z4275⟩,⟨⟨(R Z1116 u21 21),(R (R Z6154 u55 55) u119 119),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z7214 u74 74) u82 82),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3441,Z4643⟩⟩,⟨⟨⟨Z247,Z5086,Z247,Z247⟩,⟨(R u96 Z1456 96),(R Z6670 u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7542 u55 55) u82 82) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3774⟩,⟨⟨Z512,Z5464,Z512,Z512⟩,⟨(R u96 Z1658 96),(R Z6895 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2958,(R (R Z7805 u116 116) u122 122),Z2958,Z2958⟩,Z4071⟩,⟨⟨Z777,Z5958,Z777,Z777⟩,⟨Z1984,(R Z7088 u82 82),Z1984,Z1984⟩,(R u48 (R u32 Z3283 32) 48),Z4343⟩,⟨⟨(R Z1199 u119 119),(R (R (R Z6218 u55 55) u74 74) u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2211,(R (R Z7272 u74 74) u116 116),Z2211,Z2211⟩,Z3505,Z4705⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4758,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u96 Z1247 96),(R (R (R Z6387 u55 55) u82 82) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2241,Z7362,Z2241,Z2241⟩,Z3613⟩,⟨⟨Z302,Z5225,Z302,Z302⟩,⟨(R u32 Z1534 32),(R Z6748 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2457 48),Z7598,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3857⟩,⟨⟨Z565,Z5679,Z565,Z565⟩,⟨Z1798,(R (R (R Z6955 u55 55) u82 82) u119 119),Z1798,Z1798⟩,⟨Z3052,(R (R Z7828 u55 55) u119 119),Z3052,Z3052⟩,Z4161⟩,⟨⟨Z979,Z6038,Z979,Z979⟩,⟨(R u48 Z2035 48),Z7151,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3339,Z4443⟩⟩,⟨⟨⟨Z158,Z4889,Z158,Z158⟩,⟨Z1380,Z6569,Z1380,Z1380⟩,⟨(R u112 Z2281 112),(R Z7380 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3665⟩,⟨⟨Z353,Z5309,Z353,Z353⟩,⟨(R u32 Z1582 32),(R (R Z6801 u82 82) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2487 112),(R Z7770 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3884⟩,⟨⟨(R u13 Z627 13),Z5775,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R u98 Z1848 98),Z7014,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z3131 u57 57),Z4213⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z6098,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u112 Z2074 112),(R (R Z7174 u74 74) u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3397,Z4569⟩⟩,⟨⟨⟨Z188,Z4953,Z188,Z188⟩,⟨(R u32 Z1425 32),(R (R Z6616 u55 55) u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2343 u77 77),(R (R Z7498 u82 82) u122 122),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3756⟩,⟨⟨Z405,Z5408,Z405,Z405⟩,⟨(R u96 Z1646 96),(R Z6863 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2749,(R (R Z7788 u118 118) u122 122),Z2749,Z2749⟩,Z4023⟩,⟨⟨(R Z723 u74 74),Z5854,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1934,(R Z7044 u74 74),Z1934,Z1934⟩,(R Z3208 u118 118),Z4287⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z6166,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2142,(R Z7257 u74 74),Z2142,Z2142⟩,Z3447,Z4663⟩⟩,⟨⟨⟨Z263,Z5137,Z263,Z263⟩,⟨Z1466,(R (R Z6680 u118 118) u122 122),Z1466,Z1466⟩,⟨(R u112 Z2390 112),(R (R Z7546 u82 82) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3799⟩,⟨⟨Z531,Z5492,Z531,Z531⟩,⟨(R u98 Z1749 98),(R Z6901 u74 74),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7809 u118 118) u122 122),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4097⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5974 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z2002 u55 55),(R Z7093 u82 82),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u112 (R u96 Z3309 96) 112),Z4355⟩,⟨⟨(R u32 Z1210 32),(R Z6230 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2223,(R (R (R (R Z7279 u55 55) u74 74) u116 116) u119 119),Z2223,Z2223⟩,Z3512,Z4717⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u89 Z1292 89),(R Z6398 u82 82),(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u48 Z2249 48),(R Z7367 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3617⟩,⟨⟨Z310,Z5263,Z310,Z310⟩,⟨(R u96 Z1548 96),(R Z6756 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2474 112),(R Z7607 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3862⟩,⟨⟨Z579,Z5706,Z579,Z579⟩,⟨(R Z1813 u97 97),(R Z6966 u118 118),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z3078,(R (R Z7836 u116 116) u118 118),Z3078,Z3078⟩,Z4175⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z6050,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u48 Z2045 48),(R (R Z7158 u116 116) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3357,Z4457⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4908,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u89 Z1389 89),(R Z6578 u116 116),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2295,(R Z7386 u116 116),Z2295,Z2295⟩,Z3680⟩,⟨⟨Z365,Z5362,Z365,Z365⟩,⟨(R u96 Z1602 96),Z6848,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2646,Z7774,Z2646,Z2646⟩,Z3977⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z5784,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨Z1871,(R Z7019 u122 122),Z1871,Z1871⟩,(R Z3155 u117 117),Z4233⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z6115 u82 82),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R (R Z7184 u55 55) u74 74) u119 119),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3418,Z4601⟩⟩,⟨⟨⟨Z192,Z5013,Z192,Z192⟩,⟨(R u32 Z1432 32),Z6646,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2347 u77 77),(R (R Z7533 u82 82) u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3761⟩,⟨⟨Z471,Z5414,Z471,Z471⟩,⟨(R u96 Z1650 96),(R (R (R Z6870 u55 55) u116 116) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2757 u50 50),(R (R Z7793 u55 55) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z4039⟩,⟨⟨(R u13 Z737 13),Z5861,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u98 Z1955 98),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R Z3258 u119 119),Z4303⟩,⟨⟨(R Z1169 u21 21),(R Z6184 u74 74),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u98 Z2164 98),(R (R (R Z7261 u55 55) u74 74) u119 119),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3489,Z4673⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5148,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u89 Z1499 89),(R (R Z6696 u55 55) u119 119),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2410 48),(R Z7551 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3823⟩,⟨⟨Z541,Z5505,Z541,Z541⟩,⟨(R u114 (R u98 Z1754 98) 114),(R (R Z6911 u74 74) u116 116),(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨Z3005,(R (R Z7814 u55 55) u119 119),Z3005,Z3005⟩,Z4113⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6002,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2014,Z7137,Z2014,Z2014⟩,Z3320,Z4371⟩,⟨⟨(R u32 Z1218 32),Z6266,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2228,(R Z7307 u82 82),Z2228,Z2228⟩,Z3536,Z4725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4803,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z6422,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R u48 Z2260 48),(R Z7372 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3644⟩,⟨⟨Z333,Z5284,Z333,Z333⟩,⟨(R u96 Z1558 96),Z6771,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2478 112),Z7611,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3870⟩,⟨⟨Z591,Z5744,Z591,Z591⟩,⟨Z1818,Z7002,Z1818,Z1818⟩,⟨(R Z3103 u116 116),(R (R (R Z7844 u55 55) u118 118) u119 119),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4185⟩,⟨⟨Z993,(R Z6078 u116 116),Z993,Z993⟩,⟨(R u112 Z2058 112),(R (R Z7164 u118 118) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3376,Z4465⟩⟩,⟨⟨⟨Z174,Z4927,Z174,Z174⟩,⟨(R u89 Z1401 89),(R (R Z6586 u55 55) u119 119),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u13 Z2315 13),(R (R (R Z7392 u55 55) u119 119) u122 122),(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3699⟩,⟨⟨Z379,Z5379,Z379,Z379⟩,⟨(R u96 Z1606 96),(R Z6853 u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7778 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3987⟩,⟨⟨Z671,Z5811,Z671,Z671⟩,⟨Z1897,(R (R Z7024 u116 116) u122 122),Z1897,Z1897⟩,Z3164,Z4247⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6142,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2113,(R (R (R Z7209 u74 74) u82 82) u116 116),Z2113,Z2113⟩,Z3430,Z4613⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5053,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1446 96),(R (R (R Z6660 u55 55) u116 116) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2376 112),(R Z7538 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3767⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5440,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1654 96),(R Z6882 u122 122),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2866,(R Z7800 u122 122),Z2866,Z2866⟩,Z4053⟩,⟨⟨(R Z772 u77 77),Z5870,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u98 Z1968 98),(R Z7065 u122 122),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R Z3262 u119 119),Z4333⟩,⟨⟨(R u85 Z1177 85),(R Z6206 u74 74),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2203,(R (R (R Z7268 u55 55) u74 74) u119 119),Z2203,Z2203⟩,Z3496,Z4693⟩⟩,⟨⟨⟨Z292,Z5181,Z292,Z292⟩,⟨(R u89 (R u85 Z1510 85) 89),Z6718,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2430 112),(R (R (R (R Z7557 u55 55) u82 82) u118 118) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3830⟩,⟨⟨Z557,Z5597,Z557,Z557⟩,⟨(R u114 (R u98 Z1758 98) 114),Z6925,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7818 u116 116) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4127⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R (R Z6014 u55 55) u119 119),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z2024 u119 119),(R (R Z7141 u55 55) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3325,Z4397⟩,⟨⟨(R u96 Z1232 96),Z6286,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2232,(R (R Z7314 u82 82) u116 116),Z2232,Z2232⟩,Z3542,Z4740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4752,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1242 96),(R (R Z6380 u82 82) u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2238,(R Z7319 u82 82),Z2238,Z2238⟩,Z3577⟩,⟨⟨(R Z298 u69 69),Z5196,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1530 32),(R Z6734 u82 82),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2435 112),(R (R Z7565 u82 82) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3849⟩,⟨⟨Z562,Z5645,Z562,Z562⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6946 u82 82),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z3048 u121 121),(R (R Z7824 u118 118) u122 122),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z4151⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6032,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z2029 u119 119),(R (R Z7148 u55 55) u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3333,Z4415⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1329 u25 25),(R (R Z6436 u55 55) u119 119),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2275 112),(R Z7377 u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3656⟩,⟨⟨(R Z349 u69 69),Z5298,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1578 32),(R Z6793 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2483 112),(R (R (R Z7627 u55 55) u119 119) u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3876⟩,⟨⟨(R u13 Z620 13),Z5764,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨Z1843,(R Z7010 u116 116),Z1843,Z1843⟩,Z3121,Z4199⟩,⟨⟨Z1011,(R Z6090 u122 122),Z1011,Z1011⟩,⟨(R u112 Z2070 112),(R (R Z7169 u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3388,Z4525⟩⟩,⟨⟨⟨Z183,Z4942,Z183,Z183⟩,⟨(R u32 Z1419 32),Z6604,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2333,(R Z7494 u82 82),Z2333,Z2333⟩,Z3708⟩,⟨⟨Z401,Z5394,Z401,Z401⟩,⟨(R u96 Z1643 96),(R Z6860 u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2738,(R (R Z7784 u116 116) u122 122),Z2738,Z2738⟩,Z4015⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5832,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z7036,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R (R Z3205 u118 118) u122 122),Z4279⟩,⟨⟨(R Z1117 u21 21),(R (R Z6156 u55 55) u119 119),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7219 u74 74),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3443,Z4645⟩⟩,⟨⟨⟨Z249,Z5089,Z249,Z249⟩,⟨(R u96 Z1457 96),(R Z6672 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2387 112),(R (R Z7543 u82 82) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3793⟩,⟨⟨Z518,Z5478,Z518,Z518⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6896 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2959,(R Z7806 u116 116),Z2959,Z2959⟩,Z4083⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5960,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1990,(R (R Z7090 u82 82) u118 118),Z1990,Z1990⟩,(R u48 (R u32 Z3284 32) 48),Z4345⟩,⟨⟨Z1201,(R (R (R Z6220 u55 55) u74 74) u119 119),Z1201,Z1201⟩,⟨Z2217,(R (R Z7273 u74 74) u118 118),Z2217,Z2217⟩,Z3506,Z4711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u89 Z1281 89),(R (R (R Z6388 u55 55) u82 82) u119 119),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2242,Z7363,Z2242,Z2242⟩,Z3614⟩,⟨⟨Z304,Z5245,Z304,Z304⟩,⟨(R u32 Z1535 32),(R (R Z6750 u74 74) u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2471 48),(R (R Z7601 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3859⟩,⟨⟨Z567,Z5692,Z567,Z567⟩,⟨Z1800,(R (R Z6956 u82 82) u122 122),Z1800,Z1800⟩,⟨Z3054,(R (R Z7829 u55 55) u119 119),Z3054,Z3054⟩,Z4165⟩,⟨⟨(R Z983 u81 81),Z6040,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u48 Z2038 48),(R Z7152 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3341,Z4445⟩⟩,⟨⟨⟨Z159,Z4900,Z159,Z159⟩,⟨(R Z1381 u25 25),Z6570,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2285 112),Z7382,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3666⟩,⟨⟨Z354,Z5325,Z354,Z354⟩,⟨(R u96 Z1599 96),(R (R (R Z6802 u55 55) u82 82) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2500 49),(R Z7771 u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3886⟩,⟨⟨(R u13 Z628 13),Z5776,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u98 Z1857 98),(R Z7016 u116 116),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z3147,Z4221⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R Z6102 u74 74),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u112 Z2076 112),(R Z7180 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3399,Z4575⟩⟩,⟨⟨⟨Z189,Z4957,Z189,Z189⟩,⟨(R u32 Z1426 32),Z6626,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2344 u77 77),(R Z7500 u82 82),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3758⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5409,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1647 96),(R (R Z6865 u55 55) u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2750,(R Z7790 u118 118),Z2750,Z2750⟩,Z4025⟩,⟨⟨Z724,Z5857,Z724,Z724⟩,⟨(R Z1946 u34 34),(R Z7045 u74 74),(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R (R Z3210 u118 118) u122 122),Z4289⟩,⟨⟨Z1148,(R (R Z6178 u74 74) u82 82),Z1148,Z1148⟩,⟨Z2146,(R Z7258 u74 74),Z2146,Z2146⟩,Z3460,Z4665⟩⟩,⟨⟨⟨Z267,Z5143,Z267,Z267⟩,⟨(R u13 Z1482 13),(R Z6686 u118 118),(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2401,(R (R Z7547 u82 82) u118 118),Z2401,Z2401⟩,Z3813⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5501,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R (R Z6903 u74 74) u82 82),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7810 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4101⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5978,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2004,(R Z7094 u82 82),Z2004,Z2004⟩,(R u112 (R u96 Z3310 96) 112),Z4359⟩,⟨⟨(R u32 Z1212 32),(R Z6238 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2224,(R (R (R (R Z7283 u55 55) u74 74) u118 118) u119 119),Z2224,Z2224⟩,Z3528,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4778,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u89 (R Z1301 u81 81) 89),(R Z6400 u82 82),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u48 Z2254 48),Z7368,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3619⟩,⟨⟨Z320,Z5266,Z320,Z320⟩,⟨(R u96 Z1549 96),(R Z6757 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2475 112),(R (R Z7608 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3866⟩,⟨⟨Z580,Z5707,Z580,Z580⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z6967 u55 55) u119 119),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R (R Z3099 u116 116) u122 122),(R (R (R (R Z7837 u55 55) u116 116) u119 119) u122 122),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩,Z4179⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z6066,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u48 Z2047 48),(R (R (R Z7159 u55 55) u116 116) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3359,Z4459⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4912,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1394,(R Z6580 u116 116),Z1394,Z1394⟩,⟨Z2312,(R (R (R Z7388 u55 55) u118 118) u119 119),Z2312,Z2312⟩,Z3684⟩,⟨⟨Z374,Z5374,Z374,Z374⟩,⟨(R u96 Z1603 96),Z6849,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2647,Z7775,Z2647,Z2647⟩,Z3979⟩,⟨⟨(R u13 Z642 13),Z5785,(R u13 Z642 13),(R u13 Z642 13)⟩,⟨Z1886,Z7020,Z1886,Z1886⟩,(R (R Z3156 u117 117) u121 121),Z4241⟩,⟨⟨(R u85 Z1070 85),Z6118,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7202 u74 74) u82 82),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3420,Z4605⟩⟩,⟨⟨⟨Z193,Z5015,Z193,Z193⟩,⟨(R u96 Z1440 96),Z6650,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2350 48),(R (R Z7534 u82 82) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3763⟩,⟨⟨Z472,Z5415,Z472,Z472⟩,⟨(R u96 Z1651 96),(R (R (R Z6874 u55 55) u118 118) u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2759 u50 50),(R Z7797 u116 116),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z4043⟩,⟨⟨Z743,Z5863,Z743,Z743⟩,⟨(R u98 Z1957 98),(R Z7054 u82 82),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R Z3259 u119 119),Z4307⟩,⟨⟨(R (R Z1170 u21 21) u55 55),(R Z6198 u74 74),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u98 Z2167 98),(R Z7265 u74 74),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3491,Z4681⟩⟩,⟨⟨⟨Z287,Z5164,Z287,Z287⟩,⟨(R u85 Z1501 85),(R (R Z6698 u55 55) u119 119),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2411 48),(R (R (R Z7552 u82 82) u116 116) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3826⟩,⟨⟨Z542,Z5506,Z542,Z542⟩,⟨(R u114 (R u98 Z1755 98) 114),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z3006,(R Z7815 u122 122),Z3006,Z3006⟩,Z4115⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6006 u116 116),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2016,Z7138,Z2016,Z2016⟩,Z3321,Z4383⟩,⟨⟨(R u32 Z1219 32),(R Z6272 u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2229,(R Z7311 u82 82),Z2229,Z2229⟩,Z3538,Z4729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),(R Z6426 u116 116),(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R u48 Z2261 48),(R (R Z7373 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3647⟩,⟨⟨Z336,Z5286,Z336,Z336⟩,⟨(R u96 Z1559 96),Z6772,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2479 112),(R Z7613 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3871⟩,⟨⟨(R Z613 u74 74),Z5745,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1826,(R Z7003 u116 116),Z1826,Z1826⟩,⟨(R (R Z3104 u116 116) u122 122),(R (R (R Z7845 u55 55) u118 118) u119 119),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩,Z4187⟩,⟨⟨Z997,(R Z6082 u118 118),Z997,Z997⟩,⟨(R u112 Z2061 112),(R Z7165 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3378,Z4489⟩⟩,⟨⟨⟨Z177,Z4931,Z177,Z177⟩,⟨(R u89 Z1402 89),(R (R Z6588 u55 55) u119 119),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2326,(R (R Z7393 u55 55) u119 119),Z2326,Z2326⟩,Z3701⟩,⟨⟨Z380,Z5381,Z380,Z380⟩,⟨(R u96 Z1607 96),Z6856,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7779 u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3991⟩,⟨⟨(R u13 Z676 13),Z5813,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1899,(R Z7025 u116 116),Z1899,Z1899⟩,Z3175,Z4249⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z6146 u116 116),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2116,(R (R (R Z7210 u74 74) u82 82) u118 118),Z2116,Z2116⟩,Z3433,Z4615⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z5067,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨(R u96 Z1450 96),(R (R Z6662 u116 116) u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2377 112),(R Z7539 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3769⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5441,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1655 96),(R Z6887 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R Z2887 u116 116) u118 118) u119 119),Z7801,(R (R (R Z2887 u116 116) u118 118) u119 119),(R (R (R Z2887 u116 116) u118 118) u119 119)⟩,Z4059⟩,⟨⟨(R Z773 u77 77),Z5871,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1974 u118 118),Z7066,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3264,Z4335⟩,⟨⟨(R u85 Z1185 85),(R (R Z6210 u74 74) u116 116),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2204,(R (R Z7269 u74 74) u122 122),Z2204,Z2204⟩,Z3498,Z4697⟩⟩,⟨⟨⟨Z293,Z5182,Z293,Z293⟩,⟨Z1519,Z6723,Z1519,Z1519⟩,⟨(R u112 Z2431 112),(R (R (R Z7558 u82 82) u118 118) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3831⟩,⟨⟨Z558,Z5603,Z558,Z558⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z6926 u116 116),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7819 u55 55) u116 116) u119 119),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4131⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R (R Z6016 u55 55) u119 119),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z2025,(R Z7142 u122 122),Z2025,Z2025⟩,Z3326,Z4399⟩,⟨⟨(R u96 Z1235 96),(R Z6350 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2233,(R (R Z7315 u82 82) u118 118),Z2233,Z2233⟩,Z3564,Z4741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21058 ok21058)
