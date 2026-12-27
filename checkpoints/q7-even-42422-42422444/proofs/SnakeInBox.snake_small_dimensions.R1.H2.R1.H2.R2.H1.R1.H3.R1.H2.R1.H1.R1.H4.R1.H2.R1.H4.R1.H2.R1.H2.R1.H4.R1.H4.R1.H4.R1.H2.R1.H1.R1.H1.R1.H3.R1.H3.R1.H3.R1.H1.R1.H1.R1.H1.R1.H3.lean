import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s25433 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 981902377450422358) (lf 1138821) (lf 1138821)) (node (lf 12416639157) (lf 9002920912068589207564) (lf 12416639157) (lf 12416639157)) (node (lf 1695903) (lf 137447141163046) (lf 1695903) (lf 1695903)) (lf 3473751)) (node (node (lf 1187857) (lf 84671052693530) (lf 1187857) (lf 1187857)) (node (lf 516129) (lf 8560199055398266290190) (lf 516129) (lf 516129)) (node (lf 16443662547) (lf 1044942872669356082) (lf 16443662547) (lf 16443662547)) (lf 900827137522073616)) (node (node (lf 103914386186381) (lf 84664945688584) (lf 103914386186381) (lf 103914386186381)) (node (lf 51132458688581) (lf 1125984577425539098) (lf 51132458688581) (lf 51132458688581)) (lf 139105067032763) (lf 981874339568369694)) (node (node (lf 131403519221903) (lf 1107994367903711240) (lf 131403519221903) (lf 131403519221903)) (node (lf 117112082825364) (lf 115454224154660) (lf 117112082825364) (lf 117112082825364)) (lf 3440927) (lf 918833290969448500))) (node (node (node (lf 2751602697) (lf 1144052856904466556) (lf 2751602697) (lf 2751602697)) (node (lf 94905178124558541550600218) (lf 9076491716680959082510) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1621361844068098088) (lf 1044946171204288550) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3178857)) (node (node (lf 1243039680132481045) (lf 1098986069003108385) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 46734412161093) (lf 693635709831168020) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104933028021) (lf 1044950569250865202) (lf 139104933028021) (lf 139104933028021)) (lf 837759151089598488)) (node (node (lf 12819095707) (lf 108856349065224) (lf 12819095707) (lf 12819095707)) (node (lf 12322785372643846045710) (lf 945840589646413850) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 69827243729007) (lf 900812295390167080)) (node (node (lf 11879702673) (lf 1126035154961088520) (lf 11879702673) (lf 11879702673)) (node (lf 1761479) (lf 108856349179940) (lf 1761479) (lf 1761479)) (lf 3260715) (lf 963870386754863158))) (node (node (node (lf 42333143965709) (lf 9298077833243826683932) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107741) (lf 891790796242862094) (lf 8389107741) (lf 8389107741)) (node (lf 16980517037) (lf 1126034055449444390) (lf 16980517037) (lf 16980517037)) (lf 3424633)) (node (node (lf 14429905055) (lf 1098955282677071880) (lf 14429905055) (lf 14429905055)) (node (lf 118211393167559) (lf 81367216209940) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905775538391) (lf 7748542346939895201862) (lf 136905775538391) (lf 136905775538391)) (lf 810737553593761820)) (node (node (lf 26940786663461) (lf 135247849373704) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965263) (lf 7453367395972985421850) (lf 7583965263) (lf 7583965263)) (lf 1056889) (lf 819749701120606252)) (node (node (lf 33538661834789) (lf 7748326142271943819276) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626072694811) (lf 1107994367903711268) (lf 67626072694811) (lf 67626072694811)) (lf 3350935) (lf 918844286085726280))) (node (node (node (lf 7527046280383705464964) (lf 9372062981116543303732) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228309039) (lf 1107963581577904142) (lf 4228309039) (lf 4228309039)) (node (lf 139654084813006) (lf 1071965570347876394) (lf 139654084813006) (lf 139654084813006)) (lf 3408255)) (node (node (lf 1270064576834273307) (lf 1107963581577674760) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 15570903236) (lf 1044916484390141972) (lf 15570903236) (lf 15570903236)) (node (lf 136905708437736) (lf 9076743951245441122378) (lf 136905708437736) (lf 136905708437736)) (lf 1144003926019784732)) (node (node (lf 33538124898341) (lf 127550328553480) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089988771796639938) (lf 9002956948562189631514) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 3178773) (lf 900815593925050414)) (node (node (lf 65424767508531) (lf 891789696731267084) (lf 65424767508531) (lf 65424767508531)) (node (lf 8389369947) (lf 108856349114406) (lf 8389369947) (lf 8389369947)) (lf 3293515) (lf 1135019269370642508)))) (node (node (node (node (lf 1597579) (lf 1135024766928781398) (lf 1597579) (lf 1597579)) (node (lf 12416622761) (lf 9224317869750525509644) (lf 12416622761) (lf 12416622761)) (node (lf 663585) (lf 1044942872669356070) (lf 663585) (lf 663585)) (lf 3375457)) (node (node (lf 97316511015053) (lf 8657453092) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564861) (lf 8781596013080202592270) (lf 1564861) (lf 1564861)) (node (lf 1126035163149394130) (lf 945864778902454322) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 954870333050617872)) (node (node (lf 103364630364300) (lf 891797393312530440) (lf 103364630364300) (lf 103364630364300)) (node (lf 12249052440094493409292) (lf 891797393312628762) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1144052860663316666) (lf 1135014319085289502)) (node (node (lf 130853696299150) (lf 1071967769371164680) (lf 130853696299150) (lf 130853696299150)) (node (lf 65426781003847) (lf 135247849373732) (lf 65426781003847) (lf 65426781003847)) (lf 3178789) (lf 954870335466537012))) (node (node (node (lf 22541666230281) (lf 7527028270378879615000) (lf 22541666230281) (lf 22541666230281)) (node (lf 137451705696443) (lf 78068681310222) (lf 137451705696443) (lf 137451705696443)) (node (lf 136904835670185) (lf 1044950569250865190) (lf 136904835670185) (lf 136904835670185)) (lf 3244399)) (node (node (lf 117108525703317) (lf 1098993765584617505) (lf 117108525703317) (lf 117108525703317)) (node (lf 117111747322053) (lf 9076491719979493965844) (lf 117111747322053) (lf 117111747322053)) (node (lf 1135043461982863540) (lf 1126027458379579442) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 918823944382414872)) (node (node (lf 270361) (lf 130849265975304) (lf 270361) (lf 270361)) (node (lf 131405532717255) (lf 1107970178647670810) (lf 131405532717255) (lf 131405532717255)) (lf 14093889002893308969022) (lf 927833893154439208)) (node (node (lf 16174686381) (lf 639588116256112652) (lf 16174686381) (lf 16174686381)) (node (lf 5973401673) (lf 137447141163044) (lf 5973401673) (lf 5973401673)) (lf 3391789) (lf 900822190994817082))) (node (node (node (lf 1207006484530069517) (lf 8043555127638289121320) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16980091067) (lf 1071934784022036494) (lf 16980091067) (lf 16980091067)) (node (lf 16913399980) (lf 115454224252970) (lf 16913399980) (lf 16913399980)) (lf 3244411)) (node (node (lf 14362787998) (lf 693632409685573640) (lf 14362787998) (lf 14362787998)) (node (lf 117661570228418) (lf 945837291111497748) (lf 117661570228418) (lf 117661570228418)) (node (lf 136905775308983) (lf 8781596043866528170054) (lf 136905775308983) (lf 136905775308983)) (lf 900827138327379996)) (node (node (lf 57727112224777) (lf 108856349114376) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448785) (lf 9076680874462378754074) (lf 5436448785) (lf 5436448785)) (lf 3318163) (lf 918828892922937388)) (node (node (lf 64325255864357) (lf 76968632827916) (lf 64325255864357) (lf 64325255864357)) (node (lf 14698569931) (lf 1107996566926999588) (lf 14698569931) (lf 14698569931)) (lf 3473729) (lf 954873085252239432))) (node (node (node (lf 43432789811215) (lf 8657354760) (lf 43432789811215) (lf 43432789811215)) (node (lf 8523341871) (lf 945833992576712718) (lf 8523341871) (lf 8523341871)) (node (lf 1974385) (lf 945866977925742634) (lf 1974385) (lf 1974385)) (lf 3539327)) (node (node (lf 837756402579759242) (lf 81366410756104) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12175328519692063703115) (lf 9002920916466635718676) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2056315) (lf 9224444004624952574026) (lf 2056315) (lf 2056315)) (lf 810737553727979550)) (node (node (lf 11879686285) (lf 891820483057057800) (lf 11879686285) (lf 11879686285)) (node (lf 48933972369477) (lf 9076843004048964386842) (lf 48933972369477) (lf 48933972369477)) (lf 3408153) (lf 954858789453594670)) (node (node (lf 16577405111) (lf 945832893065084940) (lf 16577405111) (lf 16577405111)) (node (lf 6241820701) (lf 130849266024486) (lf 6241820701) (lf 6241820701)) (lf 3408207) (lf 1080977171206242382)))) (node (node (node (node (lf 13221666949) (lf 1135026963804553306) (lf 13221666949) (lf 13221666949)) (node (lf 16711622825) (lf 693632410490978318) (lf 16711622825) (lf 16711622825)) (node (lf 1990819) (lf 909835981346619430) (lf 1990819) (lf 1990819)) (lf 3490145)) (node (node (lf 11812348046) (lf 127550328455201) (lf 11812348046) (lf 11812348046)) (node (lf 1548465) (lf 9003083042754686468110) (lf 1548465) (lf 1548465)) (node (lf 66528305913909) (lf 1107994367903711282) (lf 66528305913909) (lf 66528305913909)) (lf 1144003925214478352)) (node (node (lf 1288063580436160538) (lf 1071941381091704840) (lf 1288063580436160538) (lf 1288063580436160538)) (node (lf 13758931085) (lf 1071941381091803162) (lf 13758931085) (lf 13758931085)) (lf 14020102025499227619420) (lf 783718705078321192)) (node (node (lf 3288719401) (lf 1044950569250865160) (lf 3288719401) (lf 3288719401)) (node (lf 1540295949653041222) (lf 108856349114404) (lf 1540295949653041222) (lf 1540295949653041222)) (lf 3309861) (lf 1080962877555081268))) (node (node (node (lf 9597722763) (lf 9371702677753190219800) (lf 9597722763) (lf 9597722763)) (node (lf 4094124085) (lf 1044913185855143950) (lf 4094124085) (lf 4094124085)) (node (lf 136355079848104) (lf 1126015363751493670) (lf 136355079848104) (lf 136355079848104)) (lf 3506545)) (node (node (lf 117110136348821) (lf 76968364179464) (lf 117110136348821) (lf 117110136348821)) (node (lf 954873085387358340) (lf 882786895388770324) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69827109511255) (lf 8560181070686570725444) (lf 69827109511255) (lf 69827109511255)) (lf 981874339165716504)) (node (node (lf 160532187643941) (lf 2818883592) (lf 160532187643941) (lf 160532187643941)) (node (lf 131405532717199) (lf 909811792090644506) (lf 131405532717199) (lf 131405532717199)) (lf 17114816751) (lf 981877088682983464)) (node (node (lf 8855234388183685070992) (lf 8781289767206029213708) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120901717) (lf 1044942872669356068) (lf 8120901717) (lf 8120901717)) (lf 3227955) (lf 954865386523361338))) (node (node (node (lf 112710479126669) (lf 8043699242826365239336) (lf 112710479126669) (lf 112710479126669)) (node (lf 12684992669) (lf 78068681359374) (lf 12684992669) (lf 12684992669)) (node (lf 69826572574799) (lf 135247849472042) (lf 69826572574799) (lf 69826572574799)) (lf 3375485)) (node (node (lf 84628054252200188107194376) (lf 78068681129992) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 40136939708425) (lf 1107966880112754708) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117028513516011702) (lf 9003056051943247773766) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 927848736091652124)) (node (node (lf 15570698409) (lf 130849266024456) (lf 15570698409) (lf 15570698409)) (node (lf 50033618231379) (lf 8560181047596826542106) (lf 50033618231379) (lf 50033618231379)) (lf 3482023) (lf 954870334929666092)) (node (node (lf 93091568025198314593222676) (lf 909804095509151756) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14698504347) (lf 1108000964973576228) (lf 14698504347) (lf 14698504347)) (lf 3178821) (lf 1117002669690388552))) (node (node (node (lf 5301985295) (lf 78073982910478) (lf 5301985295) (lf 5301985295)) (node (lf 12819325087) (lf 8781532962685419290638) (lf 12819325087) (lf 12819325087)) (node (lf 13577380161131920359472) (lf 1126010965704917034) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 734173610343907344)) (node (node (lf 981886983952621706) (lf 891794094777597960) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 120410416455883) (lf 84665751076890) (lf 120410416455883) (lf 120410416455883)) (node (lf 69827243499579) (lf 9003083080138081812562) (lf 69827243499579) (lf 69827243499579)) (lf 900809546275553310)) (node (node (lf 26941189349415) (lf 1098986069003108360) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 9076897047244492931098) (lf 64327135158293) (lf 64327135158293)) (lf 3277083) (lf 1116988376039227438)) (node (node (lf 3825655861) (lf 7453376395475658784780) (lf 3825655861) (lf 3825655861)) (node (lf 1794263) (lf 107756703334438) (lf 1794263) (lf 1794263)) (lf 3227987) (lf 1144027565989544014)))) (node (node (node (node (lf 581641) (lf 1144046257687216240) (lf 581641) (lf 581641)) (node (lf 32439015923739) (lf 7305604285601620901902) (lf 32439015923739) (lf 32439015923739)) (node (lf 66528037642281) (lf 1098987168514752550) (lf 66528037642281) (lf 66528037642281)) (lf 3228003)) (node (node (lf 46731190542357) (lf 135247849472033) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630403) (lf 9224480000436622770190) (lf 1630403) (lf 1630403)) (node (lf 1675407238955171892) (lf 1071967769371164722) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 878294296514854936)) (node (node (lf 12819095707) (lf 2550431752) (lf 12819095707) (lf 12819095707)) (node (lf 61028197556295) (lf 84665751126042) (lf 61028197556295) (lf 61028197556295)) (lf 16980599029) (lf 819747502097350696)) (node (node (lf 7583703081) (lf 1071984262045827080) (lf 7583703081) (lf 7583703081)) (node (lf 135804116164807) (lf 130849266024484) (lf 135804116164807) (lf 135804116164807)) (lf 3424553) (lf 1144021519816441908))) (node (node (node (lf 13624270987) (lf 6862999529118679597084) (lf 13624270987) (lf 13624270987)) (node (lf 4094074925) (lf 1125977980355772430) (lf 4094074925) (lf 4094074925)) (node (lf 8255266891) (lf 1126027458379579430) (lf 8255266891) (lf 8255266891)) (lf 3342709)) (node (node (lf 954862087519248516) (lf 891789696731021320) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 5302198343) (lf 1044916484390027284) (lf 5302198343) (lf 5302198343)) (node (lf 1684415537923154006) (lf 9076707919149887209540) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 756694358065217564)) (node (node (lf 3691323431) (lf 111055640772616) (lf 3691323431) (lf 3691323431)) (node (lf 16040714383) (lf 1098962979258777626) (lf 16040714383) (lf 16040714383)) (lf 17114783935) (lf 1144006675268616232)) (node (node (lf 168229171789875) (lf 693631310979350540) (lf 168229171789875) (lf 168229171789875)) (node (lf 8120901657) (lf 945864778902454308) (lf 8120901657) (lf 8120901657)) (lf 3424565) (lf 1080966176089964602))) (node (node (node (lf 112711552835717) (lf 8043618184630142189620) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228341815) (lf 945833992576647182) (lf 4228341815) (lf 4228341815)) (node (lf 69826438094895) (lf 1071964470836232234) (lf 69826438094895) (lf 69826438094895)) (lf 3473789)) (node (node (lf 32437673631771) (lf 945833992576417800) (lf 32437673631771) (lf 32437673631771)) (node (lf 127556839325892) (lf 1107966880112787476) (lf 127556839325892) (lf 127556839325892)) (node (lf 113643749955258445950943288) (lf 9224444002425929318470) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 963877533110681628)) (node (node (lf 1342130966160048171) (lf 107756703334408) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 120410953392339) (lf 9224263834251578359834) (lf 120410953392339) (lf 120410953392339)) (lf 3375377) (lf 1144008874291871788)) (node (node (lf 134152768102548) (lf 1098955282677284876) (lf 134152768102548) (lf 134152768102548)) (node (lf 138003407790235) (lf 1126030756914511908) (lf 138003407790235) (lf 138003407790235)) (lf 3293511) (lf 954875284275494988))) (node (node (node (lf 927828394321764490) (lf 882786895388745748) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 17114325175) (lf 9002902898769591320590) (lf 17114325175) (lf 17114325175)) (node (lf 16175145137) (lf 1126030756914511914) (lf 16175145137) (lf 16175145137)) (lf 783715955024183312)) (node (node (lf 85837127663781805736280076) (lf 1098959680723648520) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 981896882577490058) (lf 945840589646364698) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140204713140467) (lf 9076897093423981297774) (lf 140204713140467) (lf 140204713140467)) (lf 927831144039825438)) (node (node (lf 61026049810471) (lf 945864778902454280) (lf 61026049810471) (lf 61026049810471)) (node (lf 117112149942421) (lf 3355754532) (lf 117112149942421) (lf 117112149942421)) (lf 3391773) (lf 878301994975412276)) (node (node (lf 3825639449) (lf 9002902897670079692812) (lf 3825639449) (lf 3825639449)) (node (lf 1761487) (lf 127550328553510) (lf 1761487) (lf 1761487)) (lf 3391829) (lf 1117009266760155220))))) (node (node (node (node (node (lf 1335429) (lf 1080981569252753494) (lf 1335429) (lf 1335429)) (node (lf 12416639145) (lf 9076707888363561631756) (lf 12416639145) (lf 12416639145)) (node (lf 2089119) (lf 891820483057057830) (lf 2089119) (lf 2089119)) (lf 3391835)) (node (node (lf 82209907429036952849072140) (lf 891797393312587802) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1056831) (lf 8781559984283183562766) (lf 1056831) (lf 1056831)) (node (lf 16846348531) (lf 1071964470836232242) (lf 16846348531) (lf 16846348531)) (lf 918823943845543952)) (node (node (lf 846763051944411276) (lf 84665214124040) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 42336231399437) (lf 84665214222362) (lf 42336231399437) (lf 42336231399437)) (lf 140204578857179) (lf 1080953531370700830)) (node (node (lf 131404458745999) (lf 1126008766681628680) (lf 131404458745999) (lf 131404458745999)) (node (lf 134154714497172) (lf 127550328455204) (lf 134154714497172) (lf 134154714497172)) (lf 3473695) (lf 918841538447507508))) (node (node (node (lf 2751668233) (lf 6198817656675055681552) (lf 2751668233) (lf 2751668233)) (node (lf 138001394393243) (lf 9224065669270903930894) (lf 138001394393243) (lf 138001394393243)) (node (lf 1621361843598065704) (lf 1071967769371164710) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3211625)) (node (node (lf 1243039680132513813) (lf 1107993268392067105) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 178125984563269) (lf 7231817312605183361044) (lf 178125984563269) (lf 178125984563269)) (node (lf 136905641074869) (lf 1071972167417741362) (lf 136905641074869) (lf 136905641074869)) (lf 878304192119652376)) (node (node (lf 1302671) (lf 111055640756232) (lf 1302671) (lf 1302671)) (node (lf 12322920481182758551566) (lf 1044919782924959770) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 115457138711704186634747966) (lf 900827139132686376)) (node (node (lf 16174686383) (lf 5682236762817187397644) (lf 16174686383) (lf 16174686383)) (node (lf 2023639) (lf 111055640870948) (lf 2023639) (lf 2023639)) (lf 3309867) (lf 981891933365026870))) (node (node (node (lf 42334217707533) (lf 9298113862040845713436) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685107381) (lf 909805195020779534) (lf 12685107381) (lf 12685107381)) (node (lf 16174915757) (lf 107756703334442) (lf 16174915757) (lf 16174915757)) (lf 3449251)) (node (node (lf 12215107736) (lf 1107962482066030600) (lf 12215107736) (lf 12215107736)) (node (lf 963883583378350274) (lf 882786895388786708) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 136905775538359) (lf 8560199086184591867974) (lf 136905775538359) (lf 136905775538359)) (lf 819744752848519196)) (node (node (lf 22542605918217) (lf 137447141064712) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465169) (lf 7748515301152875118618) (lf 5436465169) (lf 5436465169)) (lf 1056881) (lf 837764099630121004)) (node (node (lf 29140480991253) (lf 9076491715581447454732) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626072629275) (lf 1126008766681628708) (lf 67626072629275) (lf 67626072629275)) (lf 3375425) (lf 918844288233209928))) (node (node (node (lf 7527046286980775231620) (lf 9298113888429124780108) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228309023) (lf 1125977980355821582) (lf 4228309023) (lf 4228309023)) (node (lf 139654084812974) (lf 1098987168514752554) (lf 139654084812974) (lf 139654084812974)) (lf 3441023)) (node (node (lf 1270064576834289691) (lf 1125977980355592200) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1663051) (lf 7453376399873705295892) (lf 1663051) (lf 1663051)) (node (lf 136905708437688) (lf 9224317903835385970762) (lf 136905708437688) (lf 136905708437688)) (lf 756694358199435294)) (node (node (lf 24741897609229) (lf 134148203626504) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089990970819895490) (lf 9076743924857162055706) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 3277077) (lf 900827139535339566)) (node (node (lf 34638307680295) (lf 1125976880844193804) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869853) (lf 111055640805414) (lf 6241869853) (lf 6241869853)) (lf 3342667) (lf 1144026466477916236)))) (node (node (node (node (lf 106663500660868) (lf 1144031964036055126) (lf 106663500660868) (lf 106663500660868)) (node (lf 12416622745) (lf 666610812726706190) (lf 12416622745) (lf 12416622745)) (node (lf 12987084339227268874272) (lf 1071964470836232230) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3408225)) (node (node (lf 96766755192972) (lf 135247849357345) (lf 96766755192972) (lf 96766755192972)) (node (lf 1564857) (lf 9224317870850037137422) (lf 1564857) (lf 1564857)) (node (lf 2007157) (lf 1044943972181000242) (lf 2007157) (lf 2007157)) (lf 981874338628845584)) (node (node (lf 103364630315148) (lf 909811792090447880) (lf 103364630315148) (lf 103364630315148)) (node (lf 13758980293) (lf 909811792090546202) (lf 13758980293) (lf 13758980293)) (lf 1135045111048782010) (lf 1144003926154002462)) (node (node (lf 130854635823246) (lf 1098989367538040840) (lf 130854635823246) (lf 130854635823246)) (node (lf 12618104419557713788998) (lf 137447141064740) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3195173) (lf 963869287243235380))) (node (node (node (lf 40133852274697) (lf 7600815246673852039192) (lf 40133852274697) (lf 40133852274697)) (node (lf 137451571470490) (lf 891790796242845710) (lf 137451571470490) (lf 137451571470490)) (node (lf 136355549880520) (lf 1071972167417741350) (lf 136355549880520) (lf 136355549880520)) (lf 3285391)) (node (node (lf 117108257235077) (lf 639588113840177160) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747289221) (lf 9224065672569438814228) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117027414004367540) (lf 1108016358136594482) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 927831143637172248)) (node (node (lf 270353) (lf 134148203511816) (lf 270353) (lf 270353)) (node (lf 113813078204559) (lf 1125984577425588250) (lf 113813078204559) (lf 113813078204559)) (lf 140204578889967) (lf 954855490918711336)) (node (node (lf 11879653521) (lf 7305550241306580729868) (lf 11879653521) (lf 11879653521)) (node (lf 8120901719) (lf 891820483057057828) (lf 8120901719) (lf 8120901719)) (lf 3457327) (lf 900827140340645946))) (node (node (node (lf 112711552835723) (lf 9371720700947792756776) (lf 112711552835723) (lf 112711552835723)) (node (lf 12685058221) (lf 1098956382188912654) (lf 12685058221) (lf 12685058221)) (node (lf 16107798700) (lf 127550328553514) (lf 16107798700) (lf 16107798700)) (lf 3277179)) (node (node (lf 1253401) (lf 78067741605896) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 1044916484390043668) (lf 1646665) (lf 1646665)) (node (lf 140204310192311) (lf 9076743949046417866822) (lf 140204310192311) (lf 140204310192311)) (lf 918823944650850332)) (node (node (lf 89464347826477860678582280) (lf 111055640805384) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436416017) (lf 9224254827052323602458) (lf 5436416017) (lf 5436416017)) (lf 3350935) (lf 918841537910636588)) (node (node (lf 64325524299813) (lf 76969169698828) (lf 64325524299813) (lf 64325524299813)) (node (lf 16846119123) (lf 1126010965704917028) (lf 16846119123) (lf 16846119123)) (lf 3506497) (lf 963880282359513160))) (node (node (node (lf 43433863553039) (lf 2818842632) (lf 43433863553039) (lf 43433863553039)) (node (lf 8523341855) (lf 1071934784022134798) (lf 8523341855) (lf 8523341855)) (node (lf 13577380161132323209264) (lf 1071967769371164714) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 734170311808974864)) (node (node (lf 981871590655615114) (lf 81366679191560) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1486246156383649867) (lf 9003056024455457079316) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 69827377979483) (lf 9076897073632771997770) (lf 69827377979483) (lf 69827377979483)) (lf 819744752982736926)) (node (node (lf 12684992653) (lf 909834881834975240) (lf 12684992653) (lf 12684992653)) (node (lf 51132995625029) (lf 9224416956638909235226) (lf 51132995625029) (lf 51132995625029)) (lf 3424537) (lf 963865988708352046)) (node (node (lf 16577454263) (lf 1107962482066341900) (lf 16577454263) (lf 16577454263)) (node (lf 8389369933) (lf 134148203560998) (lf 8389369933) (lf 8389369933)) (lf 3457359) (lf 1117005968225271886)))) (node (node (node (node (lf 107762072780933) (lf 1144034163059310682) (lf 107762072780933) (lf 107762072780933)) (node (lf 16711622809) (lf 693632410759413774) (lf 16711622809) (lf 16711622809)) (node (lf 16241934498) (lf 945864778902454310) (lf 16241934498) (lf 16241934498)) (lf 3514795)) (node (node (lf 11812348044) (lf 130849265991713) (lf 11812348044) (lf 11812348044)) (node (lf 1515697) (lf 9076870019049658892302) (lf 1515697) (lf 1515697)) (node (lf 68727329169461) (lf 1126008766681628722) (lf 68727329169461) (lf 68727329169461)) (lf 734172511369134104)) (node (node (lf 10551816850933027127310) (lf 1098962979258581000) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 112713499443340) (lf 1098962979258679322) (lf 112713499443340) (lf 112713499443340)) (lf 114852675792889672658288700) (lf 878297596123529256)) (node (node (lf 3288703017) (lf 1098993765584617480) (lf 3288703017) (lf 3288703017)) (node (lf 14430134471) (lf 111055640805412) (lf 14430134471) (lf 14430134471)) (lf 3326245) (lf 1116991674574110772))) (node (node (node (lf 10403029131) (lf 7822320290746845429784) (lf 10403029131) (lf 10403029131)) (node (lf 4094124077) (lf 1071934784022020110) (lf 4094124077) (lf 4094124077)) (node (lf 8255299691) (lf 1071984262045827110) (lf 8255299691) (lf 8255299691)) (lf 3178869)) (node (node (lf 810733705035423876) (lf 76968632614920) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 954875284410613892) (lf 891794094777729044) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69827109511223) (lf 8781541999571487998020) (lf 69827109511223) (lf 69827109511223)) (lf 1080953530968047640)) (node (node (lf 160532187676709) (lf 3355754504) (lf 160532187676709) (lf 160532187676709)) (node (lf 16040714439) (lf 945840589646479386) (lf 16040714439) (lf 16040714439)) (lf 140204578824383) (lf 1080956280485314600)) (node (node (lf 32439284441139) (lf 9076437672385918910476) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973385241) (lf 1071964470836232228) (lf 5973385241) (lf 5973385241)) (lf 3277107) (lf 963872585778118714))) (node (node (node (lf 112711552868493) (lf 8043735271623384268840) (lf 112711552868493) (lf 112711552868493)) (node (lf 16980091053) (lf 882783596853936142) (lf 16980091053) (lf 16980091053)) (node (lf 69826572574767) (lf 137447141163050) (lf 69826572574767) (lf 69826572574767)) (lf 3391869)) (node (node (lf 12416393365) (lf 882783596853706760) (lf 12416393365) (lf 12416393365)) (node (lf 57729259986953) (lf 1125981278890672148) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144050111280234678) (lf 9224416980828165046342) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 954852741669879836)) (node (node (lf 15570763945) (lf 134148203560968) (lf 15570763945) (lf 15570763945)) (node (lf 185823237144659) (lf 8781541976481743814682) (lf 185823237144659) (lf 185823237144659)) (lf 3514795) (lf 963864889196724268)) (node (node (lf 134702591025301) (lf 945832893064986636) (lf 134702591025301) (lf 134702591025301)) (node (lf 16846119067) (lf 1126015363751493668) (lf 16846119067) (lf 16846119067)) (lf 3260741) (lf 1135017068199903304))) (node (node (node (lf 43433863667727) (lf 78073983025166) (lf 43433863667727) (lf 43433863667727)) (node (lf 17114325179) (lf 9224254820455253835790) (lf 17114325179) (lf 17114325179)) (node (lf 16175194345) (lf 1071972167417741354) (lf 16175194345) (lf 16175194345)) (lf 756694357259911184)) (node (node (lf 1286173) (lf 909808493555515400) (lf 1286173) (lf 1286173)) (node (lf 981897982156300482) (lf 882790193923653658) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13946306041455445885018) (lf 9076870056433054236754) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 900827138461597726)) (node (node (lf 26941189316623) (lf 1107993268392067080) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 9224470999834437779482) (lf 64327135043605) (lf 64327135043605)) (lf 3293467) (lf 1135002774548742190)) (node (node (lf 3825655849) (lf 7748524300655548481548) (lf 3825655849) (lf 3825655849)) (node (lf 1794255) (lf 108856349179942) (lf 1794255) (lf 1794255)) (lf 3277139) (lf 963886879429279828)))) (node (node (node (node (lf 319503) (lf 1135043456478969976) (lf 319503) (lf 319503)) (node (lf 67623924949035) (lf 7453178238191565750286) (lf 67623924949035) (lf 67623924949035)) (node (lf 62129453998121) (lf 1107994367903711270) (lf 62129453998121) (lf 62129453998121)) (lf 3260771)) (node (node (lf 46732801155093) (lf 891820483057057825) (lf 46732801155093) (lf 46732801155093)) (node (lf 1663171) (lf 693635708891643924) (lf 1663171) (lf 1663171)) (node (lf 139104933028083) (lf 1098989367538040882) (lf 139104933028083) (lf 139104933028083)) (lf 783715955561054232)) (node (node (lf 1302683) (lf 2818867208) (lf 1302683) (lf 1302683)) (node (lf 43435743043599) (lf 882790193923702810) (lf 43435743043599) (lf 43435743043599)) (lf 16980549821) (lf 878301994170105896)) (node (node (lf 7583703057) (lf 1099005860212703240) (lf 7583703057) (lf 7583703057)) (node (lf 14430134471) (lf 135247849406500) (lf 14430134471) (lf 14430134471)) (lf 3457321) (lf 837769597188259894))) (node (node (node (lf 13624369291) (lf 8043591149838238384156) (lf 13624369291) (lf 13624369291)) (node (lf 4094074909) (lf 78068144455694) (lf 4094074909) (lf 4094074909)) (node (lf 8255266859) (lf 1099009158747635750) (lf 8255266859) (lf 8255266859)) (lf 3211639)) (node (node (lf 12282224793) (lf 909804095508938760) (lf 12282224793) (lf 12282224793)) (node (lf 5839069255) (lf 1071938082556903444) (lf 5839069255) (lf 5839069255)) (node (lf 1684415537923153974) (lf 9224281871739832057924) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 878294296783290396)) (node (node (lf 3691372583) (lf 115454224154632) (lf 3691372583) (lf 3691372583)) (node (lf 1071970524325265550) (lf 1107970178647736346) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114718399) (lf 1144021519011135528)) (node (node (lf 168229171806259) (lf 693631311247785996) (lf 168229171806259) (lf 168229171806259)) (node (lf 1794139) (lf 1044943972181000228) (lf 1794139) (lf 1794139)) (lf 3359035) (lf 1116994973108994106))) (node (node (node (lf 112711552966797) (lf 7600959377255090946100) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341807) (lf 1044913185855193102) (lf 4228341807) (lf 4228341807)) (node (lf 13503584176538449985582) (lf 1126007667169984554) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3506557)) (node (node (lf 50029859676187) (lf 1044913185854963720) (lf 50029859676187) (lf 50029859676187)) (node (lf 13490503876) (lf 1125981278890704916) (lf 13490503876) (lf 13490503876)) (node (lf 113643749955258445950812216) (lf 9076897071433748742214) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 981874339434151964)) (node (node (lf 1342130966965354539) (lf 108856349179912) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 133605361361107) (lf 9076707896060143026202) (lf 133605361361107) (lf 133605361361107)) (lf 3440913) (lf 810743601377476654)) (node (node (lf 134153036538004) (lf 1107962482066243596) (lf 134153036538004) (lf 134153036538004)) (node (lf 1126020317460381850) (lf 1108019656671526948) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162443) (lf 963882481382768716))) (node (node (node (lf 927837190414786698) (lf 945837291111456788) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819226783) (lf 9076689875064563744782) (lf 12819226783) (lf 12819226783)) (node (lf 132507124957360) (lf 1126034055449444394) (lf 132507124957360) (lf 132507124957360)) (lf 810737552788455440)) (node (node (lf 85837127663781805736230924) (lf 1107966880112607240) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 981897982089117834) (lf 1071941381091786778) (lf 981897982089117834) (lf 981897982089117834)) (lf 140204713140443) (lf 954852741804097566)) (node (node (lf 61026049810447) (lf 1044943972181000200) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704470319253) (lf 107756703236132) (lf 134704470319253) (lf 134704470319253)) (lf 3490077) (lf 837768497676632116)) (node (node (lf 8120639541) (lf 9076689873965052117004) (lf 8120639541) (lf 8120639541)) (node (lf 2089175) (lf 130849266090022) (lf 2089175) (lf 2089175)) (lf 3424597) (lf 1135023665269669972))))) (node (node (node (node (node (lf 1597573) (lf 1117010366271782998) (lf 1597573) (lf 1597573)) (node (lf 12416639129) (lf 9224281840953506480140) (lf 12416639129) (lf 12416639129)) (node (lf 1144034166482518174) (lf 909834881834975270) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3440987)) (node (node (lf 82209907429036952849072136) (lf 2550431777) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 401441) (lf 9076707889463073259534) (lf 401441) (lf 401441)) (node (lf 16577880275) (lf 1126007667169984562) (lf 16577880275) (lf 16577880275)) (lf 927831143100301328)) (node (node (lf 86321998758028) (lf 84665750994952) (lf 86321998758028) (lf 86321998758028)) (node (lf 12249052440094493458500) (lf 84665751093274) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 1144052860663513306) (lf 1116982328389730334)) (node (node (lf 104465417232526) (lf 945866977925742600) (lf 104465417232526) (lf 104465417232526)) (node (lf 134154714382484) (lf 130849265991716) (lf 134154714382484) (lf 134154714382484)) (lf 3490079) (lf 927840490224205876))) (node (node (node (lf 4899151881) (lf 7379400274593406222360) (lf 4899151881) (lf 4899151881)) (node (lf 138001528610971) (lf 78067876003854) (lf 138001528610971) (lf 138001528610971)) (node (lf 136905372803273) (lf 1098989367538040870) (lf 136905372803273) (lf 136905372803273)) (lf 3309929)) (node (node (lf 86321931657349) (lf 909835981346619425) (lf 86321931657349) (lf 86321931657349)) (node (lf 178126521434181) (lf 7748326146669990330388) (lf 178126521434181) (lf 178126521434181)) (node (lf 139104664330421) (lf 1126015363751493682) (lf 139104664330421) (lf 139104664330421)) (lf 900809545872900120)) (node (node (lf 270367) (lf 115454224138248) (lf 270367) (lf 270367)) (node (lf 12322920481182758518798) (lf 1071941381091835930) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 14093889002893577470014) (lf 918826693899681832)) (node (node (lf 11879686313) (lf 639588115450806284) (lf 11879686313) (lf 11879686313)) (node (lf 16577650887) (lf 115454224252964) (lf 16577650887) (lf 16577650887)) (lf 3326251) (lf 1135007172595253302))) (node (node (node (lf 42334217805837) (lf 6862999530218191224862) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685107373) (lf 945833992576614414) (lf 12685107373) (lf 12685107373)) (node (lf 16980222125) (lf 108856349179946) (lf 16980222125) (lf 16980222125)) (lf 3187075)) (node (node (lf 14362591384) (lf 1125976880843948040) (lf 14362591384) (lf 14362591384)) (node (lf 113263121064130) (lf 891794094777745428) (lf 113263121064130) (lf 113263121064130)) (node (lf 140204444672215) (lf 9076707920249398837318) (lf 140204444672215) (lf 140204444672215)) (lf 837759151358033948)) (node (node (lf 57727112241189) (lf 3355787272) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436448841) (lf 8560172040397571784730) (lf 5436448841) (lf 5436448841)) (lf 3187075) (lf 900814494413422636)) (node (node (lf 64324987412517) (lf 9224065668171392303116) (lf 64324987412517) (lf 64324987412517)) (node (lf 12765696388745191374874) (lf 945866977925742628) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3408193) (lf 927851485340483656))) (node (node (node (lf 1171471) (lf 2416189448) (lf 1171471) (lf 1171471)) (node (lf 8523341879) (lf 891790796242960398) (lf 8523341879) (lf 8523341879)) (node (lf 131957436039342) (lf 1107994367903711274) (lf 131957436039342) (lf 131957436039342)) (lf 3473791)) (node (node (lf 102815008792731) (lf 693635708220506120) (lf 102815008792731) (lf 102815008792731)) (node (lf 50033081294923) (lf 9002902902068126203924) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905708339384) (lf 9076843030437243453514) (lf 136905708339384) (lf 136905708339384)) (lf 774708756708950046)) (node (node (lf 11068316686594672508940) (lf 135247849472008) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1089990970954113218) (lf 9224317877447106904090) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3293461) (lf 918829992434565166)) (node (node (lf 65425170161715) (lf 891789696731332620) (lf 65425170161715) (lf 65425170161715)) (node (lf 6241820749) (lf 115454224187430) (lf 6241820749) (lf 6241820749)) (lf 3391821) (lf 963883580894396494)))) (node (node (node (node (lf 10000375941) (lf 1080983768276009050) (lf 10000375941) (lf 10000375941)) (node (lf 16711622837) (lf 666610812995141646) (lf 16711622837) (lf 16711622837)) (node (lf 2900074) (lf 1098986069003108390) (lf 2900074) (lf 2900074)) (lf 3440993)) (node (node (lf 9731948684) (lf 2818883617) (lf 9731948684) (lf 9731948684)) (node (lf 1564849) (lf 8781695092272004923406) (lf 1564849) (lf 1564849)) (node (lf 68727597867093) (lf 1071965570347876402) (lf 68727597867093) (lf 68727597867093)) (lf 1080953530431176720)) (node (node (lf 1302559) (lf 945840589646282760) (lf 1302559) (lf 1302559)) (node (lf 112713566560397) (lf 945840589646381082) (lf 112713566560397) (lf 112713566560397)) (lf 1144052310303523002) (lf 774711505823563816)) (node (node (lf 1450033) (lf 1107996566926999560) (lf 1450033) (lf 1450033)) (node (lf 1540279456911474758) (lf 3355787300) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 3227941) (lf 981883685752750132))) (node (node (node (lf 40134926016521) (lf 7822176175558769311768) (lf 40134926016521) (lf 40134926016521)) (node (lf 137451705688218) (lf 909805195020763150) (lf 137451705688218) (lf 137451705688218)) (node (lf 136355549880488) (lf 1098993765584617510) (lf 136355549880488) (lf 136355549880488)) (lf 3457393)) (node (node (lf 117110136316053) (lf 666609712007053320) (lf 117110136316053) (lf 117110136316053)) (node (lf 954875284611965122) (lf 81366410887188) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1135041812513849524) (lf 1126030756914511922) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 954852741401444376)) (node (node (lf 29140078370853) (lf 135247849357320) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040714443) (lf 882790193923768346) (lf 16040714443) (lf 16040714443)) (lf 17114816759) (lf 954870334661230632)) (node (node (lf 16174686377) (lf 7453124193896525578252) (lf 16174686377) (lf 16174686377)) (node (lf 5973401625) (lf 909834881834975268) (lf 5973401625) (lf 5973401625)) (lf 3162419) (lf 918836589504331834))) (node (node (node (lf 86321394720901) (lf 8043618178033072422952) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685058205) (lf 1107963581577871374) (lf 12685058205) (lf 12685058205)) (node (lf 16913105068) (lf 130849266090026) (lf 16913105068) (lf 16913105068)) (lf 3309947)) (node (node (lf 10330573028833030774804) (lf 78067875823624) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 48933166964805) (lf 1071938082556919828) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144050661371822294) (lf 9224317901636362715206) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 918841536836894748)) (node (node (lf 12349472937) (lf 115454224187400) (lf 12349472937) (lf 12349472937)) (node (lf 7583965201) (lf 7453376403172240179226) (lf 7583965201) (lf 7583965201)) (lf 3416479) (lf 927836092177694764)) (node (node (lf 64324987297813) (lf 882782497342275596) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698569883) (lf 1071972167417741348) (lf 14698569883) (lf 14698569883)) (lf 3522881) (lf 981894680869027912))) (node (node (node (lf 3154370575) (lf 8657387528) (lf 3154370575) (lf 3154370575)) (node (lf 12819325111) (lf 7305793436785970806798) (lf 12819325111) (lf 12819325111)) (node (lf 13577380161132323012656) (lf 1098989367538040874) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 878285499884830736)) (node (node (lf 981886983952629915) (lf 81367216062472) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1486246157188956235) (lf 84664945770522) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 69827377979451) (lf 9224480033421971603530) (lf 69827377979451) (lf 69827377979451)) (lf 837759151492251678)) (node (node (lf 103365905588364) (lf 1044942872669356040) (lf 103365905588364) (lf 103365905588364)) (node (lf 64327135158341) (lf 9076870025646728658970) (lf 64327135158341) (lf 64327135158341)) (lf 3490073) (lf 981880387217866798)) (node (node (lf 135252682408119) (lf 1125976880844259340) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241755165) (lf 135247849406502) (lf 6241755165) (lf 6241755165)) (lf 3162451) (lf 1135020366734786638)))) (node (node (node (node (lf 122889) (lf 1117024659922944112) (lf 122889) (lf 122889)) (node (lf 1531963) (lf 693632411296284686) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 1044943972181000230) (lf 1908841) (lf 1908841)) (lf 3162467)) (node (node (lf 1220629) (lf 108856349179937) (lf 1220629) (lf 1220629)) (node (lf 104466222612656) (lf 9224443971639603740686) (lf 104466222612656) (lf 104466222612656)) (node (lf 1675407239156768852) (lf 945866977925742642) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 734173610880778264)) (node (node (lf 1288063580436160526) (lf 1107970178647539720) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 1695823) (lf 1107970178647638042) (lf 1695823) (lf 1695823)) (lf 14020102025499227422780) (lf 810740302842593320)) (node (node (lf 3288702993) (lf 1108000964973576200) (lf 3288702993) (lf 3288702993)) (node (lf 16577650899) (lf 115454224187428) (lf 16577650899) (lf 16577650899)) (lf 3211559) (lf 1135006073083625524))) (node (node (node (lf 13624254603) (lf 6641539521041959993372) (lf 13624254603) (lf 13624254603)) (node (lf 4094124061) (lf 1098956382188896270) (lf 4094124061) (lf 4094124061)) (node (lf 7449960523) (lf 1099005860212703270) (lf 7449960523) (lf 7449960523)) (lf 3277173)) (node (node (lf 954848893111279748) (lf 76969169485832) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1630279) (lf 909808493555646484) (lf 1630279) (lf 1630279)) (node (lf 66528440148023) (lf 7748542345840383574084) (lf 66528440148023) (lf 66528440148023)) (lf 1144003925751349272)) (node (node (lf 30239724216359) (lf 107756703236104) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893165199) (lf 1044919782925025306) (lf 13893165199) (lf 13893165199)) (lf 17114816703) (lf 1116985077504344104)) (node (node (lf 1378133375436881971) (lf 9224011624975863758860) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8120901705) (lf 1098986069003108388) (lf 8120901705) (lf 8120901705)) (lf 3309875) (lf 981886984287633466))) (node (node (node (lf 95118293049477) (lf 9372062974519473537064) (lf 95118293049477) (lf 95118293049477)) (node (lf 16980091037) (lf 891790796242894862) (lf 16980091037) (lf 16980091037)) (node (lf 62129856700463) (lf 891820483057057834) (lf 62129856700463) (lf 62129856700463)) (lf 3416479)) (node (node (lf 12349284500) (lf 891790796242665480) (lf 12349284500) (lf 12349284500)) (node (lf 57729259970569) (lf 81367216242708) (lf 57729259970569) (lf 57729259970569)) (node (lf 2039929) (lf 9003083073541012045894) (lf 2039929) (lf 2039929)) (lf 954870333855924252)) (node (node (lf 127555698294953) (lf 135247849406472) (lf 127555698294953) (lf 127555698294953)) (node (lf 185823505580115) (lf 9002902905366661087258) (lf 185823505580115) (lf 185823505580115)) (lf 3547567) (lf 981879287706239020)) (node (node (lf 103366442524820) (lf 1044912086343532556) (lf 103366442524820) (lf 103366442524820)) (node (lf 138003407855819) (lf 1071984262045827108) (lf 138003407855819) (lf 138003407855819)) (lf 3293509) (lf 1135017070347386952))) (node (node (node (lf 113811198713999) (lf 1098956383061966862) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819292335) (lf 7748524301755060109326) (lf 12819292335) (lf 12819292335)) (node (lf 16175194289) (lf 1126015363751493674) (lf 16175194289) (lf 16175194289)) (lf 878294295977984016)) (node (node (lf 15944730714125) (lf 945837291111350280) (lf 15944730714125) (lf 15944730714125)) (node (lf 8043708269824413548682) (lf 891797393312612378) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13946297033705294348346) (lf 9224444009022999085138) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 918823944785068062)) (node (node (lf 34637770743847) (lf 1126007667169984520) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974726248130400518164) (lf 9224480007033692536858) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3326235) (lf 1144009973803499566)) (node (node (lf 3825655833) (lf 8560181039900245147660) (lf 3825655833) (lf 3825655833)) (node (lf 2089179) (lf 111055640870950) (lf 2089179) (lf 2089179)) (lf 3293523) (lf 981901277938794580)))) (node (node (node (node (lf 581647) (lf 1144050655733727352) (lf 581647) (lf 581647)) (node (lf 67623924949019) (lf 7748326143371455447054) (lf 67623924949019) (lf 67623924949019)) (node (lf 66527500509225) (lf 1126008766681628710) (lf 66527500509225) (lf 66527500509225)) (lf 3309923)) (node (node (lf 46732801187861) (lf 891820487016497220) (lf 46732801187861) (lf 46732801187861)) (node (lf 1728707) (lf 693635709025861652) (lf 1728707) (lf 1728707)) (node (lf 139104664576213) (lf 1107996566926999602) (lf 139104664576213) (lf 139104664576213)) (lf 810737553325326360)) (node (node (lf 105014032031887) (lf 3355738120) (lf 105014032031887) (lf 105014032031887)) (node (lf 61028197556239) (lf 891797393312661530) (lf 61028197556239) (lf 61028197556239)) (lf 139105000128700) (lf 837761900606865448)) (node (node (lf 11879702701) (lf 1126027458379579400) (lf 11879702701) (lf 11879702701)) (node (lf 16577650899) (lf 137447141097508) (lf 16577650899) (lf 16577650899)) (lf 3195179) (lf 900827140072210486))) (node (node (node (lf 1155085) (lf 7822320292945868685340) (lf 1155085) (lf 1155085)) (node (lf 8389107765) (lf 78068681326606) (lf 8389107765) (lf 8389107765)) (node (lf 7181262891) (lf 1126030756914511910) (lf 7181262891) (lf 7181262891)) (lf 3252619)) (node (node (lf 14429708441) (lf 945832893064773640) (lf 14429708441) (lf 14429708441)) (node (lf 5839118407) (lf 1098959680723779604) (lf 5839118407) (lf 5839118407)) (node (lf 1684412239320891446) (lf 9224317900536851087428) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 774708756574732316)) (node (node (lf 1324087980348211239) (lf 130849265991688) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5436465229) (lf 1125984577425653786) (lf 5436465229) (lf 5436465229)) (lf 1056895) (lf 783720904101576748)) (node (node (lf 1482805) (lf 693631311784656908) (lf 1482805) (lf 1482805)) (node (lf 67626072694859) (lf 1071965570347876388) (lf 67626072694859) (lf 67626072694859)) (lf 3391803) (lf 1135009371618508858))) (node (node (node (lf 6346382602072256233604) (lf 7896107282434980642868) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228341791) (lf 1071934784022069262) (lf 4228341791) (lf 4228341791)) (node (lf 140203907735727) (lf 909835981346619434) (lf 140203907735727) (lf 140203907735727)) (lf 3359103)) (node (node (lf 50031738724379) (lf 1071934784021839880) (lf 50031738724379) (lf 50031738724379)) (node (lf 127556839325892) (lf 891794094777843732) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905775554793) (lf 9224480031222948347974) (lf 136905775554793) (lf 136905775554793)) (lf 1080953531236483100)) (node (node (lf 1342130966965370923) (lf 111055640870920) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 133605361377491) (lf 9224281848650087874586) (lf 133605361377491) (lf 133605361377491)) (lf 3457297) (lf 819750800632234030)) (node (node (lf 1499191) (lf 1125976880844161036) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 3355787302) (lf 6241869909) (lf 6241869909)) (lf 3244363) (lf 981896879892283468))) (node (node (node (lf 927837191354318991) (lf 1098959680723755028) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325167) (lf 9224263827654508593166) (lf 17114325167) (lf 17114325167)) (node (lf 16577896691) (lf 891820483057057842) (lf 16577896691) (lf 16577896691)) (lf 837759150552727568)) (node (node (lf 86322065875085) (lf 1125981278890524680) (lf 86322065875085) (lf 86322065875085)) (node (lf 1679437) (lf 1098962979258662938) (lf 1679437) (lf 1679437)) (lf 140204713140411) (lf 954870333990141982)) (node (node (lf 61026049777679) (lf 1071965570347876360) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470204565) (lf 108856349081636) (lf 134704470204565) (lf 134704470204565)) (lf 3359007) (lf 900818892459933748)) (node (node (lf 3825541145) (lf 9224263826554996965388) (lf 3825541145) (lf 3825541145)) (node (lf 1761439) (lf 134148203626534) (lf 1761439) (lf 1761439)) (lf 3359063) (lf 1135023667417153620))))) (node (node (node (node (node (lf 1335435) (lf 1135024764781297750) (lf 1335435) (lf 1335435)) (node (lf 16711622839) (lf 8781596011980690964492) (lf 16711622839) (lf 16711622839)) (node (lf 761945) (lf 945863679390810150) (lf 761945) (lf 761945)) (lf 3318163)) (node (node (lf 82209907429036952849055752) (lf 3355738145) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 96718788214909369626001440) (lf 9224281842053018107918) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16846315731) (lf 909835981346619442) (lf 16846315731) (lf 16846315731)) (lf 954852740864573456)) (node (node (lf 103364630364308) (lf 882790193923571720) (lf 103364630364308) (lf 103364630364308)) (node (lf 12249052440094493458444) (lf 882790193923670042) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1144052860663513274) (lf 1134996726899245086)) (node (node (lf 130854635831471) (lf 1044946171204288520) (lf 130854635831471) (lf 130854635831471)) (node (lf 1761367) (lf 134148203528228) (lf 1761367) (lf 1761367)) (lf 3522847) (lf 954862087988478004))) (node (node (node (lf 4899282953) (lf 6346436649659320827928) (lf 4899282953) (lf 4899282953)) (node (lf 104466222637210) (lf 78068144439310) (lf 104466222637210) (lf 104466222637210)) (node (lf 136905372803241) (lf 1126010965704917030) (lf 136905372803241) (lf 136905372803241)) (lf 3211631)) (node (node (lf 99516339658901) (lf 909835985037639750) (lf 99516339658901) (lf 99516339658901)) (node (lf 178126521466949) (lf 9002704743684521541652) (lf 178126521466949) (lf 178126521466949)) (node (lf 1135043461982863572) (lf 1099005860212703282) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 900827138058944536)) (node (node (lf 270365) (lf 127550328438792) (lf 270365) (lf 270365)) (node (lf 13893198023) (lf 1098962979258712090) (lf 13893198023) (lf 13893198023)) (lf 14093889002893577404478) (lf 918841537642201128)) (node (node (lf 11879686289) (lf 639588115719241740) (lf 11879686289) (lf 11879686289)) (node (lf 5973401685) (lf 127550328553508) (lf 5973401685) (lf 5973401685)) (lf 3375405) (lf 1144014371850010678))) (node (node (node (lf 1206988891270283277) (lf 8043591150937750011934) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12685107357) (lf 1044913185855160334) (lf 12685107357) (lf 12685107357)) (node (lf 16913400012) (lf 111055640870954) (lf 16913400012) (lf 16913400012)) (lf 3219847)) (node (node (lf 14362787992) (lf 666610811518697480) (lf 14362787992) (lf 14362787992)) (node (lf 117661167575234) (lf 909808493555662868) (lf 117661167575234) (lf 117661167575234)) (node (lf 140204444672183) (lf 9224281872839343685702) (lf 140204444672183) (lf 140204444672183)) (lf 900809546141335580)) (node (node (lf 57727112241161) (lf 107756703268872) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965261) (lf 9002893898167406329882) (lf 7583965261) (lf 7583965261)) (lf 3252619) (lf 900827139401121836)) (node (node (lf 64324987412501) (lf 76968364376076) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696388745191309338) (lf 1071967769371164708) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3440961) (lf 954873083104755784))) (node (node (node (lf 25840603766799) (lf 2550407176) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228243487) (lf 909805195020877838) (lf 4228243487) (lf 4228243487)) (node (lf 139654017433774) (lf 1126008766681628714) (lf 139654017433774) (lf 139654017433774)) (lf 3506559)) (node (node (lf 120409073885339) (lf 81366276538376) (lf 120409073885339) (lf 120409073885339)) (node (lf 58829979623499) (lf 8560199058696801173524) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905574121656) (lf 9224416983027188301898) (lf 136905574121656) (lf 136905574121656)) (lf 783715955963707422)) (node (node (lf 11068316686594672459788) (lf 137447141163016) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1744981) (lf 9003056027753991962650) (lf 1744981) (lf 1744981)) (lf 3326229) (lf 927837191689322542)) (node (node (lf 65424633258023) (lf 909804095509250060) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369941) (lf 127550328487974) (lf 8389369941) (lf 8389369941)) (lf 3457357) (lf 981897979403911246)))) (node (node (node (node (lf 13221601413) (lf 1117012565295038554) (lf 13221601413) (lf 13221601413)) (node (lf 12416524441) (lf 693632410356760590) (lf 12416524441) (lf 12416524441)) (node (lf 1990851) (lf 1126007667169984550) (lf 1990851) (lf 1990851)) (lf 3473761)) (node (node (lf 96766755192972) (lf 8657387558) (lf 96766755192972) (lf 96766755192972)) (node (lf 1548473) (lf 9224416950041839468558) (lf 1548473) (lf 1548473)) (node (lf 68727597867061) (lf 1098987168514752562) (lf 68727597867061) (lf 68727597867061)) (lf 1134996725959720976)) (node (node (lf 1288047087694594062) (lf 1044919782924828680) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 13758980237) (lf 1044919782924927002) (lf 13758980237) (lf 13758980237)) (lf 2072701) (lf 878296496611885096)) (node (node (lf 3288719405) (lf 1126010965704917000) (lf 3288719405) (lf 3288719405)) (node (lf 1540295949653041234) (lf 107756703268900) (lf 1540295949653041234) (lf 1540295949653041234)) (lf 3260709) (lf 981891933230809140))) (node (node (node (lf 40134926082057) (lf 7895963151853741735960) (lf 40134926082057) (lf 40134926082057)) (node (lf 1548349) (lf 945833992576598030) (lf 1548349) (lf 1548349)) (node (lf 131957033337000) (lf 1108000964973576230) (lf 131957033337000) (lf 131957033337000)) (lf 3482023)) (node (node (lf 117108525670533) (lf 693631310173929480) (lf 117108525670533) (lf 117108525670533)) (node (lf 918844288368394372) (lf 81366679322644) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2023543) (lf 1126035154961088562) (lf 2023543) (lf 2023543)) (lf 954870333587488792)) (node (node (lf 160531650773029) (lf 137447141048328) (lf 160531650773029) (lf 160531650773029)) (node (lf 13893197967) (lf 891797393312727066) (lf 13893197967) (lf 13893197967)) (lf 140204578889919) (lf 963862690173468712)) (node (node (lf 16174686353) (lf 8559928838321111941132) (lf 16174686353) (lf 16174686353)) (node (lf 5973385289) (lf 945863679390810148) (lf 5973385289) (lf 5973385289)) (lf 3195187) (lf 927843788759089210))) (node (node (node (lf 95118293082253) (lf 7822338313941447966760) (lf 95118293082253) (lf 95118293082253)) (node (lf 16980091061) (lf 1125977980355788814) (lf 16980091061) (lf 16980091061)) (node (lf 1957999) (lf 134148203626538) (lf 1957999) (lf 1957999)) (lf 3342715)) (node (node (lf 10330573028833030774792) (lf 78068144259080) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 57729259987013) (lf 1098959680723795988) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144050661371822262) (lf 8781695123058330501190) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 927831143905607708)) (node (node (lf 127555698294953) (lf 127550328487944) (lf 127555698294953) (lf 127555698294953)) (node (lf 1728595) (lf 7748524308352129875994) (lf 1728595) (lf 1728595)) (lf 3449251) (lf 954857689941966892)) (node (node (lf 93091568025198314593337380) (lf 891789696731234316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846119115) (lf 1098993765584617508) (lf 16846119115) (lf 16846119115)) (lf 3547567) (lf 1080973872671359048))) (node (node (node (lf 5301854223) (lf 127550328414216) (lf 5301854223) (lf 5301854223)) (node (lf 12819325103) (lf 7453367389375915655182) (lf 12819325103) (lf 12819325103)) (node (lf 111225898279995991730552880) (lf 1107996566926999594) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 734172510832263184)) (node (node (lf 981886983818403978) (lf 882786895388639240) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1486246157188972619) (lf 84665214205978) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 68727731871803) (lf 9224416987425234813010) (lf 68727731871803) (lf 68727731871803)) (lf 878304192522305566)) (node (node (lf 1433647) (lf 1071964470836232200) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 9224443978236673507354) (lf 46734814781461) (lf 46734814781461)) (lf 3244315) (lf 1080959579020197934)) (node (node (lf 1515577) (lf 7305793435686459179020) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 137447141097510) (lf 8389369885) (lf 8389369885)) (lf 3195219) (lf 1135020368882270286)))) (node (node (node (node (lf 319497) (lf 1135039058432458864) (lf 319497) (lf 319497)) (node (lf 34638576115755) (lf 7231817309306648477710) (lf 34638576115755) (lf 34638576115755)) (node (lf 66528037642313) (lf 1071965570347876390) (lf 66528037642313) (lf 66528037642313)) (lf 3195235)) (node (node (lf 29139004497941) (lf 108860308766770) (lf 29139004497941) (lf 29139004497941)) (node (lf 1614019) (lf 9076897040647423164430) (lf 1614019) (lf 1614019)) (node (lf 1675405039931916340) (lf 1044946171204288562) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 756694357796782104)) (node (node (lf 10671579279) (lf 1125984577425457160) (lf 10671579279) (lf 10671579279)) (node (lf 44535523139655) (lf 1125984577425555482) (lf 44535523139655) (lf 44535523139655)) (lf 14020102025498824769596) (lf 878300894658461736)) (node (node (lf 7583703085) (lf 1126015363751493640) (lf 7583703085) (lf 7583703085)) (node (lf 1761491) (lf 127550328487972) (lf 1761491) (lf 1761491)) (lf 3326247) (lf 1144013272338382900))) (node (node (node (lf 10403045515) (lf 8043537106642709839900) (lf 10403045515) (lf 10403045515)) (node (lf 8389107771) (lf 1107963581577854990) (lf 8389107771) (lf 8389107771)) (node (lf 7449960491) (lf 1108013059601661990) (lf 7449960491) (lf 7449960491)) (lf 3309941)) (node (node (lf 954862087250813060) (lf 882782497342062600) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 47834058006599) (lf 945837291111481364) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826975031351) (lf 8560199085085080240196) (lf 69826975031351) (lf 69826975031351)) (lf 734173611149213724)) (node (node (lf 3154452519) (lf 108856349081608) (lf 3154452519) (lf 3154452519)) (node (lf 131405532684431) (lf 1071941381091901466) (lf 131405532684431) (lf 131405532684431)) (lf 17114783983) (lf 1134999476013858856)) (node (node (lf 168228903354419) (lf 666609713215078412) (lf 168228903354419) (lf 168228903354419)) (node (lf 5973286937) (lf 1126007667169984548) (lf 5973286937) (lf 5973286937)) (lf 3326259) (lf 981891933633462330))) (node (node (node (lf 112710479093893) (lf 7379508373079091216430) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564735) (lf 909805195020812302) (lf 1564735) (lf 1564735)) (node (lf 69826438324303) (lf 945863679390810154) (lf 69826438324303) (lf 69826438324303)) (lf 3441021)) (node (node (lf 1269787) (lf 909805195020582920) (lf 1269787) (lf 1269787)) (node (lf 128106595147973) (lf 909808493555695636) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528440393833) (lf 9076870049835984470086) (lf 66528440393833) (lf 66528440393833)) (lf 963859940924637212)) (node (node (lf 32438747504683) (lf 137447141097480) (lf 32438747504683) (lf 32438747504683)) (node (lf 185823505596499) (lf 9076689881661633511450) (lf 185823505596499) (lf 185823505596499)) (lf 3326221) (lf 1116987276527599660)) (node (node (lf 134153036562613) (lf 1071933684510408716) (lf 134153036562613) (lf 134153036562613)) (node (lf 138003407855771) (lf 1099009158747635748) (lf 138003407855771) (lf 138003407855771)) (lf 3342661) (lf 1144024267454660680))) (node (node (node (lf 783713206245908618) (lf 81366410862612) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12819292319) (lf 8781541969884674048014) (lf 12819292319) (lf 12819292319)) (node (lf 132507192074417) (lf 1099009158747635754) (lf 132507192074417) (lf 132507192074417)) (lf 774708755769425936)) (node (node (lf 85837127663781805736280084) (lf 1044916484389896200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 927853687049044106) (lf 909811792090529818) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13946306040904549089338) (lf 9224480037820018114642) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 918841536971112478)) (node (node (lf 25841409253391) (lf 909835981346619400) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 2818883620) (lf 134704470319301) (lf 134704470319301)) (lf 3375389) (lf 819754099167117364)) (node (node (lf 3825639465) (lf 8781541968785162420236) (lf 3825639465) (lf 3825639465)) (node (lf 1794207) (lf 115454224252966) (lf 1794207) (lf 1794207)) (lf 3342675) (lf 1080980469741125716)))) (node (node (node (node (lf 581671) (lf 1144052854756982908) (lf 581671) (lf 581671)) (node (lf 67623924883483) (lf 8781343811501069385742) (lf 67623924883483) (lf 67623924883483)) (node (lf 1621361844068098120) (lf 945866977925742630) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3342691)) (node (node (lf 1243022086335823893) (lf 945863679390810145) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1613893) (lf 693635709294297108) (lf 1613893) (lf 1613893)) (node (lf 139104933028053) (lf 1126010965704917042) (lf 139104933028053) (lf 139104933028053)) (lf 878301993096364056)) (node (node (lf 10671579279) (lf 107756703219720) (lf 10671579279) (lf 10671579279)) (node (lf 61028197523471) (lf 909811792090578970) (lf 61028197523471) (lf 61028197523471)) (lf 2089087) (lf 878304193193394216)) (node (node (lf 11879702697) (lf 1126030756914511880) (lf 11879702697) (lf 11879702697)) (node (lf 16577650887) (lf 107756703334436) (lf 16577650887) (lf 16577650887)) (lf 3244331) (lf 927841589735833654))) (node (node (node (lf 24740957921293) (lf 7822338307344378200092) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107757) (lf 882783596853903374) (lf 8389107757) (lf 8389107757)) (node (lf 16980517069) (lf 1108019656671526950) (lf 16980517069) (lf 16980517069)) (lf 3277175)) (node (node (lf 14429905049) (lf 1044912086343319560) (lf 14429905049) (lf 14429905049)) (node (lf 1468220762757857351) (lf 81366679339028) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1684415537855774774) (lf 8781695121958818873412) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 783715955829489692)) (node (node (lf 1384489) (lf 134148203528200) (lf 1384489) (lf 1384489)) (node (lf 5436465225) (lf 7305793443383040573466) (lf 5436465225) (lf 5436465225)) (lf 1056893) (lf 810742501865848876)) (node (node (lf 31339638579237) (lf 7231817308207136849932) (lf 31339638579237) (lf 31339638579237)) (node (lf 50033349713947) (lf 1098987168514752548) (lf 50033349713947) (lf 50033349713947)) (lf 3506491) (lf 1144016570873266234))) (node (node (node (lf 7526974222789667537028) (lf 9150548929844295155764) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8523341883) (lf 1098956382188945422) (lf 8523341883) (lf 8523341883)) (node (lf 132507191861423) (lf 945864778902454314) (lf 132507191861423) (lf 132507191861423)) (lf 3383707)) (node (node (lf 50031738740763) (lf 1098956382188716040) (lf 50031738740763) (lf 50031738740763)) (node (lf 15570903238) (lf 909808493555761172) (lf 15570903238) (lf 15570903238)) (node (lf 136905775554745) (lf 8781596046065551425610) (lf 136905775554745) (lf 136905775554745)) (lf 1116982328255512604)) (node (node (lf 1417261) (lf 115454224252936) (lf 1417261) (lf 1417261)) (node (lf 981902380739748034) (lf 8560235090792355086362) (lf 981902380739748034) (lf 981902380739748034)) (lf 3490065) (lf 837765199141748782)) (node (node (lf 31339772796967) (lf 76969169731596) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869901) (lf 107756703268902) (lf 6241869901) (lf 6241869901)) (lf 3260747) (lf 1135019267223158860))) (node (node (node (lf 927837191354310794) (lf 84664945745946) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 17114325151) (lf 7748542316153569624078) (lf 17114325151) (lf 17114325151)) (node (lf 16846332147) (lf 909834881834975282) (lf 16846332147) (lf 16846332147)) (lf 900809545336029200)) (node (node (lf 103914386186389) (lf 84664811470856) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535388921925) (lf 1107970178647621658) (lf 44535388921925) (lf 44535388921925)) (lf 139105067229403) (lf 963859941058854942)) (node (node (lf 91277957943850287122169870) (lf 1098987168514752520) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134154714497220) (lf 111055640772644) (lf 134154714497220) (lf 134154714497220)) (lf 3408159) (lf 900827139937992756)) (node (node (lf 8120639513) (lf 8560199054298754662412) (lf 8120639513) (lf 8120639513)) (node (lf 2089167) (lf 135247849472038) (lf 2089167) (lf 2089167)) (lf 3424599) (lf 1144030864524427348))))))
set_option maxRecDepth 524288 in
private def p25433 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c62a1847081a304a406840cd82520332067c129019d144e29f85128a2f14fc28b45118a7e144228ac53f0a2911b62a1846c8b0b184c2c245b78b8216da2bac5c10ae9159e2e085668aaf17042ab45738c0e15ca2b2c6070ac917ae31785ea8bcf18bc2f345ab8c5e16aa2ffc6430bfd180e32a86028bcb19542f245bd8caa16f2310c62b0c6915c631585708ac718ac2b1461d8c8e188a307c6450c6518363228620881b1874206440b8c1e102a305c60d08151826305840a8b97182420542878b960a1a2e4c5c9050d346614b8d18821f04940874111824a0442089c125022502160958084822b049408a405580aa37aa11ec23d1bc9154e095855287c70f8c6f34dc98a863722157c297055d0bde14d82f685670a5c1594361853a0d821afc29d06bd364e21e82ec855b0a5c15642c785320b1a162c29905890d8e14e836286cb0a741b242f385360bca17ac29b05e90be614d82f88b8f09446c9459982960a1c2e386430b31173e0dd85b302b5170e2e182868b9b0a1c2e785cc9af706ec0ae85b39af616ca324c017124918f608b807885930a6419b82c88c33056409b812e8beb1034693861d0c32181c31e85f50c9237cc1ab4d01806e37d2314c3bd05de35e41ab418b881a3404314418983120a340c54df7886637da702c589025d380e14e8d77890e104a2f0c4f71aee17826dbc1171b6d36f626b84bc8c0317ac31786008c7f18ac31f464b8c56192a055c00b0156031269acd35037116262068dbd0b11342e21985211a1538061e18d169bff10e41e182ee9a1713dc68586489bfb0f0430d4dfb82c6056a327c117019116962d284f70b82193a30dc61b06ad37c621d8df09bf310ec6874df78a42116a6fac11700fd189e32386268c3f187c2064df3896e13da6f8c21f1a1d37be21e8d2a9bdb10e468d449d893a104a6f5c0af04a2042a6f4c1af012111be2a1846e9b57129428e430985420d14184455d8816157408a45c5847a14fc0c78dab0b8a37926f3c127046a037407b4ddd888a37721d6c3ad0199379629f83e70926145a6f1c481053a0dec1b14631801a374a2afc6310c26157a2a9c19b069a020a07dc12704820fbc2a980fa9b77049c6dd4dc18cb615ee309857a9a0f11f420945c58ca6171217dc29906560bea2c3c2990902341a2aac5550b0d197e10f815a8b530a64209459b83f6049c1dc809701991536317859a82cf0a1c2e2854d0b52059a2b5c6430ad5156e1548384810f04a406880870ad6190c2ad456d8c2615b207dc24101f515762be86088aa315442ae457d8cbe15f22fdcdc10bf5378603a84629bbf0a5c6eec011056516be2d7863b8c8e18ea6edc3531a87350c0db42bb85760a926ecc3bd1b7137166e282a49baf0a9c6eacdc50261374e019800a9ba3174415346158c2a1032695c40d1a560baa6e7c2a31b8a04ba316c5510c59373601a800a9b9700ec005404b8096002a6e4c19b069a11c2329c6550ca5371e6e382a69ac310346b086149b8f175c2c981329b8b16442eac6070ba9370e24084129b83190c32b4dbf8546174620685d11b7b191430a4dbb87de090407b85538af6154c32d85169b73086c6a24db7806e03c26dac11701d536ce1cd8da69b6300dc0054daf839a04ca6d6c42709cd36ae13081f1050d36a60d2814c9b4f0a6416445798af203ea6c8c40b1b220dd232ec40b0cba14926d2c40b0a5219766c686088ca3197432f86509b47091c6d0c26d0529367e1498d9d851606126cdc47f0825366615482da9b2f0aa41894d03881a340c0ac42b1852e0ac26c7cd8f050d365614c800a80bb00cc02e485589061332320c53d0a8221522a7c54f0c8115e620585790caa182a6c9c05b0211364630585f98caa17e2308c5530c22102a6c7c5c31b1b197c32e4d8b97a60efc5e5456f8c7a15ba6c4c21d1885361e21484e69b0b0694125816c8b73190c2dc4d838906104a6c0c24b03ad35fe12581a5052935f613682269af718ac2d04d1f9a3e056a6bcc5dd0be135de303864c9aeb0a6c17d45bb8cbe16ea161c299058514a629e85289ae719542bc4d718c7a19222fec65f0bf915262fa84990a9218da30bc6170819176630385d89adf0c5468b454b8a9616926b6c43d05de35ae68f815c8b2f152c2cb4d69873603222eec63d0bb9167e2e886450b59151e2cf812f0a8e16326b3c36d1a95164e2a585929acb10dc687454586aa17b42a285d1088e358e17e82a69ac315142c481329abf17c41aa4d5d86da356e1aa8d59854e355e68985ec9aab004400545618c8a15826a9c0f501c135461c383569a9f06e46a183549a9b181c2fa461b8c3610326a5c40d06aa186e30d85f38c5617ca6a4c2d70855351e18584469a8b0d5c0dd8d438bea181c2da4d41838a34fe0a281309a7b079c693c40d1a4e06ea69dc1e7037534e630d840c9a6f04cc69ac5ad1a6719142c44d319a5a34be693840c9a5b07140dc4d2b9a021772694c40d0372349e30d8d258c5616ca691cd0502b5348617e8d1a9a2f345c1774d1f8b46347630385e09a37345c1764d19801e344267dc43719f5345e68585dc9a2b0bb415385db1a2719142e84d118062002a687c40d1a060572686c63d0b3d342e2a38d098c321032683c39b06c933ee67d8d05881a340e2cf8d018c7a18622cac6470b2933fe0bc8cfd886e057267dc17902b9) (q (ReplayFast.packedGroup 6 0xde46ef45b18b6217c40dc8355037a0d9c05c4f97800236d27cac36d1c413e4e21b840c9ca30fe47284f9186de0d527c7cf491f1b0fcc17c4f8b84ba08842df81129f130b5c2174f879c1204ca7c2c52b08c134de69b81b89f07070c0dc4f8189ba12a268fcd93087a347a2bbc0f7022215f42bb4f7f84d6044a012c5650baa028401282a48c4b0b5426b82a50c4a108a7bec3c106ad3dee01b8117021603a2024c30300913de60cd834d08dd3dde033826702293dd617f83010c153dce1e083549ee30db46abc3531aae0a926d5c24f1b5518962ea86249edf00e419582f69edb14642834f6b86620bda7b4cf691ed60c7418f8c869ed7326418d8c8c9ed329ac532831914cd3d9e18182a29ecb0ef47274f6385aa0a8a640cc8b05a232027b0c20f01853d7e1f98f5d87f20d927adc2cf05493d661ea8e509eaf0c4c2254f558802100c2334f538032007c49c4f519ea211ec19d81af080201da7a8c45f034611ea76dc43b1db53d3e29584cc9e9b07740634de19bc211827a5c4c91cd537061ce848506c1361e1088d8681f30fbc02280f91b8214527a4c30b05ed3d1e10980d49e8b06bc0494e55862239527a1c4731e8209f42304f4188e61192116c06300be069c048422b88e6112a0edc22b051208b20ecc1db051e076279fc6d30fea03743d84df986ce352a22dc21b1bf1062e0c5845a9e7b175431b4f3b89320d546a686369e7338241aa4d29843634a279bc5b7037137566ea82a49aa30eec6a84f3586e2352a32ec26b0cb93cce13585269e630db43224f2f838e34ba796cd8d0a4d3cae684840d0bba3ca66a682ef062a35446d34f27870e35be6b78da69e4b087c0ae4f23806e18f2790c21b1af53c7e10d8d0e9e3b0f0c10f8d6c9e370efc1aa4f1986da0a9278bcd25036d3c5601980fd00c53c4e00680fd01713c46086816f00fd3c3e01c807e9e1b05ec6874f0b806a0c3417b4f0985c20b1a043c02b010d3c1e2ea82a49e0b0e243234f038a960572780c1c51a5d3bfe2be81109dfb183c30a4efb843605726b5cd6b05d53be60e681309def058c6d74ef58b6e34b2779c18b1bed3bc61cd83649ddf10cc2064eed88760562775c32b1d953ba616580588b4b16940ae4ee786da191a73bce7705493b961818d2a9dc71ccc39c84530e213b863ba84510edd151e2a3815a9dbf15f408a45539b92157c2a94edd8ba20a9276dc21b1a4d3b6673b84229daf0ef41ab461b877a186a25dc4bb0c7e34e2697cd2f036d06d60e281b49dab0e946d34059874a0b1a025c05900953b4e10d843b1a793b4626b843d1d9f185c30e84229a0705e46814ecd8c5a1992765c035061e0bda702c1631c09173e10d85ce9d93081c2724ec7820a042412680b69d8b083c06a4ec3890e0f5c1b14ec198323afe00c893e9d7b09d475dc20503d93ae603f80791d6f06840494eb5802e25a2759cb07002e241a71ec2191c793ac616582c69d5f2c2400c89009d5b2fcc755c01912653aa64e9803114893a9e00f89089d4b26e40188a109d47005c4554ea1802e25f2658c01f19613a7e1eb8e509ba70a746e94e9d802e25fa74dc017117d3a66125819d05293a5e26b84229d2b11fc252850a9d27005c4ad4e9183ce04f2747c36d09313a360f381b69d170db45674e89803e3322743c01912693a1600b895e9d07005c4bc4909802e24226c7cd8f0a4d3a061df8d09081a17746a68e0c9ab335643154e7f870e369a73ec01711b939ee00a89369cf30d4c73bc2cb070e0b1a73ace3916f939ce4808219126537ce6f982ee9ce30e6c1e58e508b3f167c0dc4e6f8a1639b61fa85069cd7081c2714e698032257a733c15b1ccb16cc0dc4e63843234ea730c3bb05fa364a5dcc01f1771397e1cd82c69cbb005c4944e5b862a36ca72cc2d7055d107e26b841e8cab0b2c32a4e57803224ea72ac00f055d394e1bb83609ca3121c1b24e319a260a8a156c2d71c660b1418a8d2b070e0bf471882ac9c9f0bbc726cd7906a9392e1b883529c93138c2164e4786ce0d52722cb2f1c562d52721c017123d012615180490aae175a720c2d7058938fe0bd8158857f0c6415f4e3d83ce35ea71dc585050d16fe2c285be9c73005c4904e37802e234a71ac5eb081538ce16b82c69c630d9c3234e2f96fa006448c4e1b881a34746a682eb05fa386c1564e2d852e104a715c1c5036d38a60f68e27840a0312712c01f16a1388e17e83670565388626b84968c8f191c2064e1f8b6a06da70ec11700ed386e1b383529c33088c11282949c2f09540854e158a621182709c1b7092e384630785ac8cab19541624e0f829204ba706c62b05de35661c38d589c170efc16282c7062a0e1c1778d790c5538266a685909c0f0b2c1514df5866e0b126edc371038e376a6f9c315058937ae2a381589bcf0dbc3224de59a6e06da6eec033001e0a5c00544bd89ae185c31d84bc9aff0b2c162441f8972107c28f846908c1356618a8da68cab0c5417546479a9a0d4a322cd5906a5190e24981b88c6b00cc07e80ee8c670a646e9462f877e086417781bb0b6e178a315c3bf06ad188e0d080908c270df46ef4579824e15e2303c2971bb90eb609483ac86130f9418445c1841235fa26cc54109b103e609380f881ef049c07b45258a7a1492293c53d0a4d148e29e852289b7150426d40838256020a235c54308d5) (ReplayFast.packedGroup 6 0x6c53e510d952a10d4543510b88fa1374253510986ce34e484acd250c9606e484a84f4a20f0efc63842bb8c2a191c68982baa20b4414663843d18cd441621d843918b9440e8818cd9086e319a881c43b08663182880ca55087629f287fc3c1198d43f621c8d38a1f714642234fe988663fa287cc2e7054d32b621a8439195943de21c8bb4a1eb05bc706c51f1f75178e1df85f70bc63832879c01b14a1423e00b88d094cf423c53350f188e610ba877c4390c3d43b6187844ca1d7006c51350e9840607b2873c4391e4d439600b88e6a1c7358c2264a399472438600a892e897f10cc25f50df944e005448d50dd8a3212b27d4c4371f51436e00d8a12a1b316dc72750d7802a24c286ac2151f35434e5f7843317d143462198956a10f070c0db85b7210d433e8678c69087231d2867c43b087a338a866cc71086631aa865c5b720d5393e1b6906a976b0ef47278bb49e53347479450c9837a40fc2554e7986da39e2863c45909ed43162fe83909e4f0ef4793861aa18700544a150c1877e309a727c3151c9d42fe0a189169e2f2fec00d8a6a9aa33c5c8244d0b843e342a17acd5105e942f61958da68c7f0ffc26644bf9a7218fc25f50bb802a28ea85ccd0d02be40ea85bc3bd216b086c68f50b3971211f45c350ab88fa42aa858c21d037542be29490ad822a15562aa8668a157137425550a98036286a853c4dd0999429600d8a7ea14728bc00a8924a143005c4a6509f870e0b2284ec21b162d426e00d8a68a133087469e50958a1e425284bc219043a2e7284ac1bd0959040e12881029433006c50c4a65803629925dfc1c7177d424e2d6860f1c4129e600d8a78a1230e94164508f80362fd2846c593210d422e684817b1a1a3c92844c2191a4e3c0e30f813b1e05421e1b7906a941b006c5065085886a187a841c149209133f60bd8cfca1030e7c83fc3351b4d41f61ec8fb2a0f728ec19b8be89ab30efc21a90751a9a356468b5079873e41de1998da6a0eb10d4206507387b20be2806c437201941c61e7906ca0df086c0dd4cff843233fa836c3271ae941ae2fb85d71cf140361b7905d05964032834c17b02b9419e10e8c66a0cb0cac7eb5063840e139a826d04d0c3d409621e9024a0c30c5403f505f843240ec2d9c5b31a593d6e30a8d131eb541761b78edca0b7049c094809e85730ae41515059877e103468b8d4d057a18aa82bc52b0a1941560a28890a08708648215053838a0864828c1631a6d3d6e1b68f5aa09f0064498504d8b264122825c3d91ae941260e18130a08f007c72b504584020752821c5a302b5410600b8970a07f1354211503d87ee01fa81dc21902b540e61678960a06f0b3c4934ba7974e051c5bc4fed82923fb281ac36f11cd373e16a81491b9d40ce21b8588a063008c050502f8b263be2816c1a1052940ae2c886558baa347432a82a2a05317546a68e799cf20a92813c1450286236a79ecf3d092d3fbe0d481af00c13f9e2e88fc690b33f9c543843b14ad211e07980e0908b090c0eb483b877e3fba41cc4370c3d20d641c883b106a0374423483b81be20ea41cc83910b2036c4224e779a72103431f85d51cee36f2812c2191a6140868108a83086e295a811c2190371408621a843d14b9407e1fc8d74a03b14ac282501b8bae0a9a80cc1311e2f3c5c2c7501782d605a414a50159a66344c3078131054a107424b4e119c221262809c3bf0432353a808c3bf05d93ac621e8eb0a01f007c800500ba016292252cc17914b140367fa82c6a017007c53b5009802e232a803c5910261236600b88d8a00b10f41775003838a3a32800c01711a93ffe00c88cc9d6310342ea8ff51d613ff61ea8e511ae93fee5258ff9802e237a7fbc2cb1db93fd61c386469fe704c469985ad1a593fc618a8ed49d633ac41524fef9c9a0bb27f6c1310922108a7f5c3671b813fa61de8d4a9fcf10e421e8a629fcb0b3c76e4fe3877a10e46a54fe1843634c27efc1dd09a13f761c381dd09aa13427edc0351f99351610e83c11a893f661948fd79b4e3f561f88d749fa7068c0c24fd185ee35d417e83bb1ab53f3e1ea8fb29f9b352c6e883bb05fa0be20fac12903e903461d980d08cbb049432e45a588761692317c43d0c5d3f0612c8fc09e1700d47854fb783363eda7c7c30b1f1d03e611f80f89b7714fc6dd415380220df4158415182a60a4c0a84f15801a3c527a7c4831e9d3f2e21e82ea9b5b08446d64fc98426139a7e3c2d505493f16239842c9f6f0d34041855f1f6d3f0e0ce81849f8308c40f885c88bf3067c2b4c2750309034604c80d106ea17e42b4451787de145a7dfc3e10a2120ee06c883a8a9307142a483529f7b058c6b04d03886e340a27cc47308263eec27c84469de710cc7794fbb88e6118a7dcc3311ae93ede0cd846c9f6b1ed43db8412897f148425f4fb3806a0c3c17c4fb189ba10aa7d7c1e71a5d3eb61de8d1a8a2b194c28a460b8c163eae2ff838e83eb07d471d81149f5305e471e4f0b861a3e347854fa7886a08741e18dff0a4217825dac2c51b4e2af616583871aad2ac65588abd06de2ed2558c36d06e22ac2448c163025d21be10580ad01a9219e448886f028a219a448c1430292224244cc2550152042a445c899038a222a7d2c30b05f13e8e12581d49f43094c7cfc19d02d93e76241850c9f3711fc28c850a9f33))) (q (ReplayFast.packedGroup 6 0x223e20180c88baf143c2a68bef082214b4282454d819a001c27481db0a9a03ac12385c9845215b613680c88a9b13a408d81da8a93076c1f1c22904e203aa12ccbdd000e085410e814b81de2c0a066c38705fa02c45ee8b770822000c00385490c562f9406681bd03862afc0a98bdf0c8a0d9c05c84ad07f6407c18982591f3618d48ab814a84b30c4c28c80fd03b5052e20880070f6a14345f783c116060ff407840cd97ba0bf42a4862b17ca0e1c0588003000e03345ef815305622afc1b383530bda17dc2b085b7014606e4079821501de2c0c10e80dd17de3a543c640cd85fa03342eb82a30a9224c41688f3c819b152417e862b17ca2f741c38b770c8a379c55f8369111a223c2c985b7026604c40dc81b7032608cc12c81f3050e17242b6857b0a9a03345bb814b029224c20a5c14b05a20e845f040cd8efa1f341f186c7014e0334352462b81622f745bb841106c6378c1b38377157e2f7c0e182a71bae175c09f8567014224c40a4802f17ce1df425184308a930e1c17e854906ce0aa45ef82a70ba617cc1a9839717c9152600383f91aea2f8c1fd838701622f74208836317ca15242568505037a2fbc1de8357102620442fb84ed1e6d152600383f91aea2f8c1fe838705fa143c24c8bef077a10e41ab84570be22c0c6b880f1042a13d224cc5190161115e3158d7920210d6600380fd01d502c65ee8b770822000c0038beb08ae0e1c0588bdf06b22f9424c82b307e2152469685b50b6e35341ab880f17c60ef45f78f3f07f20fec21f8461210a2fa279fc3fb0a09203e1f8901e8a93152422b83f117ba2ddc5f581c50822085479f878d22a22044285848d17de203c276820d102613142715151849e14748a5c3fb0a193cfe10a845707e20d645f28411000e0fe41fd8d750a1a2f8c1de8bee9b830854208850f1b81152622b849907e22f741ac8be5070e2fac5bb841106a615243fa85f70a1e16dc69682151b8313bc2858bee89330d645f280b117be115c1c38dc106ce0aa41a9914b0bd90d660588bdf08ae37045ee8b7717d6071420880071c260aa41ac837905f20fe40ec8be30f0a1e3417287808163370422b838705962fac2088f7117ca02c41b38e1281632ddc5ee8beb1b820b2c22b83871ee22f940e282a50bae174c2db862109323cfc696845706b2143c5ee8b7717d6071420882150a162fbc277878d0162076279fc4570822384e1f88362816308545ee8411000e02c41ac80ef0a16455a22bcdc105962ddc5f58bdd038a115c5ef8e1317ca0db46ab82a50bae174c2db85f30c423cfc24b4e139c260764208836106ca02b47eec3f70189384e5bb845717be37041658beb17ba0714208878b1c260d9c15285d70ba616dc2f98621092e135479f8be506ca0fd43cb84cd09622fb279fcb7717ba07142088fdd036e12d45f64e1397ba2ddc0e2841106c21e1c1b68be488af384c79f8bdd08220d845f28dc116ee2fac0e291510f160fcc1fa83f71b4e1e143cb8be107122fb406484cd03ba0b7c697842508ae11845f451519c263cfc208836122a61044003824d049e090c1fa83f70a0e03a47c783da9e7f10441b08be517ba2ddc5f581c5000e3cfc8a8878d229e075c126824f048603bc28587b522af2c0c8aac21d17dd45461a891509e7f2f745bb8beb038a1e1c79f9153a29e075a79fc007049a090c0778f3f160545465ee8b7717d60714003878b229e075c12682430dae03bc3d980dd1605453e100820b018d45361fa83649c2737041548bdd16ee2fac0e2914b0b5a384c0ee80070192031c20083f710de1e146ba878d0f020b945f1514b86ce2ddc5f58bdd038a34cc3078133223e1262709cbdd1c562dda6e0cb7717d62f740e28411000637043be893122960b1c3c58be1228e0b445ef82b106ce450c5f2838917da0ffc26984cd03ba1354709514ba09e3cf679e8be0a2870fcc1b24dc19b822f847a6c2c71e7b0fe41624dc1a2862f9c8a581d7052207645bb8beb17ba0714001814d086213546e08bdf05620d9c0568379092e2f9431b86391a9a16dc1a981b7070e3d326e0d14317ce452c0eb8291029a10c426a8b77126209340ec8beb17ba071400182d11b8202d41b38f3d0549452e104820d086137060ec914317ce2fac10580ad03ae1f1c148836d029a2f942188dc109c5450e8a182c517c2452620a8b7702a224c416981490e41451e3be8785056e1e2a8a1d14307f20b1a8a2cbe1003a28ea8a1d04f17c14506148814ca27f03a41fb80eea27b31640be8bdea27705dc0bd8c2aa27305dc0be8c4ca26f086c48b51358656412a899c3311fa107d613181f481a30fa4068465d8a7a19722e7c43b0b9d44c614d8d7681f714fc07d465f8876197a792c43b1e49394e2408e52a0e700ec839504b8076412a897c0fd01d144b610581d6a2570f446ba4d1185323442894c245044d449e28c8504a24b005c4bb4ced877e33b27eec36d038a125c1a98fdd036d3f7e1c38fdea1c706dc6f285b502be1754871512380362a1a832c32b05893e0601c90648bb311f47c042bf886a0c6420686470bb20afc1508d2a885711cc2154fbd886e3ef2890c01f17b9140e6ba850308c1447e287911aa23b09bc03f511b82be11324f5cc9d1d9627aa88cc519089916ee2dd8220a22f126c224511586de0aea889c36f1fc5444600f8c26a21f) (q (ReplayFast.packedGroup 6 0xd9c07c80a307762ddc0b58be5019a0d540af8f8682d7028c1f883f31b4e2f845ee83cb079a2fbc0ed8b03043a1ecc15e87ae819b0a7c05183f302960d9c1dd800717ca0e046ad80cd1fa20bf41ed8be31e2a0c0c4e4414b81460fc40a54169894e093c0ea414b97ba10441b08be501f2028c1dd83f307ee369c5f0816917da0e240a580c882d3028c1f98da717c20fd420880b1099a13745f382df2291052e1ab81dd1a8503e60a580f917de028c5ee83f107e605a41e88da71606076c5f0821d0f661ea415b87ae829703e45f78be308722ddc0a58bdf17ba070c55f81bd01460eec20883f102d60d841ed8d091e2617744e481d386060bb20b5c0a316ee2f740e18abf077602c41b3837b1a962f920b4c0a307e20fcc6d382db02972f7407c8b7703862afc0de80a3077602c4208800306fa12b415982fd087e0c2c1f983f508c22f8c8698d1a81f32ddc5ee81c3157e06f4058841121ba033605183bb01620d9c1be837b17be2f946ad82fd0a3211341e78be3060627240b580a308220fc41fa83f707a6141c6be80c8814702c42088007019a0be45f180f905ce074c0518abf06f62f941de8bef029606f4174414b800e033417c8be303a602c417380a3157e0dec5f283bd17de2f745bb84110296142c10a911b1a6d052e00380cd05f22f8c0e980b105ce028c55f837b02d22f92051c25917de02c486a80a30aca16d45bb8f8317b9028e5bb8bdd03860b9c1b380a3029634d405882e716ee2f740e180cd07c2129488d813287c309645f780f901621044174c5190951052e07981d3000e085406e814a84b32ddc5ee81c305ce0d9c17485631a4a028c12c81b885d3001c06682f921fa2f8a0e9c2e917de02c41738b7717ba074c55f81c30f1a12940668367089a057c1258fa302660a2c2c882290aca1ed4051825981e60962174c0b105ce2ddc5ee81d3157e070c3c684a508223a54282824303aa0fec8a741d381f203343ee82e7000e0be45f180b108220df45ef830313920ba45f785191f3612a4226850503a609cc80b42e981620b9c1bd8be506ce001c06682f91fc62f8a173c0f9000e033417c8be30162104400182b306c6129c2558bdf17ca093c1738303139214645f783bd0fea0dbc55f82e90c6a0d64138822885d3001c06682f917c610441b18be5016203e4253851917de0ef41f08bdc85cf033420880f90162129c1b18be5000e0be45f187dd02d30ef428c8bee81f303340588bdd00060b9c16580f905662f7c17481bd094205a43ee87df054637042cf416985d2083405884a10006033407c82b317be0b9c00382f917c60c0c4e4844d088e05a4212847b05b241e427242e9882203e41b18be5000603341598bdf000e0be45f180b117ba2ddc25682e90606272428c8bef077a1e340e18abf1e260f8658181db0c990ba620880f906c62f94066800705f22f8c3ee83bd09322fba07cc007019a0be45f180b109162f745bb8367093e128c07c87dd0fbe1e041f081c3037e070455f837d06f62f7c5f28645077a0efc28986570cb615ac2bd80f70d9602a41d686a881f302c4251849f06ce0b9c1658007019a0be45f180f9157e0df41bd8bdf17ca0c0c4e48d57089a111c1c38169084a11ec83b82d881f30d9c00380cd05f22f8c5ee8b770822070c3c6879505ca37043c28f5d17ca0ef41df81b90b6a16b42b28d33014603e409942e7800e033417c8be301622f745bb841105ce0ba45f283631bc618ac2518abf03861e3417283f90f090ba61738387019a135400382f917c602c45ee841105d22fb425f83bd17de175c1a983670a3212b4282850b037a147c10a84b90b5e06e22ebc007019a0be45f184bf077a2fbc1748bed05ce0e1c26a80b1082217bc31d84b90a3e449a25fcbdd05ce0e1c5bb8003019a0abc5ef800705f22f8c058848b06ae1f743e685ed05420c0c69987f51392127c251844d10221e340af81c3025e03ec36d804f0d1600b449842e9800603341578bdf016213745f382e90f9a0b3c02c8be085d302c417384c5019a001c17c8be308220ef48938bee85cf000c06682af17be001c17c8be3016210441b282c717ca2f841748bed09ba2f9c16787cd0f961f041a882e705750ba61c488010f961f6c15082e70c8d033620880cd06ca2f941748bed097e2f8c2eb84bf17c60334208836517ca0ba45ee80070192031410281ed04f209b4078850d16062fbc1df864d843a1ed22ebc4010246369c51d8be106360e243f244bf800e35d4066841106ca2f941748bed1bae1004193832d019203145f08be903ba08141c481ed097e09b42868bee8a9b09dc0f642e9800e0ba45f18d75065e0c9c8a242e98162104417491270162104406682e9099a13742eb836517ca2ddc5f783bd10221284222878d0eaa04b40a8873085d3175c20880cd06ca2f9417e80070a3e15346eb8be309322fbc27983bd0872193468e82e9062a369c5f083190a6e2fa2279c3bd087213ca2a6c5d71bce1ef42a6852d17dd3cde12190449bcf175c4088411019a0d945f28007042a142c5f783bd17c6375e1ff8d748baf2f7420880070a1e175c10a8dc10a162fbc10e84ed1606375c40945d78a1e1044066836517ca001c2eb850b0f6a2fbc1e084eb16061efc6ebc40301e1175e287854d17de10442828273019a02c42eb888f1af307b410082070951) (ReplayFast.packedGroup 6 0x3e5c6d8434b8426138a1a3c34708d907e615b8390810b0d34042408781360d2c0fc808682cf04b40b34395890a0e541b25189948a44ec5f2518782fa05e45315185848609bc14a518388e61182863c4f702ba147c0b784669ecb0ef421e821b1eca0d542f88d0d1ae2431c0ae46a5840e084c679466ba2d21a9433551818a9620e28bfc53708c145f63b387e908a61fc27bfc6670b0a3dfa8bdc69b005219e2619cc3302922e128bbd177126545e608b80c2a2ef24fc0e28918a2eb00ac3904ba7974e050c0a48bf88d4b00b43524ab9955a051c55c5173828a24728b8c145126a0b3c49b516f828a23a281bc921206e247a8b6c21d0432255a8b5c7290e420adc3975169805200bc33f43b387660edc3e350399902256481c895a9903320416982d518f9459e388812d0e79459636386d7056e1b3a8b1c09b012e1b4a8b0c23501b215da8aec3a11b4d456e35e86c10d721b6c096854899e7031c1fe80c2842f085c67950ff8406456a679c2190436155608885550a4933762a181990b85124624881fb09b532be05381d48c5f337420083f90192337487f833907e60ffc20083f9195e10441b2831522ae001c0ee915d018a05e41028cf303da18bc13680f116d943fe00f8cdd07e60ffc20083f9195e455c87f80c922bb104400380c51d7a08140f6826d0ebe03c4286821904362dd2657ccaf1d770324062826d1d7543fe0bb817914f60ccc5494cdd99ba048c87f8cdd000e3af403f4caf8822001c28680f1195d43fe0038cdd07fa01fc0b7807903420fec1f8915722b210448ae850d0a0a0854137824902ba0a542d185a11a9a34941d090ff03ba007c0dd8c90a1ff0ff41c383a1072e030c069820b0426458487f801f1921458600f8ccaa1ff10441a981b906ce12ac87f515d87fa0fc48ab800722be03c48ae8caf16ea0e5c10c8cf7077e1ed28afc00703b609bc7d1515d87fa0fc48ab800701e24514657821b072e1ed41de8b6299bb455c2088007003e45741f883fd07f6457c0c4846103460614137850d01e233748a283a116ad33761d08cdc995f455c65791451675457e8ae801f22be0e8453d515fa2ba0fec233801f22ae05dc3b3831d0742335a8aec01f1b4e006c53d4fd39fa611828adc27903d9456621e91578146454e00b895498cb007c632515186220aca75ec0c51d7a03228a7c4110f8545262088f869b8b450c6d34429885205425e7cdc502651a4e04e809b0d25206e40d87fb09221e520b4c41103b2082c0b440db8006001c3da80db0c89105e3998735082e1c825d4c007023e03ac03f80e907a609bc1248228956f1efc22c875e8a93001c285854901dd2ac643c8ba886e72ac45d78bcf06e62ada5d4cba9212e2c028a2c3c3043e1ed288dc86708992a9e55381c31671329e57481c3193515ce2d1857301c12bae122816c95c32b840e181cd194d2b8657581c515c1441e107814ca1ff005c7b54549800e1522191c33d05ca0c8a87ec19d030d16ce2d9815a98eb441c63a50d5963e0ef459050d3a18227b410c89c4a183087c10d89bca0af045c0745045803e1f6a3a7c74905421d3a81dc6d305421b2a442c03f00821d22433c447035205b2377c33d0ddd219620a8867110a051c432408583360212816c3790f8540761f98da69bef03146fb80c89f73045c0624fa381d6091c1144f879b660fcc77845a5843e16927c1c255020d3dae7b5891d1256071c4734f6b9ed6258c0e688ec9ed707140e188f89337266c49381c512c13d7624190569e7b12041bb87c29e030ef468b4e1396ca086c59947c39c260d823e0c7c10f86104a766c1470c493a5618582b300023e3a745c1a908f539b61958f489ccb00e47dc4e3f806e047c75c4e15822e193c0628df7840a03526f3c27500f9378e0ec877a9b970ef41764dc182be44626b5c43d1ad5368601c8f6a9b170c540b78d6c9aaf0c0c6c94629887218a26a8c16320bd20ce04b88329a87071480c4d3786de355a69ac143026132ee0b18d22996b070c6a84b4d86160aba5a1c2df05612d0616b82b095ef00bc0504a7f863a05ec7794159887a0562454c4371c7d2286241901c913f03ac113487d8c1e3a3a43dc1ab012521e610f880184362bc2328c24f0a39144e27685250ca2144a3edc7db169a43fc66047db8fb633341e18b4e8fb70efc1de8b588f970a6c6e546ef85ca0f7c237c6090813180c1e34325856e0c92140c409050a0a04228846f1d9a149a354c43d1e011a2e35086a30015196e13a902c8c9b069c0b641d18cae16e40e846458dda1bbc005462b8c56227c43d8373115118ae315887906e22282315c36d06de21f2313c267022517be1008da08baf0864732903a8b5f14647368f9a8b3f005c4c7457b943a29fc1e18a8a8ac7158c2bd83bf078232ea2bdccbd078632d22b1cb4b16860ef45a0450b8a162c0457c83bd15ed142e6c583c307822f1225fcc3d16220f0c61144b9897230c458683c3183d12e625c83c1077a2c2a25cd0c1162d128e3138df689330f846038c0d06e22b0a1f0c3e11d162b221f0c37306de30b21abc23103ee170a174c0a7020d0b9e0d7808e84b312041b1414b84ea068c14a40f986663852066c4730896111c058c2530a39028e0a5836701f2028c1dd80b107e20fdc0668bdf06fa0ddc55f8be506aa17b42b080a102d7032c06240cd8296)))) (q (q (ReplayFast.packedGroup 6 0x1eac3bf865d0f3a06cc0e78dad0e462e9c4cd917322ed073e0b38299052e0b6413b877f0f5619743ce81b30462127c3e4815509160a6414b82d90efe1e740f8829d081e0a6c391843f08821f043a3812d173e221c0e78ba5174622241b485b91ee919760b38299052e0b6413b877f0f56081c76484e702aa1c8c32e81a903461d1c3b1812d02ae2e5c5bb814712351976103867e82ab06b40aa4309852e0a643a883090e59128614b82991ed6130464084a10d3e06cc35144c1853a0a5c3e483730e45128614b8299190200bc38f81b30e35010636a87c90d5e1f643c4872d0d1200bc02043b38a7a36920b3c16704ef093c250416789821a94208800304ee13948c980b701720ecc0b383fd0176134a0b3c6a5000613948c980b90766139c245809502ce41e43a782d90cba1e1c3cb877d0dd214f4092840b087e1e023a7d07900062d0a32ec6a509ca41e41d982552326139c16c865d07f2104426986a508ea19fe0f586aa8cbb453c24584af10561104208800708ce10fc28c847502960bdc35584d304de0fc4078865d0cfe204c3ee87f50e021f3429e8125081519fe2b1850b025a1d3c3a2465d8e721cac3908729109e1cc437187250e3a0ebc19e84f10cb9059e00180b907660954257882b0882001c23d828d031a068c0d7843f0a32377c7f78229021203c41f983f11b4e0b7c2a481670e721ca437184c50e2115263cb87850dd213143ad41679b4e10440fb851b0c221d143eb87c70cfe1f043b0853d04d2059a28dd167025a1b943ac874d098b099c7d043b384aa000c003852d0a6e0fd42018539045211ec21f80f11fde042213bc2770d4a139426284c7111d0c26096861084ef13042a48411105220bc09480cb0d4a20ac220800709ce464c245836104ee063414881af018a100408d83f71b4e3e0c6ba9127087e0b7c8ad83b3105a20c438a872b0ce61c94184872084ef10441b084d30252032c4158441000e11ec355843f0a32146c83c827504da09dc16f846707660fcc19c832d01e202447c1915b105a20c438687150e5619cc3928721032a021a418d1690bcd20be0658829099233ca416c09701321e1a2a4c4c1105220b47e483a30a9120b62608cf310521a94264854909cd20ae0d6814e8a93104441484d3095e1a9424f81eb0d5606bc0d185490cf61e2c3c387970d3a1d6c1d380bb04d21ba47bb8fa10b021e142ff83f3071e0d443c645498d56068c0d681af031a110400385490eb21ce43ba86910d6a08e409681f7025602ec03b870b04ce3ddc033857d10e2170a2a4c54901aa1a6a2a4c0d50a911aae28d82948a9310441b08007018a3d54200811b07ee11ec3558f831aea449c3588291035a11642a484bf10a61a5a414c6a509c9209e19f853d1e591846308903705aa0b445dd4825803e2462308c91f1762051c5bd409b825a239c308883d01362092308c09d1065179e47b916f11cd102e1a283e51b210c2618480878086021a184c3e5068a212c413853d01363642043c3e5068a021c18488310bca14f430443498a7a363a183c129105620b4414882f05420adc44d4211842613920aac21102a9059e09583e50692010c7968307074e217411c8166860f010c1a4812b081618442a885e7050e020c183885700ca01ac171833b10b53cb61f283af0816179c1844c33828605144a74bb3970e24fc0a48c3495c3214c619893c90a7050c0a2899889872f345d9836d17ad1306429841308fa13042618f2c86e70dcc570814509313cb67e480c690a7104c24d84e090a314f412f8f2d06ad213e42783df07ca214a427c85107ba213a451c53d04ca12dc4518da48943083425081d6a05f09ac2924e2187f6449a31cc1cd1c4205148178638a3730f2c24391b8a37f0b3c39050dd88fe43728dec01b119d46ee1f9903ca24f11fc8934399890a0e628dcc39706c909661bb8258a1a343444a851b780723ff277ecefd1c4146a61b881cd1e75228600f89488c87143c2f98d25090614ac45085070776085432183549e03121c81643cd88da46a46db4395879a0e52446c4391e0121ae4358017111946d67c28467034615a28d9c29b053225da694c43b1a5146c68c2827b01d141c610d8e669b8b0f041e18c688bfb04341c380c885f700e417d4399873237122f7c49902860dca143c19304720a1a2e9c03520e10e3612185ee847b172c2fe838c83a3124c11e809d03a1125e1b68f71038a0a9483585d30b6e18840db84b5092d424e0e390931d1937ce2f885dd1be546be1448291030946b671983f91c8146ae07880eb2353091c08551a780ea188a8d2cfb307e63b2a6f2c1c502c637926cec19f1b3a0532767c4d71d9d468e0b18158a34308040f6828903ad467e1858da083d31a940f484d0a33b1004062519b85220a4c0eb4cf199e207145e651999dfa125a662c39d07363312763cec701692e5e0ab8b96a32f06b41018294a18314ac2314325867e0c927d0c07308b242ba7c4c1c3038e2bf24ddc9bb218227127bcc4471f42112a6a4c017130520066a48f890422138a2afc80115dd01060208097115902167bc855f01094656240837b06c1145e12085169b230ebc1508d90a327127c2735191a0fe0b6a8c7c25d022546362588524a283127c2714491851e45021d8c3b10921182e1a8860aa317035410283f901913e5e148809288db) (q (ReplayFast.packedGroup 6 0x207a1d6d0dd06e6092c23f8519094e083400481a9052a0d041398285084a119c23d43418a3211fc737428584fa09bc283402f88fe146425390dd041a0dcc1258009088600bc003800310ce017c65780c283fb45c481b402f88fe00142094009800a11fc2098519088e11fc2538009000a442c2f390dd06e614d4142841504960834245800707ca075404a8e6f0a223d040fe807b0ac600bc3f688170d1e1e943b9806b04ff04d422a8a4883fb014c326402f89d209fc32c862d005e1a146e487e8805f13a413f86590c5a195c2b581fd005e06641a0402f8dba200c34687f7024e0d0c01741fd8496171c6578e19031a0d04359880303fa0eb21a0c34108e109fe7df827f0a2e1fd426f86d28a6b105428c84470496083423f848b0b82104c0ea8d85012a00f4029805b0a6a141c28885fb01f61afc33786cf0bde1b722fdc7ed102e1a3c3b985ef80d6154a2f3c3f30b730ffc893428587ca002420a800508fe146424584e908261ca439787370e561ccc1a0802f04fe0a1432c862d08e11676092812b1045158e737852d84da07b2288c26f1d31138646688db028a232a004c47f0a32129c86e820d0012139226fc0e70b8d002686e847f0a32129c106837309be092c14a852f0a0e449c1f8800889bf0dcc146847f0a3214b4283912707a644a204dc5e701362ae2017c3a7005d13260338a8c89831b8435f84c50d9d09fe1f38510805f14fc1f384c0800b11fc28c8299052e09fc16c80051cdd0026106847f052a0e3413984d309c900161b98009000a09c4894400588fe146486e84a7000a00ba205d0ad0a450dd600f8b3e816b007c5a7402f9e6e3d1c061400584fe11fc28c90dd094e0dcc00480050496122c27482271afa0a34139816d007a00bc2e380b507ca134c108402f812a132409280c3014e00bc1ba87fd10421f8429e840a86eb03ec36a83750d99132637e87090dee1bcc1bac3af05420dd2260c6090ca6144213fc47f0a3239bc1b9827f0a324374125847f094e08340d4829504e609c41c684a1224d09fe28c847f094e0dcc86e820d04fe36a4217427f852e0a6416d400988fe146425390dd041a0dcc12584c1088e137c14b829b09920024146827304fe05b402d80e889bf0a5c14d851908fe141c11284c9a02e0c4a260c51908fe06a470c82950a6a141a1f2c3f11c410dce28c847f094e43741f2912706e6128e1fb84a187e203221bac3e706ea17ec288447582a607521f2c51908fe129c86e83f50a3211241068f9b04e6090c1f243eb84de119a1f2c6a308f20a521b9c51908fe0dcc1e983f50a0e0ece1218d7c86e70834893836984f214b40f64309843207147088d2c860f00e47ec42b9886641a40bd84a30b3909962ea8d4d1cf1084e2428364839f46a488f8f391b5d059e18182b91a55055607e805c81cb146488c8e8b088d034614e84850825026e0a181491595021e33185ff07210106020808707ce0fa44204087808220fc1f7886280830f941f583ed108500be36480fb0fa900ae0e7824902ce0a5c21f800504ee110414e829900120b640aa868904ca1474245830900c20da407280b71c2e010404d802b010e3b22015c02f0e2e19d438d86990d7607c401580d0810f073c12482650a3a137c0b38277052e0a74344830905320b6400280090882055407280b7053610fc0308e170082026c1d78369098e132413686ab031a11d47a8802f0e2e1c9c3878307010e19d2017c29705321844017917112d900be016802f0cd9039610980e504210da600282490a3a0a5c14e868906e6137c1b480e581aa0e8c05c81db01ca03240f5822886d300140048061052e0a641b44373800a00240308297053a1a2414c821106d302dc70b865d0137001405b877f0e8e1c8c340809b00521a9a184c1cf0492099418484e5051608a2184c1af08f6073c12482650a3a059c20784df0a6e1aac136826f09a60fe423342658a32073c28086a302ce0a5c14e868902aa0a6416c843f000a09dc22084e11f92139c25780b70526081c23d844f06121dfc3c487830f321de431583af068a0f941324309853a0a5c260830906e618ac1d78727109e1cec38d834504cb09941d941cf8d4a1394250848b02ce0a5c21f829d0d1219fc0aa81cf04ee0a641b4856303ba131c2f7869f0b7240da34fc297081e0a6c357896b128e10f46938edb043225d434f89068d5f0a5c14c814905a61cb438b8727113622740e1840a8d3f0f4c286456382ce0a5c21f829d0d1219fc14c85630bdf32c460444a182ce0a5c21f829d0d1219fc0aa829905b209dc0028fc909ce02dc10384a10ac61e2438b85ef12d91a2624f837e8cff05540e7816705320a5c13b84410cbb1974308865d0cfe04b43c482a10f0519fe3a882a10e95197639682a10e4d16e614b829905a60b545d545638b72073c13b8167081e002434486af0ac61974078840307fa3d5434f465d82ce16e413b81cf081e0fd41f8867f0d3d158e14e829b0ac60f6c32e46af881e1a8c28683f307e2119c34fc4d30d3d1a8e29685310d3f1394149847a8ac70a7414b82990536158a344c5b9039e059c13b81a308f6117433fc67f042233ca33fc29d052e103c14c80090536134c1fe83f11eba03c432e85638ac60b3c3ed465d8f1e1edc0d987a28b73059c0e78369852e0a6481c41cf82ce0a6414b82d904ee) (ReplayFast.packedGroup 6 0x7f628780a317120c2428c8c3e83f704941b9811110161dd43df881d0afe16042be8541075616f42a785ff071e0d542fb85b7036e08c40fd85c30442136c0b881c5171107e60048eba838306fc0e0834883a30774064418d84de46bc11340f781ee1bec385853d0dfe00242088003000e13a475e80c9018a1b9c0ee820504d214b4283850d0c8a45041dd870509620eac8c686630cd2153c2ff838f031a2ffc628817902ae32ac372844108c506361aa85f70b6e06dc0fd823109b6222c0e285cd171205c45cd40f7801210440c680f703333aec286418d8012104475d850681ef1bfc3858003000e13a4280864504be03dc38284b1231a198c2a783b10dd20314127820b0a32075a07bc009018a021e28c834a8013104425784d303a2021c00486ff01ee1bec1f983a7082213a42868701049209b411383dd06a2035c1e28fab0c0903de04381d110aa10442698007093e0fcc2868213049209b4113838301d602a40624009810e0fcc257841109a6215435281d1010e002413a80c50332063400384e90a1a084c124822701ae03ac1b980f6833309d420884e907e6143412482270cb6052c06b837310320d34348418d8822134c42a86a5001209d409281d1095e13a40c6850d0492089c0a580d706e6202c4098819074e0f742a1860a831b0fcc0434009810e07442088009049207f2004c08703a22154352841109a612bc00384e903f20024106850104da089c14a80d701d603140c6819906e6204c3ba873904ce465c0d58111103201dc348857f0b060cec033834d0c0615441718083078e00f41ee88990ffd0836043841103fb0fcc2864009810e001c0cc885503a207e4004807700ca09dc352841109a612bc274820d03fa04941368227052a035c0d38373021e1e5c3ba88190eb216140fb82670a860a1a106c1af052a09b40fec3f31f3907e686084730055066604381d110aa104426984af000e13a415a914907e61434136822701ae03ac062837310161dd413381110b0217fc1c883a701ef1ffc24f80a90705002642a81d1010e03dc19d81990011067e00182af0fc61f5c3ff82a1005d0666092808710aa074413b841109a612bc27482f10a1a09b411380d706e61e5c3ba881903ee099c2a181110b0a0a1c093c4450eb103de0158425058e10fc0044087810e1012056c1431491021e20884d303d60744280885504ee1a9420884d3095e13a404380ad024a03dc093853d04d640bc3338d8d0b0a045403291b5031213042a48255052a06340cc84c50f5e0d5c39441998ebe0d5c3884127895e001c3df87f10f2e1b8439c825d046209540fb81270882052c3ac877500fe146c0398157144d049e3f881251f0a206466e857d022a019403981890ee903de05681d110aa1a9420884d3000e13a409387bf0fe21b8412a8295232e06940cf8f8506821d643ba807f00e603da093c41109a61a94257826b205e1994333862d0b0a045403285f90982095414a9197031a06ac1a08151082a11ac34680690fd102b642a81d104ee1a9420884d3095e000c00384e90c8a1c2c35b86f90dd2097c12a8525052a363405686e3232e06940cf81ab1f0a1b9403f83410dce19c403580f782ae2972056c18d0a7a097c1ab812b10ca0a0433881af0e05021e20884d310aa03140e8850104ee12bc001800709d203cc093808703f214f407b81990c8a097c2928d8d1e8e02b405c4199895e13a4135902f01b2199c3d78585098a04543af8065236a0622056c6a5093e464c0568d87084a1ba4371870303320d5a07bc4e9095e021c0628da710aa000c00383730c8a08d412f85250cc235cc7a3809501ee0fb41f486f51b321bea0fcc1d10a022154062870b0f7e1fc412e823501b207e42038577012a3d1a0fcc5010f7e036412e880b022216042ff84af057a0e42043c08710161c2c3df87f10fae097406c82b7075204441c885ff0b01021e0fe80870f5207e437841fd8dfe1ecc0fcc0d906e5021e0018007075207e432286f904be0adc043852483f30ea41b9902f01b2198c3d785ff03f1074642a841109a612bc27485070a0a09b410683f31b4e074407383af03fa09043e988070e0e1fb41d482b7010e40ba0fec6b70dae4594363902f0752021a073c0e703f9090642a84110a0e1414269826d041a0fcc6d383af07de090409381d10a7a12bc27483ad205e145433043ad8dfe1be41d686f0875f1a9420883d3044e44a412183af09ce0b6415484ac875f109422441d18822141442a84d30d4a141c136820d07e6369c257880b0e16207c3f881250a7e0f4c1139129052208bc12182470eb21e5c37083ef075a1f5c0a683cb0e7207dc09681d10ffe0aa41bf90a705b10eb61d482b7067e43142e5437384d615521a0d17d04973b8422c84551031083642a86a50822141c269826d089a091480b886683fb091c11340dd83260d2206dc0db01ba036438040418a86150440a402f8c2200bc0a48143181100be0fe896c8013001c7c6833a800b11fc28c90dd094e08341b9824b001206a414a834104e6449c1f9800921ba0dcc0d4847f0a32129c106800504960a541a0838d04e20eb4017847504e6449c14284430916104c0ea846702da025423d803d009e442c02083f108e21b1c36986bf0d9e1b8436186d720760cfc1d78459114511c609380fb0ff61f4c3f687df104e))) (q (q (ReplayFast.packedGroup 6 0x1c274844721f63de412982af02da01dc1468293034a466c1fc83f107f611942868341005a089c16580d701d6010444c914f056604ac035c06b0df21a14033876682572a445388f711511010623280411e96030a020c041085a051c09542f180d6095c3b341e995222a0c52e9025146502b605688dc805b001c03b842f09ce0bc477181e90612095c3ad87610cf200b44cd4309813e236a178c42f05e207a45708bd485e310bc00380770dc619cc388841709910b761b78f04855f094c32642818cf6154c3c84271934a26a40f389b28463000c0038441087e01820eac1d504621b02095c12b0e5109a639486410255099e0018227048e090c059425d8f3e1d7422c87a680f7001c0d3819d00f5095e0be817b014508c60ea882d0d39002600481f988220fdc20181f90a0a09c4124811b044d0886335867322ea1a5a109c1c317ad07f6198904a83f310441fb84030a19075634991630d5906fe00b892c828f2b840ea8b85028e2f52022c1bf008a1d220f4c1e9102a106c3e841e9883210743e741d59252214c49e412b8e6a19cc34b87250e620ee40954045837e011435e41bf83aa00fc0df41d58cde010c365412b82561bba0e0c7330e321c7438a85431f8106fe3418045910a011433b419f835605320c8c41103d105ce19183df1c6901ae0b986e700d619c20b9c07300d219e20b8c6a5084e20aa004c00901910596168872081ef001c0c38189034201e2004ce2706d2002204fc09f028e0524512409f9462050c523405b813e016c51e409f82ee05ec5fd4087814644e4528405b82f229aa004c08701ee016c405826b02e2002420884e91d7a0324062876b040a14b428387b30432055c08887530b0a1104333880308a6149a043c0f700b6202c135809f02e2002420880a303ce1e8406282050a5a141c286901d02ca1e2c043801f1721059610281ed051214b43d991a1195e075425286d7012a1fcc1f49160810f002402d8171013e028c0f387a1018a08140f6828d082214b42838ebd0ed603dc405826b09d205940e284411006118c28c845318ed016e04f817101ee002420884e903f2032475e80c5040a14b40f685070a1a095c144828d0322021c02d41658146059409b814d0e1905960df853d024a08e40c781c10b8605f476f405b818a40740518411046a084c65782410462088406b8107021202a401e814d0956097402d81fd031e05942d38d8d0afa04547bb806502fa0244799869080b70974220860700b6013c216846305ba05cc2c2866704ce067c39c42678962149c229881484bb1dd4258877082e704540928f7702fa05cc34886870382130a110c1110b7e0882109c235000e03a410980d90dc212c436f42358f7e12c43dd4213963a0e245904191801203240628205082214b42838519032108362dd85c2832300240648ebd013e08342588775018a081429687bf0a8210441b08507228207b4146825703f203dc09284e9234237dc120814d015208c439c81910dc10836004841106c2032406282050a5a141c8a081ed051a095c75e809f03f203dc09284e90f7620743b8853d0a3246846fb8241029a02a411887350dbe06460c8835701b216ea0fcc0090822032406282050a5a141c28c81f883f71efc3ba81570eb107e600480c9018a08140f6828d04ae14b475e8171013e03dc092834b234209040a681fb0a7a12c43dd87710e6a08640fc41fb824a1efc3ba881d0e7208642a081f983223bfc1ab41998332070c0e28ae483332efc5594171813e03dc092800909d206640fc83891d7a032406282050a5a07b414681fb041a4684109823502e109063cb84b10f2505c65fb8ba5029a257c0b881430e7108d6109800901ee027c0cc81f9019208348d080c5040a07b4208852d024a3af414681fb09d23a7c7ac836106ce37dc81680a9029a08d45bc8af102e21efc06c86e0846b08d45fa893317e210f420682d11e0d08d609281710f7e1b8439c80d9028624120b8c4b10f761dc439a879302f205c442842138012027c0cc81f90192031410281ed0a5a0a340fd80a3171a05344a281430e7212c439a420d8012031406482050a5a10447b641fd8eb212c43ab41fb8822141c1c4914106c239a20fcc0090822032406282050a5a143480e81d19d262fca0ccc1d10332202c07b84e90ed607e41358a51147a05e48568f3283f303dc036876a83330024208800703a201fc1f9819883a3002475e416b8412211204fc0c90012027c20880c5040a14b4286901d1922007c5ff409f80123aec0e881fb0822141c287850d03f20024001820d0426027c5e4816b036e16b4307851919d637947478a0322a232e20b5c20d0012027c5e481f9038a0014675409f801218bc274800901ee07ec0fc81fd000e2e2458a80e901e608d44ed80fd15a2070c0db85b50aca05ac04f42359bca001461f421388220d84670915908220d8461783bb003e35bc665420d882214341ec81fb01ee002427481fd162a08340bb83731d7a1dd2106c4110a1a0f640048b1503f603dc00384e9144208348c785850cce40bc75e807f0eea0cc40bc8b6c841b0dcc3df41fd84321efc135902f1d7a199c3af858500da04520fdc00922ad07e6064841103f214341dd850703a20d9c07b800909d23af4062820503da450480e825703f607f463282190f7e1d7c0bc81770815) (ReplayFast.packedGroup 6 0x23e1fc83fb08c101860fc8009000e0fc4030408b808209240f4408784aa039a01fc04102520a4c1458187001207e4003803f07f209f2030c89f03d100fe09482930516061c01f820300120fec0458f4b005a07e4030843f085a0fe4003807700d60d04157808f14662a440e2871480c307e409482930516061c0038077007e080c1028003051e00241fd8f4b005a13a403083f900d60fc40f4822701ae09a40ca917b026a05fc0568143010e3ef40514195919622ac46e88cf119a04ae0b18d028253002401f812b051a04a2095c03f02560a5413681e882c3071c109412b807e00241448129874607b2045c0090822466c10091a1071a075c265824f0a0d021e12b89a502f2269a021c73d0cf2010c3b240839c2e113201fc00907f207e401f80f704de07a201fc02d03f2001c03f812b01ae022c09480870e7a1b9c3b3875d0cf204941318343032a044c2c1857d0aa2020c01f86bf018606743ad823903e2170c43a8873038a21c2043c08b0256412c0fc802d09d2058410a800700fe021c09a4161800e01fc09a817f01ae03a40b0819d018505863bd86e902c21cfa0cec24d225904a609481e8832f0d3453841618466055c7c5412983f204ac04580d7044604a40f786a5032e0b9c0b04087810e001c03f805b204234c20cbc215000e07e403f812b2096022c8108197144e04d4687419782521a94045800703f201fc016817f0e7a1b9c3ae81970ee2459c11c8541041e07d434d417f80b607140434161800e07e403f802d0eb61e1437487770e7e1e4c09a812504c6063c2a086270b0615f42d585c3047e05843ca817f09fa11643cb4129811604ac06b800703f201fc01688451c3206ac0d7808f0252021c09a81c50f221e143bb827f0e2904d60e08a32810f021c54841298e7a1b9c3ae875b0e221dbc092826303e208e466e857d0225023e514805b22ce1d6a045c12b2096001c0fc807f005a002403581a70116016c03386e70ece098c1fd81e91daa065c0ce808f108a386416881af03e2092c09a408f800e07e403f805b001201ac1fd87750dce098c3b3829303de1a9404781350ee200f418e84b313d5022e0fc81a700d604ac003807f025208540d980e905a207648cd80fd011504a60fc81a700d6001c03f802d02521b9c3af826303e6065c0ce813503de07c442282d0832f00b439e81971bd21dba0f9c75f008207e4035800700fe13f46f48340833b1cf4035800700fe08e4168919b012104d60fc86e7024a0024274834907f61dd2094c1f9034e04ac016800909d2095c130835706e61b940c781290dc604d40f980a311262e140b08349071d04a601681f90dca01ac00484e9035638640f786a5041e0824382869505a2150409482390b8636340ce838f87f61c2a1b9c1f9034e01ac003807f005a01cc3a6809104ae01ac0d5919b0e520b4409a812d17090d5e37680730f5d0ba612682e8825704ac0f442e7a25a030a0f4c00908220fc48a5412b83d204ac0fc802d00120fec0208249044e0a2c17383a309c50b9e1a0800704ba01fc2088003099e0b9c0848de900c10b9e003807f0006018c173806b008a09c20f4c12b00120fec020843f068104ae00380091faa04ac0fc8041000e01fc162806703d20dcc1248227051621141ab82d086e700745de4357838a007466a42d18eb61e1403986e883d307a450f412b82560924020412b801207e4016822705160a34422835702560b44154837f22923662168c1f9005a0b4405480c28257001c0fc807f005a000c05c810902560244030412b8596001c0fc807f00120e1c208805107e20c44035836302550d5e003807f070e041c16882fd07e2156c80f914f06ae0da6048806a86af287c8108a8308ae2a22168c00700fe000c031808f00d601144d8427d80fe02420d3c6eb0f3e01cc3ae40679ed2016c3b3402d834e0024208802d21fa09bc13e83f10a1900b601681a7234e019c168844100810b46016800907f63782033c0670311069e01681a705a20242184c257028e1ca403986e285a307e400482cf800e0fe403f4285858a0a14167830905a228fc1a6c17914a50c26520817914a90b3e3e784550f890a16467817911990a0616781451da1019e2088fc3050a14cc2208460805b07e4004800700821104033802d05e20c247e183f91e85070651381791449021e52f81791495016e02d8086805b00241fc81f9000e01e40c4806b008211040d2834114d628cc52e8067082a00b401e815f000614642228ecb1522017c81081c520be0a0450f80fd03b106961fd800880cf07e403381a5029e080c7b040678382019c0fc82af07f200220e0c041088207e400381c105e23f0c184c46507fe118a178c33900f107060208441001214cc1fc8460833b3ccc291870509661baa033c041088200b401e81f90b3a19cc399819b00ce067428c844505e21c9422783471f6e18b40328fc31b3e15a41378d810381019e399834d033607e437184e90e22019c04185591b1a15f418484fd09f61c7439880df0c4d0c267718f330e710bc6020844103f21b8c016803d0012001c178871103120fe403c42f18e6619cc0338fb708aa0fe439442af800e01e40c4814705e2027c27040e7882214140738506805b00b42228041801210441f88f3e805b1044016844103522bac737402d83f200241c384110006)) (q (ReplayFast.packedGroup 6 0x10440018007020e12bc26686a5047a464c16c820f04b214fc11a86450f52049415b83a9071617fc7ba8d1484b300240ed87bd0fa60adc213423d81ba081c00481db0986083c04c843902d231145f98d1505fa460c2268c8d02be340a11ac00902d2109a107c7af0fe213b43f642078012001c28e918305120a440c3807f00cd041e1b384c30012076c083820f0f5e1fc427684b709621fb43cf87eb040e4502107c4c3087202640b48895112e346c76e82ff060208f20b4c2b71db9041e3178bfe8133025c261800903b6104420b8b2d18fe310c5f887af228a0f6c1fa83f122921ecc63e8319056e320c3d4846105b2109411a84cd0c5d025e0048411012e2e8c12c83db205a140204bc4fb098600240ed837707b6139c26d87b5012e369c00c8426812f130c27387e70012076c3da80970132041c3c684df00121474129849102d1041e00481db0f6a194426f40998012076c3da84c300060df415983fb102613b440884450eaa0c4421f81a3011e20340b184511899025e26184e7099602643c680970db6041c148828f04a205340b4c755025a1cc204bc00903b6025c35880bd01aa036c1078b0502861cc204cc00903b61ed426184e10fea0fec40984ed10223e0c13b86db02d2026435844e1801236ac26fc81109da0fec40943778986104481687c306ee076428084db06ca132c27084df0f1a13c41fd87968a030fdc1f88df689fb00245588b8c89f7130c00481db082224144a2895d228a087c1ed83f1205a394c7b58de289cf0ef41e18b3289c7007c59744e18996130c00481db039a313c8a28aa689bf130c00481db0f6a1dec1e181cd16710966261800903b610445988c47043e1ed4113902d04b22b7c0ec8c9b039a1dea26dc4c30012076c5788b8d228a2e8a265c4c30012076c550914515a9132623380668987002460084c1802e259a25dce331c820e1c18a8628895309bc0c344a586da4662249c4cd20c6134a246c32d05e511de287844688eb08740dc40b19a8e02c4225447188e205f40bd8be288e3290c0bc8a5688d7113c8c4817d14b110861e4842106c911a689d8a8888ab0fcc22a4427884e31148338b1c884f115c213821f1925115e597821b16b111561bc835e885b0d941af84810709109e10e821918cd108e0048d9a852705141114083812621ec7a282931c91015602a808285830c2c1f88fa505e600041608b4c88430fc41fc82f285a70cd472040f99396271c4ec842d13ba135c213843513ae22c40eb81490b161874211842105a611a407c89ce884f187c2c98426885b10b44e5445385fa04a2216c9d921de164c4e3842783ae22c220fc487083b0a5c0048412883712148164417882e087c10d8b2c882f362458d440b8c76187420f4409a1422f92203c017180d0ca6194915c880b005448c43ef802e265a0ffc2d71be9033e0ff80ce87db00e473283312079062e21a818a87d7005c4ac43e586ce3f921eec60d1a660b540a48fed0c490f2e00b88b8878f09947c943c5870e193a1d8c3891bf90ebe01d8ffc875b099420643ab8012360a1d3c36d05750e3e846904886e710f4181902b11210d5e3898711001508f615b83a904790d3601b807e868712b422683671ac5099e7a0822b062a099a19dc033225d0c8e14d8dcc85cf3a9401b803313490b4618e817b1ad90aa626b84ba850f100c1fa80f085070064412427f803e2bd213dc21f057109a600b8b8284cf0bf47e5426396ee005c48d42619716005c497424f80363002125c4391e5508fe77c82399c12392a11bca3d002a24ca113c227194a0f0c64a4227877e0f0464f422383ce32d2109c1e71a85080e00b897283f3356462c41f5827e32d20f9c1cd1f7907c621e865f0a96178a0f7c1e7028a350a0f4c2fd1075065e0f48197147d07a689e817702f6302a0ebc1c50319070600482991b3506b676484a8834f135c76c8dbc834b11dc21641a3a1a626ec4ef821d13c50676212802a832b0aa48c8418d829204c20c2c28d236105fe11b851282e705fc09a40678676019a0b5c26b081505560fb8286829f0dc4849412988723eb2059c3670165045614d8d06822709ac08a40e7801a055206ec47d214d022e01c8e6c810f20e42a588a880c30a5c6aa4041887a309a01fc27b04ea030a016c2190ae60572004c02d07ca0022016c02d07460022016c061034a021c016803f089e07e400484e9011607a41fc83f10082023c23381ad04de0614239843f029e037411340878512021a059c0e7103612343c9408b8d4a138a030c02d007e07e404580610a5643fc0614061807e01840f4408b81663b14016406180120fe404583eb00c102ce01681e902d6000c05981a5000e07e401f8009005a083c0cf82f108220fc428280eb0492089c0c6828d1f76053a016c02d2336076401f844f03f2002427483f907e20fec02081e90116023c2338277230a44b41378185087e099c06ec06501ae044c37a87e31efe3cca016c03f089e00b40fc800909d20fe41f883fb008207a4045808f08ce09bc0d19183087e0a541138185005607bc06b8065022603743c0411382e604a408985830b0a17ac33385270fe20c8c40941738df21c041ef832305ca10242f44129824a0a0c13582630fe2207440987a7067a05cc10283b90d69037637a87490fc61c94092823904d60372073c4931035) (ReplayFast.packedGroup 6 0x87404283db07ee453c37c80d90d9e0ba4054878503862b6a0a5c0bb00e600240a581a507b608d43f341a580122cac577805b03b610448a781a50f0a36ac1078397229906960e181c5153e0dec593414b80d20024083c05b0436288c06fc01b162d02ee034800922ba109c039805b0176037c10d8a2306362d7206fca1306362c7a05dc00904320874638831b14c502163f3807300d200fc02d821901be08d408386f880e701cc0038d7500d2016c00483c907ea0fdc1f887f10df2369c3f2842701920a8c2338767047a11ac12b8389042e09645314073800e35d4034800907e2369c1fa83f7084e03241518467047a01cc7c782da80e70bfc22c812680d300240ed87af00d2001c6ba80850ebe02ec3d98da700060f241fa83f70f7e119c55b864500e629dc5448389098902ee003880e810b001c0348d7507ea0fc400380691aea0fdc0a54069817601a41f883f5010a052e15180c8810b01a400483f507e2407400381db000602ec32287af0ebe119c55b8073201501a604283fb00d104362388a8280d300240ed87af000e000c05d86450f7e097c13581891b3e0a8c22784610f36027c333858500d1027e00481db0f6a016c20885270a5213ac25781e709661ef425c87bb22820d8a034c00903b6044c0348de90cf90216003800903b6000c05d864501920214151825e810b043400481db0f5e00fc05d80c9040a001c0018645098e1eec16c8189235e188c2b4814b0bf2113c33e81a50f721c74034809f0832021216cc10d0012076c20883650f6a08d40d1875f02f214dc1b0410d807e02ec0648205000e00240ed80030c8a3af40f6827904bd02ee00481db07ee1ed401f8107046a100c3df87af082202f405d8da70f66134c3cd87db096e0b640868ced19ed0b66510831b16b504368a283c119c1041e20880bd06c900fe00481db0006001c083810d060200fc23382d90f5e19143af8ab707ee1ed425f836118f231ac1e18b2486c300240ed8177143e2a0c8a28a94807f062401f8fd285b30c0408382d908ce08f2180c40307f6031216cc05b00120c040518361043a31c4531918705b10436083805b021a031406183f107f60a8c233825f047a0c0418b821d06c32c7c509825705b10c5e05180091656461c06f876c8603016c004821904362d7458b8a2302f20b6618e8766847b016c004823d0432086c5b742a3831246bc6cf814b08c1097e00481db0f5e1d7c2338ab700e6287c5418a95228a297212cc21d142508f602d8009164a087463c42358012081c86a8b2a840f37140048c74834700241ed805b03b612e405187b504324272083c0071aea3f547ee4097813623dc47891bf11dd016e083809702de068c02d823507ea119a0d1c09702de041c00391ba812f041c1f8810707e600240ed82070f661ebc15e81a30596001c04b82f705fa041c80e84c3165e311479285a30baa0a8c1858c7c8347081c00481db0f5e001c04b87b303461efc29e8107203a130c20880030f520ea415b833f112a2cbc6228f250b46353411e82b106c21ec463e83f719120dac322826b00de157211ec3671ee60f246444207820e10440d18207046a0fdc11e8259099a3af212cc007012e0bdc6d384c304be0b6421f8da70012076c12c820e85b3109418582d884b3002421382ff09da096440342ff90160adc3eb425f820e0fdc23080f704ea032211ec009040e08d46d384270ece0af43b5423587e6041a103c3f1020d068e1fa810682d31d943b482a10ec1049e3b3876b056e1d82083c097098600240ed8207046a041c3da825f0012076c08387b509fa025c00382f909862c640d18755088a20442768dd71025041e00481db0986025c0838169000e0be417e8d75047a049c21d87b305fe05bc1ff87bf09d61ef422287431be22ccc578835102c637444de831116590bfe093809702d208f40038d75098600240ed875f05fe0f045fb817902ee328c1988a6885ff049c00481db0ebe025c0b4823d160a05dc0bc8a1507da2cda093c09702d208f400382f9098613f427884ef0346375c093881e834700240b18fb3034508f62618b1907823122103c00720d9041e04b8007098600240ed8207046a3e047ec8106840f025c0b484c30012076c103823d0f6a097e10f9120847b0f047344235812e05a4261800903b62cbc2138c8907821ed20b4c411000e407c1b2410787f6016c0c480998eea1db4278875e812f025c1f981070132130c00481db08220fe41b284e70f6a109c19a833300b606243b641078132321c8a481068133025c2088f5f00120f6c083801f05fd025e004809707b6041c17f801f0131041e00483db03b62cc40b482270f690266261800903b6139c3da915d084d025e04c84c3020e00240ed8097046a08f412f87b50786452459742ff898600240ed8b05228a028a12fc41106c60d9c00484271fee0b1211ec4111de2321a11ac097098600240ed82072242451400f8bf4840f007c582416989862cc410f8c46820f10ec21c8c46812f0d3c04c84c30012076c1dd83f507ee0fc48a4914f06ce025c5988c47190e10ec10f87af02d21eca04bc3670132130c00481db0872025c40587b30fca1bfc29e825f084e13b40928fe506360c5c4038107040e127c4028dd11dba0c041da855c820f130c625821f1669025e261843906ce026404b800903b6))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c0748461021603dc80b805f0361011601586a5005e13940ce8069051a3d0c04b80450136062403583411cfa2922022c02b033a01a401480910126017c5d44043845207b425080f0805f036401580691daa137416f402b819e036424f8277008a010c26e802b02a201a48bf805100060ac41628029016e0c4c03a8f79089601ec017811b061202ce14280b2816f00a47898f46812f00a40038273050d01d60b68f5680a301a401480072255010e06c849f008a002410880030562033c13b86a500d200a40038f4702363c4c71f808d0086441c0b88da9051a112c114831307a203c2021c069005238fc08d82c5000e10bc8788479088210fc0c4829505ee01ac02883fb017e010c46a80171481010e03480291c7e010c00f8a488087001c03482f7031209741388043001221640cb810d06323b92028c18900d20b1406482790a5a01448a3916b024e04d408680ad025a0c643a640518312002453d8a5514ee29f429081fa808b01a406780d9093e09dc3528029000602dc022810b00ea025c05e8051009e017c11581af052a02440908085018502f6118842f029a0a340f68cf2812f20a403ac2770006036424f80b7019e011408582b100d20b14352802909ba0544015917f00be026c0c48097088a405c01781210a720c2415780750165026e0348029000e18f204bc06922fe05441628029031206c414a81210a720abc035807501661c4202fc051009e112a022c2770006036424f80b7056201a4162802903aa011426e81510056026c5d480970e521a5c35c872b0e2a1c843998221067e0edc1f4823b0a86023401e857880bb0fc40624045805201a413b80d9093e07545d486a509ca000c05b82b10012033c0038045029a06ac0b88da9051a0174225822906260f4407740458006001c2178de9088210fc02f80450179033e0148007019d03660148009000e1474067c255049244fa05ec221115901a61fc8069017a091c014800702360fcc07540bd8052002408d85c900d102ce0cb8147017a237416a8720805f000c15880070ec20d5c0b4802e813f02cc04f878681833e8c07840bd828e266465f8165199d02ee14682910451028e1218228813f02cc40d848f0ff102663c5877b0f0e1d6c12087970f2a02cc12d83e702fd01a6014800707e61004078405b80120a2c1478228805301a400b802900b600248b69137120501d6399873908a21ca2034c02900b6028c10c80ba807f0adc1928601072100a600481db005200fc3df853700d100fe034803f0012076c01484af089e019400180070246191413590ae805300a4091803e805300240ed80290f7e01d41fd8ebc80eb001c0348075007d00a60038069007e00a403ac33900fd00a6003800903b6000c322803f00ca026403a879b022616042b5858504d614f4092806904ea3af40c081ed21d202fc14786a504021c7434587bb0ef60ee406781550b3600a43a186c50cfa013c0b64075800e00240ed80030c8a09ac034844f007e019425b84b302261ecc3dd85850d4a199c16782f100ea0fc46ba809e8133001c00481db000619141358069089e00fc03290ae80d300fc09180690132032401f81230109026600481db00d200fc208832f066a0fcc8a181a3208a1ed2042c00700fe09d407b406987e2001c80f8069072e068a034c00903b60fec3df803f00ca001c00183fd0c8a044c2c286670b0617ac2c0854f0afe17941fc80690ebe03dc14687af010a11443dc847b082a09d43cd853d051209ac09283f10f6a016c0f381df0a4a13ac3de851d087e122c3d684d9067a0b941ef87bb06420c142ae8425059a1ea2042c00903b601a43af83f907fa03dc13a879b05160fec3df80070006191413583f1203e00fc032809f0cce16140894069807e05bc03480c1059d01a60b7803f0012076c03486a1017a0b3a034c0cb19e500fe034803f07f24672034c03f080201a2039cb5700322452034c073007e01a406c80851426002459580a303b6001c1f98dd7065a2c940be809881b7007c58e40d980d200fc1968188810b01a4039803f010a036400d80ba81b300240ed875f02ee095c1968b10810b01cc01f805b0012076c5118a1104361d7c0bc832d143d01a6039803f0012076c1f980d90f6a021450d8a23077a01a42bd408581b6021400481db01b21d7c01f817700d2068a06dc00903b600fc1f980d90f6a01a411a40d980e602ec86d800900e6041a042c073007e00240c480850666109c00f80bb80b6002484e80a2810b00240ed803f07e61ed400380030c8a05bc0398315010a01a40d182351ad642a2042c00903b6188c33e800903b6062401f845f0f720ffc3df826b089e01cc0cd81110b0618b41a3407380b601cc10c803f0012076c00383f907e6100403487b30f6a036c3628085065a0be40c4875f01760d443d880a907020c3408240bb88d611a2042c00903b6016c10c803f07e61ed403481a3010a45141e090a4810b00fc03481a30012076c02d821907e61ed400d8a87077e15ea039c05b007e00240ed80a300e602141f982070f6a087400d8a62810b016c01f83f3010a08740048a63007e10041968189047a095c18b86e6810b00fc03983f3014600240ed87b5065a06243af80850782461c63c408588d631ca039c03f00d310447af403f80b6002401f806900e602ec0a590970432) (q (ReplayFast.packedGroup 6 0x714078411396720db47668904821f0a642118b6721b22cd48018b668217005c47f40d9853210f421180d8813302647388b62813302f402f810b168a2bcc5838145165a079c65a8aa31636000c0a2843d0036381450b8099137d042e05e810a821b055c09e410b80060a640858d771619042e14c842300be042c0868111087a18546998113038a043a089c615166a0f744824111963207bc591410f9a6a34fc487410d80060a646bb8b608217000c14c8d7715f102f602f81c101aa02f45a48b71020f0db47588b28819f006c51040bd9d66017c0e080d5019e02f2082d0cb200502f602f80f7020a10f404f8b11160a2c4c24b80bd0135027e69c86151a4a344c078836d20063c6459b82cb013e04fc878410581de2c0a080ca11002a2402077c0ef164d03fe0f381c52006438c2d6850f10f903be86c80ee817b04fc05e40f795da2bec57e8aef087a006c773909f141d033e21a8075168e2bcc5838d391a4a400c5964075886a03dc06c8d391a4a01d430b85950c2a344c69c8d2502f2340c0678b391e3203e61658f4c81ef10d406c8d391a4a03dc03acb051626071403a8e2a81ef10d469c8d2501dd03c600b891281df2c9c8018b1881b30eb457e40d5a3722c34068c0171219033e746812d1d21030e00b8904817f0d9c00240bd859643c205bc61f0c2a3b742c9860d06ce432409840b38c3e3b742c98367026206f485540a7800611f42d4409f8c3e37442c982fd025e057c115409b86da071481490068133003468840979cd63f12046c5371f75021616b805880f7000c14b8d0680f306f41b390aa80eb3b9c25a84a480d7000c2d440698006034202fc05f1615019e80e858680c70d9c7fb405f802e242a02ec367077600a202dc00302290146241851909ba3ec42d785d9086211e41c682430412133c2978294809f006447f4045941e005447f40438006341a017c52b092500ae0bd8d6480530e6c1af400993aa274407c89da800f0074466400380c601a402d8da7009e011401580290012104400180070322017401780d500a2017c02180c9067603c405380ff03d602341dd83f5095a0a5426682a3092601ac23384c900ce0ac41598d87084a0bf41a081b1152a2974541815f2169019e015807a805f02dc02e805b00c60644022800300be0354064802f1b4602e202ec05b00c606440348da7009e0114015802900121044003836710de0354054805100be017402180eb0192085405b83bb07ea09b42b4809108ce1324266822900d6091404b80671b321132033c045220e018c034805b1b4e013c033916702e613740a9847b0165019e034805b1b4e013c8a38d4f14e9018e02d80450052018c08d80c91bee081429680a90085018e02d8411009e011401580690052001c08d8ebd019237dc102852d1c520cec021828705120a34046816d00c632bc233910700d6129c04f8099146a05cc8b34063808a00ac2088f470696029c256405b87e20ff40048029000e03c48af80b7009e01a41b4804500a2013c1f883fd001200a400380f122be01a41fd84670742019c1d1805b01d6091c65780b71b4600ac208809701aa0d640548aeb00ea12b41a5809f1496079c54b404f80d200a40048007009e0ff41f8834d22be03c2027c04500d200a400180071b4e013c08f809b069a068471f864f1d7a06446fb865b005e0cec07e80b9048a3664031404f805601a4014800700f202f43528043023e026c078834d033e0fd475e806900520d340278065082212bc26980850cb6113c117824d017e14fc06780d9007e1bc43eb87a909da05aa05ec079008a01a40148411000e02f42688205022e340479180e90cb6040404640bd80d200a400380c3017a047403f40bd818609d405e40c3808a02f4102854d1c5101e603c80690052002420881171a023af48af83f5099901e605b805b00ca00ac034802901ae002403c811f02e20d3413780f708ba4614114844f045e091405e852d095e02fc29f80cf01b200fc3be86f10fae1c84061874481b301a401480d70fe21be43c2872901861d32067c02901ae1bfc405878b0ea61cbc061c125021e09ac0fb81931c7502fe03487ed0fa6201c01fc3a9007d02f63278028816f002405d407980d200a40048007023e01e41a6826f22be03dc1fa8de0812f01a45198135145a28ac18c876680bb0e54014404580be0112027c251009e1932022c0290012001c02e80eb01e2091c022408d80d200a40468eb7069901ee189911a808b08a413680c2808700a4003913e8057010c015840307ea0112015c02b00bf046c014402b80860114015841107e2133471480c8808b00a4004800701d603c412a8228808700a40038043008a017a03ac06904ba1d044d8816314b9017e679826d00ba03c2022c1190051010e014811900120a2428e802b051a0a2c0148411000e035401784ab015203a407583f10ad900be0148007014e03a4075838d094100ae034802900121a9413b80d9093e033c015819d229e014401784e5008a3c4c71f808d0236010c1468f43012e01d40c491ad1bbe0d04035806705fa26c452e8a33152a2a245418163216d010e014811b0012001c02140458056002406780d9093e01a40148003000e01141fb83fd0242369c11482db01de0acc188810a808b033c004802b0852067435280690052001c0228229052a) (ReplayFast.packedGroup 6 0xbf47a0822b02de057c77640b3813202cc1de8615081a344c68e8ed500b20c5416590051e322c9a059cb3d16e642fc04d407981fe017c053847d03420ef426e809900f210ac7e282cb027e02ca03cc4dd08fa02640928b19164a2c746a580790311068e76a83a50c7d068600f806b16b103fe1a7805f0a1609fc580843900d611f407f419f8be6391c84a419d838606da027c04f022b02f421c8114833703c4039819d033504966848d0d0249067602f809907322d945908b331c263c0c76d4125803e2d645a98125165d066e03480b4809f013c57a4197874a3c220c8c00506ce34246e88d0d05fa37040ad418f890601aa0c5c00d02e903c60788072831310d415f8fdf1a5d000e001832280c3000c030417f80060f320bec00308d9012e001804a82ef000c3e54175800634420b9c003226105c600184f882d7000c6e94169800637720b2c0031b6102ae00180aa82ab000c31941478006127209ec0030c6103e60018d9480c7000c68c400b8006002a028c00500c60142078c003090616a475340d986ce0db40028afc813f135424a4097837a1762039c05f013e025c5868073162e12e458a84391a7217cc125813d1611034669082b280e7027c757809f1202027c0398b15019e2c4c0688b0f15da052458281d70b16187407c8e96812f027c0688aed00e6107c75780971626240402f8b0f162e43bc2c981d71609034604f8901013e01cc8d680d081ab0b5c72f40d180322c2204fc155013e01cc08580d1069e035424480c281ab017c06a805f002e243c48b8905028a10e41de8d4b209a0d9c47284531bbd03560a382d702a6035400b890511ca070c74685b51a9a04d2068c10b013e01cc02f80d101e2017c06c801702ca10e448b4165802e187c2db8165003e39120b2c1e71209036602f80d9025f0e6c087c4551b6503460688f3d00e503c65b28b61166610e408740d981b210e400b8905122623940f38f2e81b32cf448b8aab03ce3e240a190188187000c716409f82aa01cc085809f019e03640a280f10426030a067c2970845027e0aa80730216017c14b84231d4e0b5c0788017120a079c10981c5027e34bc87884351221025e1c98e5280e73acc039805f012e04bc58a809f00062dd41de8439162a34e420685f31a3a3e440e98aa91386003468880ce82ab005c48a412f80e6025c02f812f162e10e408f8f271611053644683151cfe3b5a097c073012e017c097814682970d9c7f14147817a242408fc439023d04f61c48ed6825f01cc04b805f01aa10e41de840d1a3a074c69c85f31f22005c0974135824e0b1a097c00311ca22bc0068d1100362322093c3871dad04960bc8efa8243359c593411f8712186a08ec4391acd03fe6b38afc812f01cc04b8b1516c603fc04f4119863204460bc84391a1e345c278818a81ff2ca402f8b750872041a077c3031ba1036e00b88c881ab005c48b409780e6017c04c809701aa2c3458181071d5d035606a80d101b603bc27181e71db602f2077c0db0132041a06dcb21022212047c380da81ab2c0457780d51db62bc204bc07300be025c5868eaf162e2c0c576809900ea2c4c7f08b04812f017c04b80ef013209fc30f85b701b603fc00f845716aa06d459740ff83ce138a077c003013203bc30f8593081a0a6407f8b610036287432a8303138200c408c8aa5001a002a08cc1cd1a6a243207fc09901fe041e2068d1d1b660e6c18a82c7200a0b2c1dd8edd06ce00a207fc017120503be04c8b0115de43bc206854b1a3a2bc443c8efb02b605bc0bc815f04ce2bea06ac1e715e1025e04b80b500060a746e140bd803e2d6204cc439087a2caa04bc09700ea2d945908edb1665025e0f38b3300eb0e6c033407380e601d404b8b0715e62d140a28b4903ba017c58d843d017a2d1c76784bd05960e1c00f82c7167d025e03a80730132025c5b4805f165210f405e8b711eb610341328b56812f026403a807300be03540ee805f017a03bc5898b03012e2c3c1b6843d1ced03be27481dd01b203bc0a280db087a185c30f85950b26007c09e8d3f025e2d54441818f02f205d40e481cb06920aa2077c14503ba03bc21e86170c3a18ec00b81a7122503be0a28b2706da189448140d9802e243a06acaed04fe03645774099813246e45b1409980e601d402f80bd0132000c06a8e03161903560ee80ef01aa03de001841281df121c5908b330d522d8206ac299053a2d7c5908b4f05022d8205ec47f0a3206b41d985ae8133042c576407580e603547598075162a017c04c8b71020e027e00f8b5680eb017c05e809900ea047404bcb0916262c0c1c4843d1dcd01d603a809f16262c4458280970135027e077843d013d02f6576805f013209fc03a80f6812f04fc04b409988fe14642d7826d1af101ce04c807301323abc05e827f06ea046400f8b55165e0db407f411d803e2c745aa8b2f087a043a08cc47f084600142d78215003e0d9c02f8b2f03ce349c0dd85b50946175487c87a2822b187c2c9801f16a22d546a08b2e82230444593410f838a3eba05ec0031c0602d204cc299017a02640878aff162a2d245b48b3b0226108c5b84113828a026a087c299021e2c3c5768b07160a044c2118b1282270db40e28f95205218da087c299021e2d145798145165a084c2118b46821f042c08781450532108c08981e72032))) (q (ReplayFast.packedGroup 6 0x7c749423b802e251211ac0570463005c4ae422f802e252a10bc01711d5069e05e81d481b3003c0aa40ad803e069c02b80ad009e080400d80d9087a085c00b8221118e04f414c88d48427187c1098d2e8443070c82681391a5d085e00b88ab026f058c21e861f1c0a152c09b81588427164c09c8130842308342c8420f801a05520b5c00d02d508362ea8d4d054e0a941a9835507be0ea41a2846e8413001463141fd9f36398488c40dd81ba0fc489341fb802e233a056c01f002e006c0568e7111a906d614e84228347084c4a940ad803e02b204fc09f1e9d05c60ee85fc815b068c056801b02e20efc0da800f062202f4159836706aa17dc00b81a70b6e234473188e0836b38dc1df81a7087a06d400b8d6711bd06d621e8df9000904161b68104835b005c4a340ad834606d402b801b035a02f406c81c1015a3fe481381fb002e23820fdc213211d02b6400847303d610d45358a93152202b410941eb85ae382a0f4c36703d107564ae898b200626320dac1b5041205c418181a3077e357400d80171ab60d9c00288de82e3015c00d80d9802e235a05ac36f06da2ba2052c01f1c71015e05291b7003e015c05283d5090e006c7788a2a814b015c052801b145e3e045dc405781b202d40b8829b07b2015c839417182e202d41ec904b1ca2036419581fd014a007c4f9812b199105c605a83d92096394406c832b014a042e00f8c5e81b7007c64440b581b246dc0b880a501b23e0405a40d983f63f3c05281a280af059402b817c814b029483e801f041a036a052c01f014a07ac14d81d5007203647c08af507b2083a06cc1d5014a0364825832b1c7103660ea810b014a07ac57a8af3060e3dbc57d82fd086e03646e841d5814a0752085c0a50422042c825832b1721042e0f580a50215084605290ea841f01840bf40a5841e41cc185801f041e41cc17e81fb20960cac0fe80a513ee27bc4f084371ba20d9c1b6800513f102960fd820f20960cac1088eb520960cac0fe80a502c6005c681897c814b0a6c01c907305fa412c19583d9001605f405780a51f7200141c38f3118c508460fd820f07b200e408b91aa841f07ac7538f8103f508360f58f81121107ee00f81fa840f005c45941fb83d6081c01d81fb21b5081e0d382070413006c751420782c6340c00b81ad1fb2006c46e40db83d6036a100c01b211d036e00d80da83f72864194801b1346058c6818a1e83ef28ac1948a3283d7007c0f541ef802e24720f5c1eb1f0205c471c41eb82e2075600b81cb8036232a0e4c993008626520dbc3ab12a905c600f8170836b005c00d88d282e305c42e981b502e23e0419480170036237409588aa836b05c47c081a7802e46f20d2c51906850686006800282e3469414d8423035a05c40d28e9d036206840a281a7038a08647f941a7807227940b18d03036d06864fa9053191505c68d2829b075606d414d842301ee05c40d089f719aa318466b8c8d03ce37920d0c03908e60cc428141718536108c0d281a102e20bf418581a714ca29e41b681c9203505c62398f7902e107262db801b200629ea0dbc1b71d6a3d241988ea0836f3a846d0833105fa3f441b3836d000a318c66881631b9e25fa0dac017129204ac45c41b1802e25220d7c01712f506b600d90008357005c4c841a7803629b20d2c1731d063e040d1c01b11b1068600d8a7683370df400240e5862203920c8c233041906261bd8004827f003c8a8412585be054a08ec3711df903fe21a80fe816700c40594115877a10e42068d171a9a044e15e8ed681ff0c6415f82bb06a2345a078c47f0b5e021610a819080f3057c0b7815880e70ccc8ae405188721784802404f80be01cc0278051010a01e403d8b1716260ef421c8f3502522a7417e80111bf20aca068cd4b06ce0342059c00d001502160278b0700be014458b843900e601e41a783bd07b602146b38b12810b11f458b83bd16062c140ed821b1f6901e60278b0d00d201ca028c0730906107403c804f00a201cc5818b0700be10f40428b0901663d6c58940b380be2c1c0428b09087a0f940024085887a0a6402183ad162501e6027807309062c3420e804f15da01440398b07053a017c0218b13160610f458281c50c2a3fac80a4051809e2c3c039848300f2120c02f808500a22c4c1b680f705322c2415d843d1605014602f8b03087a0142042d1b9161901e620e8b06809f021402f807901e2013c0cd80f100e6017c00b80b3122d02f6241841c80f301e414b804300e502de1888dde813316240eb408580f201cc0428ea680f301cc02f80f1033601e405b809915e62d2c5a28b2d168e10e430a8d3303ae241a04cc05f013204540598b3d16d6044c5b940b781e201e4039805f08fa02dc5798b4b168a10e40a286150c1a0dd402c81a3059640fa05bc07308fa066c078807900be03fc05e8439016638940a28fe302520a8405b40bd814e02f207fc34f00be2c042858af10872352c69c83670abe425204cc34f00be2c04285811d15f901e6078819b00e6017c03c8af3169610e45968099168e071430f85931a6a241a04cc099169502ce7f8888c813310e42068d091a9a35c47f18ed706ce0e1c88580dd0a1e147c2794079833603c403980ff00be01e40598098824307141b68d4e813302f41de80990c3e10342a58d1d024204948028d93062a) (q (ReplayFast.packedGroup 6 0x38520d2c43d0432151c0b188f512f2062c45e4197834a065c0d781a5010a015c0c8419782fe0514824858f1a4a0a4c0e18085015a015c81981a7003e331474f8196834f338466f801f212233020d2c1a5034e06be00f80171ce225220d3c20902fd06960bf8085041242820d1c01f1981065e811804e82ff007c0cb417d87ae3b0c0be817e833308446504197832e39c47494197810a3a12090c36704aa354a082c3bf01a1021600f8121028a02140cb80ad020a066421e8137209a084c00b81c500c623040cd88ac833304840428197002e25240a280bd0382068c4aa4105810a02b403180850242015c082823520aa005c2c78977038234940d34121810a025c0568057048e018c00b894f026e22fa042c197015a075411181af028a0214090843d003e005c82688b712d2062c4774121835a021600f822303aa065c0568207087a0484110840d0c3e005c0de81c50baa34740f4815f04a202140c5824b11f102160568031032e10f430f81e902be103468e85d5024207140de8017010a0034005840f034a25fa042c43d010a0662128c15f087a0214460424b88fe0692042c08503f9081e0d7814503aa065c05681b1071e081c0c58216835f007c0cb8223015a025c0ea823f087a08840d7824b0316005c47b424b812e3a6a111c1d500ae092c128801f032e05140568057224a08d40c5801711e6070c1b782231baa3ba44c6424b83aa065c04b80ad00ae32dc12f89ff0316261c573814303860dbc1118dd51dd233920eac01f03aa065c1258137035a04dc0a280171292070404d89528497025c09b823e83ab007c12580ad00ae041482a80170256163c4bb89891a4a070484881d484bf007c6614197803e065a12ed011009d065e12e80bd032d09760cb8097015a015c11d825d026e02b403180171169097664e8c87192e018c0a289e71122162c0958c9905920cdc6fa81c1070e0b2c2058c9a84b710f47024257826e0f2a12ac56f1abd08d600b88ba832f0fac04b8235032e3a4a11ac235012e015c11d823104aa095c00b836f12ca18e40e0896284b30b2c2dc82c284af005c4b04255887a0dbc04b8c8b192218e46e8861f191e0bf46e081e88497025c02b8247802e261a11fc017129d08d600b8235015a23b411f895b0483062c45a423f812e251421e89610423051470241e39d02013a0dbc3870596102c2c54191802e26120bec165015e05f20a0c01f224902d60b183031b8d025e8dc80ad012e00dc05a8061015a02d402b8141003e06420a0d0a1016a050400f80ad00ae06460c8801700c60b4c09b88b88323005c16989768283007c05a886b032202b404b80d700ae13a40db81b103fe005c475886d12a210d40a041b795ae252c62e81431c660e1c0e0823f18d9064605a823b046a025c0b48017026e22d2082c057045d02d6056809700ae02d40f18017020a251c4b58211031604dc45b41058482007c082894d12f2062c09b88bc820b041409081c5026e06dc07e8190836f22e40e088c0820b252414c8423036e04144a94241930a252c00f89772366062c45d81631a0626241648df508460e1c1658f711315078e0f183ea8423007c4b441e39d0a005c108801f128a078c4ad421180ae257205ac0b50422015c00b894d130a082447a42119d0a02d605a8211003e025c00b80ad12d223bc14c8e15070e0e944b981e71bb6108c4b84211816a0faa0efc3a50c9d02d600f80b503be10f4108822104960a64090801708463daa108ce93002e078e21e829908460eb44b141df847606c414c8217210e005c0f381b6816b025c06b805709d208d40ef829908460eac05a906b0b2616dc0ea81431a6a026c65341df92ee2b8c45388a502860dbc1089048832300dc1e98db48283070c30a8d391a5e34cc69281e303be412409981b902820642104c1c3024310f41094097803e0824738820902420a6404b8057009e108c00b895f129a40944c94209a37208220fcc95b12fa25fc21a81f88413025c74141f9838a084a0f4c5930a961862090c09700ae449400b8e711309025e1238057009e025c09081f903d210f4812801f002e07ac4bf41e9803e02b400b81e903fe25220fcc0cf012d07a64a8843503d62522090c097003e015c8d69124812f007c12a824700ae013c0fc809703d204848129040824310f410c83bf024234f47408cdb08e63e146c590c083d310f423980050a3207a42234097887a08641df8097041209042f18ef52081090667d8cb28413048467d8d3d19aa063c67c409788fe10f410c8cfb1a7a01ac66b82130a32025a0fcc255048e015c02780ad03f208240d683bf04820b246fa838705963dc412c424198c607141b68d5d08e63cec17e847684130efc23f806b18aa11cc0028519048107e6104825703f2315212bc3bf04ae10d46b38259802e254a12bc01712a1082624581c1077e318421a8d4b06ce082212ac01f048e015c1288255224a095c00b898a84af071404d82650272387a12ac1c12249091e00f8057047602b412391ad0462018c09b89e4848f015c056804f047609541188e930532062c21183eb077e091a12ac25504620efc21e80cf03d62b7479a8c8e84ab08c41f5843d077e359c00b89630382256a128c01712d509360c588c280f33d0403c822a8497005c4784247802e258c45a83031ab909061b38544847b) (ReplayFast.packedGroup 6 0x9c0108048839301bc0788107002e000c1078015148a0e8470a4107887a000c14c893b026e22f409e822111e903c60018be500064282037c00300de2e04001864880df000c171804f081201bc047843d2112000c08382d71caa274c6a88163185a03c42eb4107800630a40a486151c0a34cc00a8ea92106018456440f18386054c564408f800624ec0178255132d01be171804f0006102421e908900060b8c027840904320724078806f011e005421e8a4504a2062c56481c3037216d401280a70931023e001840680df10f48448003053201bc2119025185901be0018c2f05c630c425c8107185611cc0378a45011e0b22037c219087a01ba078c2e3009e000c20481c90496054410c843d05c6409400b8c2d185203c40a483db0972076c42641c9843210f400182991276409469e81c8838f0dc40e34273843617d2138c40d0baa3b7478c8367000a2762136c303087a10346f785d5062a35fc7b3426b860604a2133c163010d071e0e38efc84bf352c1e0912284a3000c12889d28497315c603824b197a095622d813b1db509460018b8117ca0c0c0b186552085093e00d885880df34e468b857100de038a0d2c1a51451092e603802f175d091e00b899e846b05e479042239bce07b2104c6151a7234cc6928475031b2e2c61c818d1285081e6b0818d02c624c2001c003073641fa102c43517d107e65bd8c0d204a2f7a0fbcce520aa280a0ecc3c3043e354a0c2cd0f1a2e05bc83040418876010205fc0bf014105860b081c3030907560338b92839f147422440af815e355a0bbc21f19f503160e790cd086e33a2001c0c5000502ae10f8cfc800707540014029802a24e2001c00300020e6c14c8028809710cc0ec40299f0e36cc0258029080202ac21640df9606272409e8abe80970d7480e400381be3c5c06f804b02ee28a451e8003135204ac52841a580362de20bbc0df009639c400d824f086605dc582908b17b9037e0258e71056a037c0d281f700362e120d2c1a5144a05dc1cc8a27141e3ea451b41a5a1c2006c0bb839916ee2bb45c48e5b04f5037e0258e7101be06945248a95073229747698a92834b069400d81f902ee2c420fcc39b00062fa44eb843b02c635442eb8c3b0386465456641a5803630f206fc04b1ce2037c0d2843302ee000c1cc81f9025e284c84c8a6083f328ec50889a502c620e42a5865e834b293c0bb839914c6461c5118a99086e38f206fc0df086606940ecc21b1e19069600d90d681bf012c738817703b2069406f41d980362fba0d2c2190055012e02581a50096299c0fc804b03b2290c54189ad0256295a0ecc04b1ce207620d2c1a5145907e60258a671ce2012c0fc8a43150e2a0c0aa84330732013c30f8a85043a02120fcc04b03b307640e7804b0036308c5f184711e3d076600d8c26839f10ec86641a7803629ba0d2c01b16fd06160e38b8682c32ab40e28ace825f086c67d40c5873636cc200812f23160312088c4731001043e0b08aba809739c402540ed887a10e462d4075887a10d421c8c7880cf10f421c8b9c80bb0c74088404b80ea0e6402e82e303aa0a641cd8e5f1b660fcc01484011ad2031410281ed05120a3428e847b088e11240258d9680bb0b8c1cd8db31c660c540ea80ed009e019c6568d1700ba0f0c642406780ce36cc17184011ad2077400d810f1a4e017410e8a72821f10e488640c7887a10e45f740a9862a02a2033ce710732019c52680151281019e0d281a700ce0e6c30f8593018e28f451f8a251ca623340eb8a4a818f019c30f85b7034e061400a8075123224cc087893f03b2135c1cd81c51c5607746b480c708063f2443084b710bd043e1cd810f1269069e02e81a5887206ba02ec40d1a3a17541cd82c71b660b2c18a82a500ba0bba0c2c2371ce206146d98315073203b40d28a4f1422293410d83c31e3a3e9c028816f1c1a29220d2c015128239cc4a1890105720f0c78e81a71279061685d8930815f176c1818e3080ab02bc02a40b1861602c206ac28b0309034e185844c815310ec863406d86e2073a033c06700da296c00a894e80cf035403682e307363e1c6d382c700ce121418a82cb03aa03b41f9804f0052100421683671ad2031406981dd234202a40f6826d106a2f740d28b8b038a31020eac39b20ed06966ff85db0bbe34746898d25054a42c47778c82820f0f0c685406d834a0b8c083804f073636cc033831500da1014512406d80da06be8618a4e80db08641e18dff1e3a177c2b88d2501c634b40368a4a820f0e6c0d2843d01da2e0c61c821b020e30240b48e5313aa06bc61a4107887a041a076cf87090a0e6c6d98e3307e600a408d842d1ad2031410280a903da09b407641af82c616ca0d5c43d1c01069e87a8050834b069451e8c01063a05ec7c384851de62ffa0d2cdb306662fea0cbc037034d06460178e3882ff00bc32440ad80ae00bc04bc017124502162db8d3a805f025c042802f003e005c0d58e7112f500be8dc808500ae064400f80ad1ce2005c056814502fe00bc0cb898103ce40640e2818912fd065e00b819711e100be00b80ad090e065c04b839d11e2465401781f882af05140ab40ad810a005c4a68017003e065c0a2817f010a025c0568057087a06940abcd3d0c2e187c2ca81e902ae3a420d2c1a5009e265401b8979034f0e9402c82e100c2)))) (q (q (ReplayFast.packedGroup 6 0x58204ec0e300ae2e02016cf810059011621b80550046004c7c0804f01c608640be81eb077e02f40228fa9037d01165568b831712011407280050242271a02ac04d0026008c02a8263226a038c04e88e7201a247a04ecf8101c60a64211801716f60f1c5c34055806e008c0098f8101c60274473891b123210dc0bc82d3124e03e40b48117032e24b40f3814f1af624ac10a800501d20aac02a409d836e008c0098f8101c60b4c055803701f205a405e843704d2005c5c48045000a0aac87d83351e8a3c8a022cb8702c20472016cab5201a2eb2009c2830026000c73a4013813a069404e90a3013a004c51c804502a6246c473802d1195027604e804c8157005c556409d804602ac04e80e380422f1204ec261015602740e4817c8157098400980ab172a21e467d8b808157008c04e82610866004c055821d07820cac01c82c5217a0b2c1c38f7d033617c42b78d0d01c63c440ae40ab86562bcc54d82c5020e42f204ec023013a00840458bc4813b0984011808b21ce05f2016c3c1086602ac0bd85a30b4200b46a68d2506aa027423a405180a2054e00a8017144901460e589188027004c0118051034a008413090df077a086c168900902a50146011801300a2013401082610393098c7b28085002e40d448f4085955a0dbc5bd40518046004c026808504c2098c010807700a2246411a81e7032e24b2028c02100ee0ef400b8063032e38fc5c4831500a1004e00981a521be28e410d804b19f628920dbc01716ed064e1938fd68027064c009817c809b247400b8b78802706dc195803701f2013400941b785062e845e18b91025e2df20cdcaaf172a34dc5c7419382fa0a0c73a818d86563c2c71f418587f210046fb417d9246005c5bf4171877a37b47118d4a82af0a740be408982e2038a026c29b02ca045c01d8f0f1e46013404484a901d1054e5128b8b077a0b42028c21b0a42014209ac481205904ce008829701db00e4005408f853604f2042c08517b210dc5ce4085887610cc5cc4023814a38ba004c009005e008c0428439011d01de1de82d71be604d2011c07700460b5c004802f0006079c0428439086a030c2448153002e267c47e81f521e102160108077055a008e00480850045023e00b89a0810b10e421e8017005e255a011c0230012008400b802f21ce2682011c009002e008403b80090036008c0f382e3011e0214027803700c203b411a81571bb2427c4cc40ed929e0a4c4754085843a02142f1408f805e26740ab8956804700bc87388e2801300244a08077004600541698a4c80470024011843d17d9008e0118009186e052403b802105c60a6404c840d209a30fc68e801515a20df452680111bbe0bf40b2825c80472504004c077235a0024076802100460054063808e817f058c733408f83860b8c206861f041241346978d4d0b26013c0a481dd031a291c1e28ed68047002403b8185018e00842068d4d029a0b8c14c8a4f15a600440b281e2801300240e180ed00ee00840118371011e10f47978647096a4662047c02106e200540478e331c820e1c323843520f5023e00a808f086a064a011c009038603b403b8021033604cc21e904d081a008c5d98565017d066e16b8e331c820e1c18a8e1b086a07040888c3a8267033c5f5408fa09a05245f3400980120714076807705c6023c21e90250c2a013c00a8d33026605a40b182e700c226da047c00900ee46b4076808f086a06140c9ca3b17ce2fa483d81d71bea06dc1644185802a03b2047c09917cd00260768077011e46b421e801505c60a640e08acf1766292c70280b30011049e21e843912ad03b6076802121ce250a076c0ed087a24c2076c6151a6634e4692840d0aca01dc07681c3209a416c6978133037221a40f081e5032608cc2cc8931040e39cc0b488b081db01dc07689310c2a34cc0b1813311d2066c8bb40ed916200841718e8102d2013a03bc077004203b40938017005e268421c83bd0442103447d8d1d0036074c12688e0824f005c0f38021210e006c873802f11fa238c0c588c5026e255a076c077040601dc0178021002e03b40f38975128e0ef400d82351b72234c84f896e820f0dbc55e40f18ace40c203bc0f105c6008414c8077018e3a04206804f20520dbc0838015024e195418189c9134a2774173811704360ef40c24127818e34e4325861f0b6e152c01e813d01be21dc569821b077a3b6c22d815b0372171427a4107853224c4474826d027a22c203bc0f10042041c03b843d03822fb45f5809b004e125a03bc2e301e2041c01082991d021034027807720520994093865506060a841384127827a108c567410780420b8c0018299126210f41368e81081a22c40279029084604f41f040f197be10f4171893500420a640838c0f0436005451f80f1016627340b181f10b9e056c02781dd0b46193c6a6812681e300841718ac3038606e42da85b71a9a178c76b80f1009d041e5ef843d05c624d414c842303f2303402781c51a6234bc10a801503ba28fc32783f11b6d03c61c38e14811f07045f54077838601be1b780248043000c0108925002e2e02010c02101e201bc0e48077002e023a03bc00313a6058c49d843d002a291401b811700c22b240e181330b1a34348d1815b02de0854024c0771f2e3dea010c0f100de041c0e480170006301c4e9816306e6) (q (ReplayFast.packedGroup 6 0x42e10081ef00ee0314017823d002e259c4ae9113025223b4181824080ef0fac11e8077018a07bc0178f0b002e259c873895c80ef080411e808b047a07bc062802f002e22d44b3895d042201dc4b040c5818a08f2072cbb700620392084c61f02c607a2083c33103021192076c1631bd5036e1b680392265034600b892a8173087405c40c98872372a062c0031d09030600d8017118d00b673283f7005902960528c5481730f040cf40b7866e38fa056c32b1c7d029600e8a52813b03f401983e30c69023614c8164806300c4780808d006200bc04e817f014a10f45c640a5806200bc02b8051052e00440b2804f020a02760568030811b0044018808d005e015c028829702ca013c05680e300e6041421e84351731023600f81910061020e193830b079e0bca035c5310672460a018c06b00c600c41bc800300222d0c018806b026a004414b841b010605941bc8011011a048c1cb80c908aa088a046c28f1d8e042410580b880d700c400181f480630044035803106162d3430980b105bd00c6018809d0412023204ec06b0062029400880b7013a011430a8d33186608fc0eb8131018207140b88c6c8183079462340b78062023204ec073040600c400881f8811b0314085406b8062007c1284031802200c41858b4d0c2602c416f80310616184c05881bf234a02940f0805d00d6007c10d8cfb02c101ae00f89e50256323202ec01f1a9100c6052806b219e017401882970166023412a819913d102366778211141100c60188255213500c60188ccd003a2a2a02ec06b219e0294046805d235a083c04e861300f60bf41f780db0346086c7448179046a35ac0f383191995027604e80b7025e281c67880be813b328c64a8ca50232322202ec08d00d6029404e805d235a068a02ec0b700ba008410d801f19f6332202ecca300ba29a205bccf50256282204ec06b003e0932046c06b219e11cc04680ed0672060c230816f0a3e14dc20183f507de027402785a50786089c71e8ce0813b00dc060406b814a057405b806b008a083c04e825f026e041c10d81cf2102049204ec1e501a101ae05b815d014a0a5c090806b0c26010c17e809d039210ec12f821b039f185469e8d3303ed07261308136813b04a421e81c90012078a035c15d016e0484052806b013a080c083c25f020e04de502821119cd027604e80d1887a004414b80d1077e04dc0b289c4839327b41088ca882433954074806b05bd02de0ae80a5016e184c17e80e90392448c21d8120839310f4090c01b04b902de0ae80a5039e011405b81212246097c083c21b020d04860f2801b049e09a205bc011016e07241b381210465073e0ae80a5039e092c891843b04aa097e64b821113cd092e008824b04be10f40b8425f887a0074547824f842226d2125c24b013b0ef421e809c849710f403989fd0422334a0e7c0b703920d9c0e7805f049e097a119c25f00bd073e00f80b706ce3f8c039910e82bb46b40ae80450282007c00891ad02e235220aec1cf235a029414b80f708e603b419c846102de14dc244861301d20bf4119815d003e116c64342338252078e00f813713f9073e0528011011a01140e7837d01d22d040f141cf839e46b40f1c61f0a96007c12581e3025602ac64641e3849604ac66c41cf803e08ca046c29701ee11cc04680e9039e0ffc7dd91af1b3a3f1424d8f9f0891073e2398f431e823f0c6ce81e2811b11cc14b80f7019a122404691af1f3e073a134c01b151a04ac4d7426180e6080a12ec25d042226b409489b484bb2a040948a8e84a346b40d8424d9caa0b5c741424b93fa27c44d5805d13ed08ce05b83671caa0b5c06681c90fb60d546a68f931d41075e6298c7b03ae255a117c01f0361083e14b80b28413184c17e8207025208ba103c01712ad080e00f910483f3007c6338c5f02e231720fac01b201d060e0c1853b08c501ae164806b073e12220bbc01b03e903b619c8f40814b0144008829701da07e400880a5052e01440b2804f0406081c5e681771729081e10390e71725081e10f90e719f62f1a101c33722b907e60338bd317960144008829701a2059428541f5802e238a018c0030061031600180c481c7000c071405580060152054c3bd0876187c69c888d0a96192c05441f18ae2211a0f2c3bd013902c619482c1016238cc23d80f9052214720f1d1171f89027e69c86470c42190c1c3809e83c311cc05841d5861610820e9c127131e10ec4a5406780ce075421d8bca839710e482c41c9852e04f20dfc03b1f1d033618880cc837710ec4cf40bf887602fa0dbc30b1f3102ae21d80aa832f15c46928196817f086c05f41a5887609ca0cdc43b1a0a02aa0cbc5f3011308741e08f7d011206ea0c9c03b0325047621e811c82fb0a6c211417b861641ca0b0ccd516a6414c4fb415da222331a0a9c5d11ec5053e1dd806c82430414027411d877e00141b3883b06aa0bf42f890b92231041e30f8d310a9637ec50040f981a63a2c6a340e98622184a072c01317b10316624802118d100c667180211949002e018800d0f6e002a055c21b1bf5027600880d080eb0f6c3db405581c62e92022c075018900b601c832f1d71004e227801280470dbc7fa90bc8027008c8dc80128047014402682630026008c04e8055008a00b4171804f043210dc14c85e30a9616dc67f81b90846) (ReplayFast.packedGroup 6 0x17c0148c0480bf04d408b8b7f01ee30947a98c110346026c02f40f79ea6304414c80f7000e2f8c14c8b7f08fe067c613805f02da04f465d89d0829f001c82e411783022b1a024c087006900a6014803512720124610801905a63042024c007029e27445f1816312720524076854702de08540d4805f005200d408b803700c201220d4c00702c605242a3821917e9053e09a8939001e05d408c409b81362b1c0d48169029e30120d4c09b158e24e44e88015006a02dc61181f317c5026e49c8119053204f44e88bf5038a000c60f8939006e01846028be306da026c0b18027179d068e003893917ea005401a818b13a22dfc6a88be2833f001c49c819f184e11fc6128bf517c6068c4e88d5116fd068e20780b30231067e5fa81970b4224e400a8035031627445bf8bf501562f8a0ccc0070c3d060e00383a682db086c5fa414f96fe001c49c8003183e04bc5fa414b983e000c09a4119802a00d208ac11518220c7460b4115863e0c6c61141078da203ec3f740c3800e416205fc0071b7d027e0038f04806b041c0038a45006a290c05f8a3f147a030c52781151ff605b41b68a411e0a293404f80ff1491045600381151482030c527800506ce041c52280bf057628fa08ac0c30382293a061c007020e291451e80bf147e00d452183bd018605b4028800908fa28ec10d91091769030e5208107148a00d408a8a42817f046452780351486041c52280bf001e0c440a582b2817f046452780c3141626940288a3d038602fc51d4119819e3fec01a8a430306046201ac035029e3e3c51f4035800e00d44d28a3d00a200ec5088a3b043232ea01ac035029e3c2c51f4191800e1852061c119147a06440cc8a430186029c7fd419983220c9c76a4191947a29340c88ffb0c260144004830b1485064625781190322060c5214191800e04640088a4d0322291c4668b4d05963b3c0a4805083230b5c5a64183947a030e245816d147e060c0838a4501863b542418315111a293a0c1c00900a106061b7817fa05205720b6c16d1ff505ce132815c82db001c08383ad1489053e0038107148a053c505836f1f990576003840c829f23340c18007147a0ca452481a1134a01446848a3b1a1a02ac7de8a4f038a07047fd4137800e3f32098c0070441049e0038d60820f000c08c40d3800e3412063c02f00a1010610c9154805b000c5fb4007818e01cc020802d000e04c40c84007800e00bc00c8c11087a2f82020c131005a0102063c131005a0602060c2f306b60e0a016c0c1018e0ca40168da101a500b608380c7061e00b2083c0c706520304069c0070032005488040c78182049c881832722b9031600b81428183015c00380c1018a00e40dd40c580ae03047fe815d018e3d2417b8d75020e0bf41dd8fd11aba0d9c00280c4818f015c0608007018e0cac0dd40c18652015c00380c10072050a060c32900ae001c0608e65028503060608173029e034c0b6800705fa0a6c211832900ae0eec09b80191826357460c416d9f1a0bda069c30b01a60acc061800109fe3e920a7c14f02e60a6c211837e82bb2f9421b8c2a829f0c2c1e7848c820f2f7c21b8c0a818b2fac21b8c3a8183030401c8107086e015c003817f06520312083c00700ae00e485d40c19ffa053c0608f8f034503060d480c11f4a351c27f841c818310dc02b800702ba041c60580c103323f4419580c4820f015c194810702fd057602b800718560ca40ae414f80ae001c0b6819f029e015c00381bb837610dc06241bba176001a0cfc0571d96067c19580c7833210dc06341a380ae001c5f28bdf01ca049c7e8801517c20cac51d4199824e305a09bc137000d05b60b6824504a60f3c0cc419f8536368419884430a0603da0cccd7507fe14220c8cb7f087a2dda0c1c019148106060c0820517c5060621b843d184505fe0a18006818f001c00c8be08083031c0208be28127024c70e414f8652050e00c812a8263005c00341278032001a07ccfa50616053a06ec01317090116243838506c5001e003804500ae00bc4918007008a00bc21e891a808b074c022800701ba0ca445040458876001c07c8045003e019c88240f98876001c06e832900b9037686884370375001e498843d000e24e2058c52b01b9001e07c8127016224c414d843b1286108c49f8329126e036c0034127926a02c409380b1061636840034127865224da07cc931016203e449d89310876250c8db800681f30ca421d8c1d2372304a072c36706da00145f540c186ce0db409840b1926210dc49e4067802e24bc0bb80170652263c4b39091001100868d6829f01ca049c0338021002e4134011895680cf00c404580c08043008403383290b3d019e01091ad0532167c0588e95028e03e2010c2e30042019a093c14502862672010c4350982091c017801b002e008400f817f02e22522010c0210012049c2068d4d029a4244471417f805e01720b8c2550876008a0b3c0030042307a0b0c36706da048a0aec019182504de00c8c02826b3d4c6084131800a30ea097c61f0ace070c1b7904d15ee3b72095ce7b148104a600c8006824b10342ea8166824730640028c1c8243005449f41199ffe2902036cac500da3062085cc1d021300644a140c5802a292203bc93f002a292a011c201047a042c03b80c50046042400b88b5034223b2084c10903dd))) (q (q (ReplayFast.packedGroup 6 0x1140e0802306da01f402f89cb001a2b0449981cd004a164472780f11df1017e047805500d62fc402281c1004600b402f8303032600a2016c08f005a024403783af1cad024604791b917ed00b6047804500aa00b203ec08f00fa2de2047c02f011e46e4324408f802e00bc00f8921005e005c03881c102e624aa038c017005e01ac48f4045808a2fca037c05500de023c038800506ce07dc03881b5208e0152038c06b00aa00340389047070a3b0a047c05500d63a1a040c1e3004501fe0c18023000a0d9c0fb406f80520154035806f139a01fc4e9818301fe008c4eb800506ce027c10189db0162275203fc01d02ae00d2037c02900d6015403e807f00de008a03fc05500d63a1c002836701dd01f6141805480df0714092812702c62f7a02ac04505320eac0228055064e412a02ac0450532108c0118029001201bc0b9805480df01ac5bd404596fa01ac601806f18260ebc76183d700520d9c5f0807d016a273c00681b5008901f60e2803f0312008a037c06b180613a403780290076058409b406f97c201ac60184e900de048c0248367158a003407789ce80df01ac60181c506da02d44e7800d158a04bc49b406b82f602f403e806f005201fc03580810012305c5f08937028605a401b8061139e00fc7de408180d601fc0bd806f005201f45f98bfb126602048d68bf8810342142c98e0f17ba058c06c89ca80d701fc037807d017a033c011806b17e62ffc088893317f22e9c1058191059634cc72a8e0f1396058c5ee406b80fa01bc05e807f02f600a400480cf0046020449b806b0231020660a8099126d01fe037807d017a107c5bc805117022df45c4803700c22ab406e80cf0222008c0e38b8280df00c401780131cba00bc0f7802f0062439420f80bd019e00bc063807d00fe2f445ed8bc106e201bc164407f819e00bc06881e703c101f600f807d019e008a03ec41f1cae04a405e801900fa0dc404f894080fb0a5c0b2801111d101960018eac80a7000c085403f958a070c5f94033800e2fca006c03301fa014c073807d02360cec07583f30176024488e807f1e26014c78a80e7006603f408d80eb07e201f419d80bb01220654032816b07e6003401e80d7012a08a4147824900c6193c0b28d0106fe07b40c3848b095e113c0838081007e1b646dd880881031b246dd87d480ff01f402980e701fa00cc03f83f307ee0cec051828d01aa09f203fc07d0c6a090c04e407d87a600cc07e811b01d5014e04d828900a618d4112809c80a7026c0af83f707e60cec137807f00a601f40288081001a03f40b5815f011e0eec1fb833b042a01fc17e809b04de0fcc029807d01420c44789836702aa02940ea81a6814b347c0ea80a481430284014407f81360fdc19d826f07e600cc07e800d00fe08b2050c1851a3e17745ee85b117c9026e08d80fd00660cec075824507a608a2040c1bd024d01de17e81d480e3060c011404780e2011c498407196ee01c48d68bde80e300a40018be517ba0024077836d014e008a037c387037d017e1b681d48093070c02490510372273c2da8169126e01bc60140498386008c10a821b183a048c7cd836707760d542f885ed0bee34342ee85610b6e07f480280a1033a057c06581dd02b245e4038803480472e1c49f80c1127e008c61d804900520ca404d4049809230340ae8c2d127e2fac00c8c1904da07cc4ec808116250126616893f024200d404d80231876467c0148beb059207fc1c38bb3037e096c1b3813f13b1008e75f8c19004600a449f8047802a009e7c0803480472e1c49f8ebf1832011c02f8c2d17d60efc024802313b2009c0f58c0c804f02bc013837280473afc60c8049170e24fc02f8c2d002a00d414c91ad181a02cc24c90f718820eac01140499d7e3064023893f00be30b400a8035077e0a6402489d903920d9c09f80b3093101265d98beb04b62e1a023cb13170e2fac03b8c41031a3afc60c8eef010227640b18047009102060018c2d0532303409e84992051011e01b821102de38740408beb170e058c41c82470aae085402380f320ad08465f58b8702c631048c08eec831b063401a8b8717d605a413389d8831b31045c38beb00c6276475f8c19000630b40c6802909762ecc108418f82c6091a03bc18f00ed093605e8008831f2c4c5c38ebf183244d4014818f004700245fe4007800e008a076c00701d9092e00382dc838f001c0e3412f800e04ba092c007024902e600380b8848f001c6914241800e41c211fc0071fb5054e0038152820b001c082423d800e3f9a11ac0071bf503be00380ee8467001c8444099800e02620f4c00703d1084e003821283d7001c0f54227800e4452111c0071db908860038efc8423001c702420f800e0ec2105c0071d9d08260038d0e840b001c2a34203800e3f92100c0071e5107e6003909483ef001c15d41f5800e178a0f9c0071d010796003883a83c7001c6b341e1800e3cba0ebc007202107560038dd083a7001c69741cf800e34c20e4c0071a9506fe00386468377001c6bd41b7800e382a0d4c0071a71068e0038d08833f001c1754185800e0bb20c0c00705dd05b600384f482b7001c27b414b800e056a09ac0071a4d045e0038d3c81ef0ef472680c88183000c04dc0191831017e0018ec080030c2c79e81b71f1e075400082b3030a0302014c14b16fe) (ReplayFast.packedGroup 6 0x223476b82bd029a000200cc033004e006401b80430051009e00c80270056006401a89cb02c60ca40438bfa806b3bac11b402b800a00ac10d803c8057006419480050332152c2db82350372070c020802b004d00ce001800517ca2fdc00c802502ce0ca40058c2b0436012c0194005800600145f28bf7161a006410c8167065230ac0158033848e00d40b18eeb13a500160028033007e00740278b03061600647b78100807f00cc00284e917ba2c1400c803f078201540c789ca80ab000c0ed800f062246944998e5907b605445d3884c806700140198bf117ba2c1401f83c10332068c12381e3039215d46b8816306de038407d816c80670014019800100322f7c58183c1041e06a40f18bed00aa008a019c0050066013c5818329007e2c440cc804b0a9600d411a8eeb137100ce002801d832e06a2002c00b003a01a4014805d17e22f7400c832917f6001401181e306da0eec11f82fb0066272a002cbdd003200141b381c9037e088c1dd838704b10176005801d00d200a402e806117be03940ae807f00db40a400040618432073c01180050a320d9c123815f02c643b4226807713990176005801d00d22c1c440887f02ba08341b3836d00c100760348029019e008c0418001003a017407c406985c6013c034807900da2f7203cc24d01860002034c3bf00d201b60f9801880d32f7c07281c880cb018c71f4047808e2f9a01bc029077e0ef401e804e8067099c01a402d85fa3dbc01a4019800200cc756802d1d0e05746a681990b6e068c686856f0032089c032800b015600dc0448eae80cb0004016803300fe3a1a030c0050045017601c8128805b00047558001005a00a402e801d8002007400c803500720184474405da34a070c00e8019006a00e445890511f4a086c73983d9001500b6000802d0067000c823402d85c6000401680190186013c4588169006e089c49a402d80020b8c755802d0016030c032402d877a02ac2d18d1d1a9a044c802400180ba2f840d18d0d006601a402e8be116fa000403680ab043200b2034c00100da01745f0818f16f9017671c8069045e095c000c0011c7201e4000802f02e2017203cc22f0003000c0008069234a00a2034c069028101b61e589ce8003304c00083bd077e00b2034c22f002e015c0364067801a013a032c025009d017e0338bd8807f086c10f8b0480070194001803f17c2000c0d8403f80d20194001803f00be46e403c8b7d17863b4c5e04079800646e4032805f00f230740cd89ce80f3019402f91b9000601e44fe8ed313f501e60b1807583d2066201fc065000639d403291b9000600fc49b806d82e2260a01fc05f00060a7400b80c5001602cc01f40658506007c82780652372002c14e8019033234a42a5801d038602ac01a88b1016623a201fc03f1a5101ae0038b7880bf000c0e8404983ce0122029c36f026d01064eb800d159900de01b88b0807b00940054037801a23a2005c0531716042c0058c310082250c00a8035006e2fba005cc0f171630c4035804100520c0c01e8c1d0016017c58b403d80820494014400b808200a401e8c1d001641d403a80b7187901ae03589dc8083042402089dd183a01b46078b8b00160572036c08b00e901060208c0f00d701e4085404180c606ba005cc1d1802010401483030015010660e8c01007a2fbc0b1806b162e0104123406b815a01d201bc07d00c627740b1801115a601b401b8c391c660e1c035802304723bda035c02900f601aa01bc94313ba058c0a4820501da08540b78f7b052200da036c94300222b4c03189dd069e2c5c25c83db00da03d461c8151029220dc081884880fb00a404681f3162d01e60018c3102fe000c618836f15a6062c03a4037806e024a010c329004101d60d780c702ed01be119800680db00648d68c1c80d70024600405f83ae176c6898e07036d016e19480e280ab11f405c40498386074a022c1f3009d010e100815c8017002468e8ff1033d00060008c03010200046018bf317c2002c7d980430776011400283670391011660d8fb30776069460e400b97c200046018bf316fa122c014800b00922c24022821901523072021cb7d0916015402d8043008a00a460e83bd17e60d3c5f0821b0092076c03a4049801a012456240558016016c608400b97e62f8460b848b00162b1401f836f0092404c584400b85c62f845f9834f001a2c241df8219023a0b440ed83db00162902022c0011806011458480550846001414d8367005224dc1df8f1b03ca17c42f682fd1a1a1774689805f062a060202ac0011806008c1b680550052079417e80011806008c02a8029077e0db478d85f10bba060418a85ed1a26343449b805f9f8e305403c8be080ab036c095400186222df4000806d1826469402f8028805b2c240228c1c80030004035841f161201546094001982e04fc1b38c1d0002304c8d28fe90051000660e8c17000200a45f080631482045453f81ab183600b4584406d9e7a008c5be83111f322b140e6813f06ce01a460d8221182a46e4066405f80be0154584800d008a01b41de8c1c80bf2df4188813f052e03a40678147183a11345f9803f02be09045f04055a34a00a40078104805b106c1ce89371c2a050a012c08f00aa008c016802500d6060c7434055811e01540be806e80ab023c7558025805a023c035805517e2)) (q (ReplayFast.packedGroup 5 0xc00481990b2e001c109800b025a043409a400b8002000c0028009042604ec0d98208800f000c00080750011001600180070011000e00280018002005400740018006002400682830002014400580310022184c0998b810052023417e806b009e075c1df82190bbe17740f885b0801f004c0078e5d1709003e00180090026002c0068283000201440318329019e0cdc71f8151009e003c5c089c7155a00a45c581f50aea0762007c00300120a0c000832900a20cdc005800d00c638fc02780cf0a160f6c1648387000e017c02d909703b6351409c884c801b003c004800b001a00c400980070506000402b80210652043c694400f8012002c006803100260a0c000829f02e201bc02f8071009d0036007800c802b0a0c00091ad00150036001800b001a2e2c141800100a22e04014888d062a0194022400d80062e04141800100a23e0401480250089002e026800300162dec5c08051001a005401480271c5d0056001800917022bb41df81e30046047400e8b8a801b002c0068029001f01447c08e2e801b000c004800b004a2e2c10d8b8116f60ef40f18023001a03dc06483670bbe07e469285f30c9642cc007906e801b000c004800b004a2e2c10d8b8116f6034c0a5815f05fa0c0c4e3800d1232021406e823d04562e0a005c00b00061922005ce43001601440138097002a007c0398000802b00241718007002a0864027821b002e0094497401580120b8c00a806f009d00560048283000200540bc8e5c802b002400380510376005c0ee81e703be24b2007ced7077a12dc0ad400984c6003c00a8005002e006400d8009000a00bc459894b04d6255a00dc01b045e001200dc0190036009c0078014804f06a42f980390656419416580bf05fa0bd485e400f800a003c0a281990b26009c824823a804f00140188216801f003c00c8005005e005c117894f129612ec4ab400f800a002c04580050062283409890f280130024000801f00090026004800f02ea006e00281fb00360012004c027000a00240988c428013001400c80270012053c16580590015009e01382170009009e00c81a1000a00bc1038005002e009c4a5401980060062004c00300120066015894c801300140178207002a002400c9153000900ae00b80048033006400281a1042d00660ae836f049601b2004c005001231bc1188049022e2b5c10e80668013006462880092226000456c81cb00cd0066002811f2226000400d800915aa062c5284015835a0012005c01f0001001600280010032413a002c01900660014012800b004e00a401d829b01ae3e3c5ef805301be011c4988015005a054a013c1a90be6) (ReplayFast.packedGroup 0 0x1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25433 : (runProg 6 (evenMask 217) (s25433,get4 s25433 0) p25433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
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
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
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
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h73 h75 h82 h83 h85 h89 h111 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s25433 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4674,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1440 96),Z7013,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z7587 u83 83) u89 89),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3721⟩,⟨⟨Z353,(R Z6299 u83 83),Z353,Z353⟩,⟨(R u32 Z1630 32),Z7146,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2927 113),(R Z7691 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4012⟩,⟨⟨Z705,(R (R Z6780 u68 68) u83 83),Z705,Z705⟩,⟨Z1929,(R Z7410 u82 82),Z1929,Z1929⟩,Z3141,Z4234⟩,⟨⟨Z1184,(R Z6854 u68 68),Z1184,Z1184⟩,⟨(R (R Z2184 u108 108) u110 110),(R (R Z7494 u82 82) u83 83),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,Z3463,Z4434⟩⟩,⟨⟨⟨(R u3 Z147 3),Z4732,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨Z1490,Z7080,Z1490,Z1490⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7606 u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3793⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6557,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1723,(R Z7191 u89 89),Z1723,Z1723⟩,⟨Z2985,(R Z7712 u89 89),Z2985,Z2985⟩,Z4078⟩,⟨⟨(R u111 Z766 111),(R (R Z6797 u68 68) u82 82),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R Z1999 u47 47),(R Z7427 u85 85),(R Z1999 u47 47),(R Z1999 u47 47)⟩,Z3222,Z4274⟩,⟨⟨(R u96 Z1235 96),(R Z6883 u68 68),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u111 (R u75 Z2233 75) 111),(R (R Z7513 u82 82) u89 89),(R u111 (R u75 Z2233 75) 111),(R u111 (R u75 Z2233 75) 111)⟩,Z3522,Z4490⟩⟩,⟨⟨⟨Z262,Z5163,Z262,Z262⟩,⟨(R u32 Z1535 32),(R Z7098 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u118 Z2775 118),(R Z7631 u83 83),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3860⟩,⟨⟨(R u75 Z557 75),(R Z6728 u68 68),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1796,(R (R Z7216 u83 83) u89 89),Z1796,Z1796⟩,⟨Z3028,Z7769,Z3028,Z3028⟩,Z4138⟩,⟨⟨Z990,(R (R Z6816 u68 68) u83 83),Z990,Z990⟩,⟨(R u48 Z2038 48),Z7445,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u48 (R u32 Z3283 32) 48),Z4322⟩,⟨⟨Z1312,Z6939,Z1312,Z1312⟩,⟨Z2314,(R Z7537 u82 82),Z2314,Z2314⟩,Z3613,Z4554⟩⟩,⟨⟨⟨Z296,Z5651,Z296,Z296⟩,⟨(R u32 Z1577 32),(R Z7116 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7656 u85 85),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3882⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6746 u68 68),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z7242 u89 89),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7801,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,Z4186⟩,⟨⟨Z1100,(R (R Z6833 u68 68) u89 89),Z1100,Z1100⟩,⟨(R Z2133 u73 73),Z7471,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3412,Z4382⟩,⟨⟨Z1364,(R Z6973 u85 85),Z1364,Z1364⟩,⟨(R u48 Z2351 48),(R (R Z7569 u83 83) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3668,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1450 96),Z7021,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2469 48),(R Z7591 u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3758⟩,⟨⟨Z382,(R (R Z6359 u82 82) u89 89),Z382,Z382⟩,⟨(R u96 Z1643 96),Z7154,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2942 u89 89),(R Z7698 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4024⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z6784 u68 68),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R Z1950 u54 54),(R Z7414 u83 83),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R Z3155 u117 117),Z4248⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z6859 u68 68),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2203,(R (R Z7499 u82 82) u83 83),Z2203,Z2203⟩,Z3488,Z4444⟩⟩,⟨⟨⟨Z158,Z4943,Z158,Z158⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7084 u82 82) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2674,(R Z7612 u83 83),Z2674,Z2674⟩,Z3821⟩,⟨⟨Z498,Z6641,Z498,Z498⟩,⟨Z1749,Z7200,Z1749,Z1749⟩,⟨(R Z2994 u114 114),(R Z7722 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4086⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6802 u68 68) u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2015,(R Z7432 u85 85),Z2015,Z2015⟩,(R Z3236 u47 47),Z4282⟩,⟨⟨(R u96 Z1242 96),(R Z6890 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2247 48),(R (R Z7521 u82 82) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3528,Z4514⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5322,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1549 96),(R Z7103 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z7636 u85 85) u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3869⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z6733 u68 68),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7220 u83 83),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z3035,Z7778,Z3035,Z3035⟩,Z4152⟩,⟨⟨Z1005,(R (R Z6820 u68 68) u85 85),Z1005,Z1005⟩,⟨(R u48 Z2045 48),Z7451,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3326,Z4334⟩,⟨⟨Z1322,(R (R Z6959 u83 83) u85 85),Z1322,Z1322⟩,⟨(R u111 Z2332 111),(R Z7544 u82 82),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3617,Z4564⟩⟩,⟨⟨⟨Z309,(R (R Z5979 u68 68) u83 83),Z309,Z309⟩,⟨(R u32 Z1581 32),(R Z7121 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2840,(R Z7660 u85 85),Z2840,Z2840⟩,Z3886⟩,⟨⟨(R Z665 u73 73),(R (R Z6751 u68 68) u83 83),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R Z1892 u33 33),Z7269,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z3105,Z7814,Z3105,Z3105⟩,Z4202⟩,⟨⟨(R u118 Z1137 118),(R Z6839 u68 68),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2138,Z7477,Z2138,Z2138⟩,Z3433,Z4394⟩,⟨⟨(R u75 Z1396 75),(R Z6985 u89 89),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2361 48),(R (R Z7574 u83 83) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3682,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4702,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1457 96),(R Z7069 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2519 113),(R Z7597 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3762⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),(R Z6425 u83 83),(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,⟨(R u96 Z1649 96),Z7167,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2962,(R Z7703 u89 89),Z2962,Z2962⟩,Z4046⟩,⟨⟨(R (R Z747 u11 11) u47 47),(R Z6789 u68 68),(R (R Z747 u11 11) u47 47),(R (R Z747 u11 11) u47 47)⟩,⟨(R u118 Z1969 118),(R Z7419 u83 83),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R Z3179 u54 54),Z4258⟩,⟨⟨(R u32 Z1206 32),(R Z6863 u68 68),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2214 u11 11) u47 47),(R (R Z7503 u82 82) u85 85),(R (R Z2214 u11 11) u47 47),(R (R Z2214 u11 11) u47 47)⟩,Z3495,Z4454⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4951,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1520 32),(R Z7089 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7617 u83 83),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3831⟩,⟨⟨Z504,(R (R Z6718 u68 68) u83 83),Z504,Z504⟩,⟨(R Z1762 u114 114),(R Z7205 u82 82),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z3005,Z7735,Z3005,Z3005⟩,Z4102⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z6806 u68 68) u83 83) u85 85),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2019,(R Z7436 u89 89),Z2019,Z2019⟩,(R u111 Z3251 111),Z4294⟩,⟨⟨Z1250,Z6897,Z1250,Z1250⟩,⟨(R u48 Z2254 48),(R Z7525 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3557,Z4526⟩⟩,⟨⟨⟨Z288,Z5385,Z288,Z288⟩,⟨(R u96 Z1559 96),(R (R Z7107 u85 85) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2795,(R (R Z7641 u85 85) u89 89),Z2795,Z2795⟩,Z3873⟩,⟨⟨Z591,(R (R Z6737 u68 68) u89 89),Z591,Z591⟩,⟨Z1822,(R Z7225 u83 83),Z1822,Z1822⟩,⟨(R Z3049 u115 115),Z7784,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4160⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R Z6825 u68 68) u85 85),(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨Z2084,Z7455,Z2084,Z2084⟩,Z3335,Z4344⟩,⟨⟨Z1333,(R Z6963 u83 83),Z1333,Z1333⟩,⟨(R u111 Z2336 111),(R Z7550 u82 82),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3632,Z4578⟩⟩,⟨⟨⟨(R u3 Z319 3),(R Z6115 u82 82),(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1601 96),Z7133,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2866 u54 54),(R Z7666 u85 85),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3982⟩,⟨⟨(R Z670 u73 73),(R Z6755 u68 68),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1899,(R (R Z7400 u82 82) u89 89),Z1899,Z1899⟩,⟨Z3121,Z7827,Z3121,Z3121⟩,Z4214⟩,⟨⟨Z1149,(R Z6845 u68 68),Z1149,Z1149⟩,⟨Z2146,Z7486,Z2146,Z2146⟩,Z3446,Z4410⟩,⟨⟨(R u32 Z1414 32),Z7001,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z7578 u83 83) u89 89),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3701,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4718,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1483,Z7073,Z1483,Z1483⟩,⟨Z2646,(R Z7602 u83 83),Z2646,Z2646⟩,Z3769⟩,⟨⟨Z472,(R Z6525 u89 89),Z472,Z472⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7172,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7708 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4060⟩,⟨⟨(R u75 Z762 75),(R (R (R Z6793 u68 68) u82 82) u83 83),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1989,(R (R Z7423 u85 85) u89 89),Z1989,Z1989⟩,(R u118 Z3189 118),Z4266⟩,⟨⟨(R u32 Z1219 32),(R Z6870 u68 68),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2229,(R (R Z7508 u82 82) u85 85),Z2229,Z2229⟩,Z3510,Z4468⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5116,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1530 32),(R Z7094 u82 82),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u49 Z2698 49),(R Z7622 u83 83),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3849⟩,⟨⟨(R Z510 u73 73),(R Z6722 u68 68),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u3 Z1772 3),(R Z7209 u82 82),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7746,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4126⟩,⟨⟨(R u3 Z944 3),(R (R Z6810 u68 68) u83 83),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u111 Z2023 111),(R Z7441 u89 89),(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u111 Z3256 111),Z4310⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6933 u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2261 48),(R Z7532 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3566,Z4538⟩⟩,⟨⟨⟨Z292,Z5603,Z292,Z292⟩,⟨(R u32 Z1573 32),(R Z7111 u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2807,(R Z7648 u85 85),Z2807,Z2807⟩,Z3877⟩,⟨⟨Z621,(R Z6741 u68 68),Z621,Z621⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7236 u85 85),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z3074,Z7793,Z3074,Z3074⟩,Z4168⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z6829 u68 68) u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2110,Z7460,Z2110,Z2110⟩,Z3392,Z4366⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R Z6968 u83 83),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2341,(R Z7563 u82 82),Z2341,Z2341⟩,Z3649,Z4596⟩⟩,⟨⟨⟨(R Z348 u67 67),Z6193,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1605 96),Z7142,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u118 Z2879 118),(R Z7684 u85 85),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3994⟩,⟨⟨Z695,(R Z6761 u68 68),Z695,Z695⟩,⟨(R Z1922 u117 117),(R Z7404 u82 82),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3132,Z7849,Z3132,Z3132⟩,Z4222⟩,⟨⟨Z1161,(R Z6849 u68 68),Z1161,Z1161⟩,⟨Z2171,(R (R (R Z7490 u82 82) u83 83) u89 89),Z2171,Z2171⟩,Z3452,Z4424⟩,⟨⟨(R u32 Z1425 32),Z7006,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R (R Z7582 u83 83) u89 89),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3708,Z4662⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4678,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1444 96),Z7014,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z7588 u83 83),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3735⟩,⟨⟨Z377,Z6313,Z377,Z377⟩,⟨(R u32 Z1631 32),Z7148,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2930 113),(R Z7693 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4014⟩,⟨⟨(R Z718 u80 80),(R (R Z6781 u68 68) u85 85),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1931,(R (R Z7411 u83 83) u85 85),Z1931,Z1931⟩,Z3143,Z4238⟩,⟨⟨Z1194,(R Z6855 u68 68),Z1194,Z1194⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z7495 u82 82) u83 83),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3464,Z4436⟩⟩,⟨⟨⟨(R u3 Z149 3),Z4768,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1502,Z7081,Z1502,Z1502⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7608 u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3794⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6561,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7192,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2988,(R Z7714 u89 89),Z2988,Z2988⟩,Z4080⟩,⟨⟨(R u111 (R u75 Z768 75) 111),(R (R Z6798 u68 68) u82 82),(R u111 (R u75 Z768 75) 111),(R u111 (R u75 Z768 75) 111)⟩,⟨(R Z2001 u47 47),(R Z7428 u85 85),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3233,Z4276⟩,⟨⟨(R u96 Z1236 96),Z6886,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u111 (R u75 Z2234 75) 111),(R (R Z7514 u82 82) u89 89),(R u111 (R u75 Z2234 75) 111),(R u111 (R u75 Z2234 75) 111)⟩,Z3524,Z4496⟩⟩,⟨⟨⟨Z263,Z5176,Z263,Z263⟩,⟨(R u96 Z1546 96),(R Z7099 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u118 Z2776 118),(R (R Z7633 u85 85) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3861⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z6729 u68 68),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R Z1812 u115 115),(R Z7217 u83 83),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z3029,Z7770,Z3029,Z3029⟩,Z4142⟩,⟨⟨Z992,(R (R Z6817 u68 68) u83 83),Z992,Z992⟩,⟨(R u48 Z2039 48),Z7446,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u48 (R u32 Z3284 32) 48),Z4326⟩,⟨⟨Z1315,Z6944,Z1315,Z1315⟩,⟨Z2315,(R Z7538 u82 82),Z2315,Z2315⟩,Z3614,Z4556⟩⟩,⟨⟨⟨Z298,Z5800,Z298,Z298⟩,⟨(R u32 Z1578 32),(R Z7117 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7657 u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3883⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6747 u68 68),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1871,Z7257,Z1871,Z1871⟩,⟨(R (R Z3101 u108 108) u128 128),Z7802,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4190⟩,⟨⟨Z1101,(R (R Z6836 u68 68) u89 89),Z1101,Z1101⟩,⟨(R Z2134 u73 73),Z7472,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3417,Z4384⟩,⟨⟨Z1371,(R Z6981 u85 85),Z1371,Z1371⟩,⟨(R u48 Z2352 48),(R (R Z7570 u83 83) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3670,Z4618⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4690,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u96 Z1451 96),(R Z7040 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R Z7593 u83 83),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3759⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R Z6393 u82 82),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨(R u96 Z1644 96),Z7157,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2946,(R Z7699 u89 89),Z2946,Z2946⟩,Z4030⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z6785 u68 68),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u118 Z1956 118),(R Z7415 u83 83),(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R Z3156 u117 117),Z4250⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z6860 u68 68),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R Z2210 u47 47),(R (R Z7500 u82 82) u83 83),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3489,Z4446⟩⟩,⟨⟨⟨Z159,Z4944,Z159,Z159⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7086 u82 82),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7614 u83 83),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3823⟩,⟨⟨Z500,(R Z6713 u68 68),Z500,Z500⟩,⟨Z1756,Z7201,Z1756,Z1756⟩,⟨(R Z2996 u114 114),(R Z7728 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4090⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6803 u68 68) u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2016,(R Z7433 u85 85),Z2016,Z2016⟩,Z3248,Z4286⟩,⟨⟨(R u96 Z1244 96),Z6892,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2248 48),(R Z7522 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3540,Z4516⟩⟩,⟨⟨⟨Z283,Z5326,Z283,Z283⟩,⟨(R u96 Z1556 96),(R Z7104 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z7637 u85 85) u89 89),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3870⟩,⟨⟨Z565,(R (R Z6734 u68 68) u82 82),Z565,Z565⟩,⟨Z1818,(R Z7221 u83 83),Z1818,Z1818⟩,⟨Z3044,Z7780,Z3044,Z3044⟩,Z4154⟩,⟨⟨Z1014,(R (R Z6821 u68 68) u85 85),Z1014,Z1014⟩,⟨(R u48 Z2048 48),Z7452,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3328,Z4336⟩,⟨⟨Z1325,(R (R Z6960 u83 83) u89 89),Z1325,Z1325⟩,⟨(R u111 Z2333 111),(R Z7545 u82 82),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3618,Z4566⟩⟩,⟨⟨⟨Z310,(R (R Z5981 u68 68) u85 85),Z310,Z310⟩,⟨(R u32 Z1582 32),(R Z7124 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2862 u54 54),(R Z7663 u85 85),(R Z2862 u54 54),(R Z2862 u54 54)⟩,Z3974⟩,⟨⟨(R Z666 u73 73),(R (R Z6752 u68 68) u85 85),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7280,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z3108,Z7815,Z3108,Z3108⟩,Z4206⟩,⟨⟨(R u118 Z1141 118),(R Z6840 u68 68),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2141,Z7478,Z2141,Z2141⟩,Z3434,Z4398⟩,⟨⟨(R u75 Z1405 75),(R Z6990 u89 89),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2362 48),(R (R Z7575 u83 83) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3684,Z4638⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4706,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u96 Z1458 96),(R Z7070 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R Z7598 u83 83),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,Z3763⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),(R Z6433 u83 83),(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,⟨(R u96 Z1652 96),Z7168,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2965,(R Z7704 u89 89),Z2965,Z2965⟩,Z4050⟩,⟨⟨(R Z748 u47 47),(R Z6790 u68 68),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7420 u83 83),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3181,Z4260⟩,⟨⟨(R u32 Z1212 32),(R Z6866 u68 68),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u111 Z2226 111),(R (R Z7504 u82 82) u85 85),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3496,Z4458⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5014,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1521 32),(R Z7091 u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u49 Z2692 49),(R Z7619 u83 83),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3842⟩,⟨⟨(R Z506 u73 73),(R (R Z6719 u68 68) u85 85),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R Z1763 u114 114),(R Z7206 u82 82),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z3006,Z7737,Z3006,Z3006⟩,Z4106⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z6807 u68 68) u83 83) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u111 Z2020 111),(R Z7437 u89 89),(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z3252,Z4298⟩,⟨⟨Z1255,Z6899,Z1255,Z1255⟩,⟨(R u48 Z2255 48),(R Z7527 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3559,Z4530⟩⟩,⟨⟨⟨Z289,Z5398,Z289,Z289⟩,⟨(R u96 Z1560 96),(R Z7108 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2796,(R (R Z7642 u85 85) u89 89),Z2796,Z2796⟩,Z3874⟩,⟨⟨(R u75 Z594 75),(R Z6738 u68 68),(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1828,(R Z7226 u83 83),Z1828,Z1828⟩,⟨(R Z3051 u115 115),Z7786,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4162⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R Z6826 u68 68) u85 85),(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7457,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3337,Z4346⟩,⟨⟨Z1349,(R Z6964 u83 83),Z1349,Z1349⟩,⟨(R u111 Z2337 111),(R Z7551 u82 82),(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3637,Z4582⟩⟩,⟨⟨⟨Z320,(R Z6127 u89 89),Z320,Z320⟩,⟨(R u96 Z1602 96),Z7136,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u118 Z2867 118),(R Z7669 u85 85),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3986⟩,⟨⟨Z671,(R Z6756 u68 68),Z671,Z671⟩,⟨(R Z1918 u117 117),(R Z7401 u82 82),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z3126 u57 57),Z7828,(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4216⟩,⟨⟨Z1154,(R Z6846 u68 68),Z1154,Z1154⟩,⟨Z2156,Z7487,Z2156,Z2156⟩,Z3447,Z4414⟩,⟨⟨(R u32 Z1418 32),Z7002,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R Z7579 u83 83) u89 89),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3703,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4722,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1484,Z7074,Z1484,Z1484⟩,⟨Z2647,(R Z7603 u83 83),Z2647,Z2647⟩,Z3771⟩,⟨⟨Z475,Z6533,Z475,Z475⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7188 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2973,(R Z7709 u89 89),Z2973,Z2973⟩,Z4066⟩,⟨⟨(R u111 (R u75 Z763 75) 111),(R (R (R Z6794 u68 68) u82 82) u85 85),(R u111 (R u75 Z763 75) 111),(R u111 (R u75 Z763 75) 111)⟩,⟨Z1990,(R Z7424 u85 85),Z1990,Z1990⟩,(R u118 Z3202 118),Z4268⟩,⟨⟨(R u32 Z1221 32),(R Z6871 u68 68),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u75 Z2230 75),(R (R Z7510 u82 82) u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3512,Z4470⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5122,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1531 32),(R (R Z7095 u83 83) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u49 Z2699 49),(R Z7627 u83 83),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3852⟩,⟨⟨(R u75 Z544 75),(R Z6723 u68 68),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u3 Z1774 3),(R Z7211 u82 82),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7747,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4128⟩,⟨⟨(R u3 Z953 3),(R (R Z6811 u68 68) u83 83),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R Z2026 u104 104),(R Z7442 u89 89),(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u111 Z3257 111),Z4312⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6934 u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2295,(R Z7533 u82 82),Z2295,Z2295⟩,Z3589,Z4542⟩⟩,⟨⟨⟨Z293,Z5609,Z293,Z293⟩,⟨(R u32 Z1574 32),(R Z7112 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2813 u51 51),(R Z7651 u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3878⟩,⟨⟨Z622,(R Z6742 u68 68),Z622,Z622⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z7237 u85 85),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z3075,Z7794,Z3075,Z3075⟩,Z4170⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z6830 u68 68) u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2115,Z7466,Z2115,Z2115⟩,Z3394,Z4370⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R Z6969 u83 83),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R Z2346 u110 110),(R Z7564 u82 82),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3661,Z4598⟩⟩,⟨⟨⟨(R Z349 u67 67),Z6205,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1606 96),Z7143,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7686 u85 85),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩,Z3998⟩,⟨⟨Z697,(R Z6762 u68 68),Z697,Z697⟩,⟨(R Z1923 u117 117),(R Z7407 u82 82),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3134,Z4226⟩,⟨⟨Z1164,(R Z6850 u68 68),Z1164,Z1164⟩,⟨Z2172,(R (R Z7491 u82 82) u83 83),Z2172,Z2172⟩,Z3456,Z4426⟩,⟨⟨(R u32 Z1426 32),Z7007,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R Z7584 u83 83) u89 89),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3710,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4682,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1445 96),Z7015,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u111 Z2453 111),(R Z7589 u83 83),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3737⟩,⟨⟨Z378,(R (R Z6349 u82 82) u83 83),Z378,Z378⟩,⟨(R u32 Z1639 32),Z7150,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2933 113),(R Z7696 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4018⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z6782 u68 68) u89 89),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1945 u54 54),(R (R Z7412 u83 83) u89 89),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R Z3152 u117 117),Z4242⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6856 u68 68),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R Z7497 u82 82) u83 83),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3465,Z4438⟩⟩,⟨⟨⟨(R u3 Z150 3),Z4911,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1508,(R (R Z7082 u82 82) u83 83),Z1508,Z1508⟩,⟨Z2671,(R Z7609 u83 83),Z2671,Z2671⟩,Z3799⟩,⟨⟨Z496,Z6569,Z496,Z496⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7195,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2991,(R Z7717 u89 89),Z2991,Z2991⟩,Z4082⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6799 u68 68) u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z2002 u47 47),(R Z7430 u85 85),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R Z3234 u47 47),Z4278⟩,⟨⟨(R u96 Z1238 96),(R Z6888 u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u75 Z2235 75),(R (R Z7515 u82 82) u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3525,Z4506⟩⟩,⟨⟨⟨Z267,Z5236,Z267,Z267⟩,⟨(R u96 Z1547 96),(R Z7100 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u118 Z2780 118),(R (R Z7634 u85 85) u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3866⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z6730 u68 68),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7218 u83 83),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z3031,Z7774,Z3031,Z3031⟩,Z4146⟩,⟨⟨Z993,(R (R (R Z6818 u68 68) u85 85) u89 89),Z993,Z993⟩,⟨(R u48 Z2041 48),Z7447,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3318,Z4330⟩,⟨⟨Z1316,Z6945,Z1316,Z1316⟩,⟨(R Z2318 u47 47),(R Z7539 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3615,Z4558⟩⟩,⟨⟨⟨Z300,(R (R Z5973 u68 68) u82 82),Z300,Z300⟩,⟨(R u32 Z1579 32),(R Z7119 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7658 u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3884⟩,⟨⟨Z647,(R Z6749 u68 68),Z647,Z647⟩,⟨Z1873,Z7262,Z1873,Z1873⟩,⟨(R (R Z3103 u108 108) u128 128),Z7806,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4194⟩,⟨⟨(R Z1119 u54 54),(R (R Z6837 u68 68) u89 89),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z2135 u73 73),Z7473,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3418,Z4386⟩,⟨⟨Z1373,(R Z6983 u89 89),Z1373,Z1373⟩,⟨(R u48 Z2359 48),(R (R Z7571 u83 83) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3672,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4694,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1452 96),(R Z7041 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7594 u83 83),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3760⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z6401 u83 83) u85 85),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R u96 Z1645 96),Z7159,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2958,(R Z7701 u89 89),Z2958,Z2958⟩,Z4034⟩,⟨⟨Z724,(R Z6786 u68 68),Z724,Z724⟩,⟨Z1957,(R Z7416 u83 83),Z1957,Z1957⟩,(R Z3157 u117 117),Z4254⟩,⟨⟨Z1201,(R Z6861 u68 68),Z1201,Z1201⟩,⟨(R (R Z2211 u11 11) u47 47),(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R Z2211 u11 11) u47 47),(R (R Z2211 u11 11) u47 47)⟩,Z3491,Z4450⟩⟩,⟨⟨⟨Z160,Z4945,Z160,Z160⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7087 u82 82),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7615 u83 83),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3829⟩,⟨⟨Z501,(R Z6714 u68 68),Z501,Z501⟩,⟨(R Z1759 u114 114),(R (R Z7202 u82 82) u83 83),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2997 u114 114),(R Z7729 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4094⟩,⟨⟨Z894,(R (R Z6804 u68 68) u82 82),Z894,Z894⟩,⟨(R u111 Z2017 111),(R Z7434 u89 89),(R u111 Z2017 111),(R u111 Z2017 111)⟩,(R u111 Z3249 111),Z4288⟩,⟨⟨(R u96 Z1245 96),Z6893,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2249 48),(R Z7523 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3553,Z4518⟩⟩,⟨⟨⟨Z284,Z5368,Z284,Z284⟩,⟨(R u96 Z1557 96),(R Z7105 u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7639 u85 85) u89 89),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3871⟩,⟨⟨(R Z588 u11 11),(R (R Z6735 u68 68) u83 83),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1820,(R Z7223 u83 83),Z1820,Z1820⟩,⟨(R Z3046 u115 115),Z7781,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4156⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R Z6822 u68 68) u85 85),(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨(R u48 Z2050 48),Z7453,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3331,Z4338⟩,⟨⟨Z1327,(R Z6961 u83 83),Z1327,Z1327⟩,⟨(R u111 Z2334 111),(R Z7548 u82 82),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3619,Z4570⟩⟩,⟨⟨⟨(R u3 Z317 3),(R (R Z5983 u68 68) u85 85),(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u96 Z1599 96),Z7128,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2864 u54 54),(R Z7664 u85 85),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3976⟩,⟨⟨(R Z667 u73 73),(R (R Z6753 u68 68) u89 89),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7398 u82 82) u83 83),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z3109,Z7817,Z3109,Z3109⟩,Z4210⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6842 u68 68),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2144,Z7484,Z2144,Z2144⟩,Z3437,Z4402⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z6991 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2363 48),(R (R Z7576 u83 83) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3697,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4710,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1466,(R Z7071 u89 89),Z1466,Z1466⟩,⟨Z2628,(R Z7599 u83 83),Z2628,Z2628⟩,Z3765⟩,⟨⟨Z459,(R Z6497 u89 89),Z459,Z459⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7169,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7705 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4054⟩,⟨⟨(R (R Z749 u11 11) u47 47),(R Z6791 u68 68),(R (R Z749 u11 11) u47 47),(R (R Z749 u11 11) u47 47)⟩,⟨Z1977,(R Z7421 u83 83),Z1977,Z1977⟩,(R Z3182 u54 54),Z4262⟩,⟨⟨(R u32 Z1215 32),(R Z6867 u68 68),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u111 Z2227 111),(R (R Z7505 u82 82) u85 85),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3500,Z4462⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5060,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1522 32),(R Z7092 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u49 Z2693 49),(R Z7620 u83 83),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3847⟩,⟨⟨(R Z507 u73 73),(R (R Z6720 u68 68) u89 89),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1765,(R Z7207 u82 82),Z1765,Z1765⟩,⟨Z3009,Z7741,Z3009,Z3009⟩,Z4118⟩,⟨⟨Z941,(R (R Z6808 u68 68) u83 83),Z941,Z941⟩,⟨(R u111 Z2021 111),(R Z7438 u89 89),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u111 Z3253 111),Z4302⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z6900,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2259 48),(R Z7528 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3560,Z4534⟩⟩,⟨⟨⟨Z290,Z5416,Z290,Z290⟩,⟨(R u96 Z1561 96),(R Z7109 u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2797,(R Z7643 u85 85),Z2797,Z2797⟩,Z3875⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z6739 u68 68),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1834,(R (R Z7227 u85 85) u89 89),Z1834,Z1834⟩,⟨Z3052,Z7791,Z3052,Z3052⟩,Z4164⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R (R Z6827 u68 68) u85 85),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7458,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3339,Z4350⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R Z6965 u83 83),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2338,(R Z7553 u82 82),Z2338,Z2338⟩,Z3639,Z4584⟩⟩,⟨⟨⟨Z336,Z6159,Z336,Z336⟩,⟨(R u96 Z1603 96),Z7138,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u118 Z2870 118),(R Z7672 u85 85),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3988⟩,⟨⟨Z676,(R Z6757 u68 68),Z676,Z676⟩,⟨Z1919,(R Z7402 u82 82),Z1919,Z1919⟩,⟨(R Z3130 u57 57),Z7829,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4218⟩,⟨⟨Z1159,(R Z6847 u68 68),Z1159,Z1159⟩,⟨Z2162,Z7488,Z2162,Z2162⟩,Z3449,Z4418⟩,⟨⟨(R u32 Z1419 32),Z7003,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R (R Z7580 u83 83) u89 89),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3704,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4726,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1485,Z7075,Z1485,Z1485⟩,⟨Z2648,(R Z7604 u83 83),Z2648,Z2648⟩,Z3773⟩,⟨⟨Z478,Z6535,Z478,Z478⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7189 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2978,(R Z7710 u89 89),Z2978,Z2978⟩,Z4070⟩,⟨⟨Z764,(R (R (R Z6795 u68 68) u82 82) u89 89),Z764,Z764⟩,⟨Z1993,(R Z7425 u85 85),Z1993,Z1993⟩,(R (R Z3207 u110 110) u128 128),Z4270⟩,⟨⟨(R u96 Z1229 96),(R Z6873 u68 68),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u75 Z2231 75),(R (R Z7511 u82 82) u85 85),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3519,Z4476⟩⟩,⟨⟨⟨Z247,Z5150,Z247,Z247⟩,⟨(R u32 Z1532 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u49 Z2700 49),(R Z7629 u83 83),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3854⟩,⟨⟨(R u75 Z545 75),(R Z6724 u68 68),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u3 Z1783 3),(R Z7212 u82 82),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7753,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4130⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z6814 u68 68) u83 83),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u48 Z2032 48),(R Z7443 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4314⟩,⟨⟨Z1307,(R Z6935 u89 89),Z1307,Z1307⟩,⟨Z2312,(R Z7535 u82 82),Z2312,Z2312⟩,Z3591,Z4546⟩⟩,⟨⟨⟨Z294,Z5611,Z294,Z294⟩,⟨(R u32 Z1575 32),(R Z7114 u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2822,(R Z7652 u85 85),Z2822,Z2822⟩,Z3880⟩,⟨⟨Z628,(R Z6744 u68 68),Z628,Z628⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z7239 u89 89),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z3080,Z7796,Z3080,Z3080⟩,Z4174⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z6831 u68 68) u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2121,Z7467,Z2121,Z2121⟩,Z3395,Z4374⟩,⟨⟨Z1360,(R Z6970 u83 83),Z1360,Z1360⟩,⟨(R u48 Z2349 48),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3665,Z4602⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6221,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1607 96),Z7144,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2921 113),(R Z7688 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4006⟩,⟨⟨Z702,(R Z6763 u68 68),Z702,Z702⟩,⟨Z1924,(R Z7408 u82 82),Z1924,Z1924⟩,Z3135,Z4228⟩,⟨⟨Z1167,(R Z6852 u68 68),Z1167,Z1167⟩,⟨Z2182,(R (R Z7492 u82 82) u83 83),Z2182,Z2182⟩,Z3460,Z4430⟩,⟨⟨(R u32 Z1430 32),Z7008,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R Z7585 u83 83) u89 89),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3716,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4686,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1446 96),Z7018,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2461 48),(R Z7590 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3756⟩,⟨⟨Z379,(R (R Z6357 u82 82) u89 89),Z379,Z379⟩,⟨(R u32 Z1642 32),Z7151,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2936 113),(R Z7697 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4022⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z6783 u68 68),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R Z1948 u54 54),(R Z7413 u83 83),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z3153 u117 117),Z4246⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6857 u68 68),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2189,(R (R Z7498 u82 82) u83 83),Z2189,Z2189⟩,Z3467,Z4442⟩⟩,⟨⟨⟨(R u3 Z151 3),Z4937,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7083 u82 82) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2672,(R Z7611 u83 83),Z2672,Z2672⟩,Z3820⟩,⟨⟨Z497,Z6571,Z497,Z497⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7199,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R Z2993 u114 114),(R Z7720 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4084⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6800 u68 68) u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u111 Z2014 111),(R Z7431 u85 85),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R Z3235 u47 47),Z4280⟩,⟨⟨(R u96 Z1241 96),(R Z6889 u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2243 48),(R (R Z7516 u82 82) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3527,Z4510⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5242,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1548 96),(R Z7101 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z7635 u85 85) u89 89),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3868⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z6731 u68 68),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7219 u83 83),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z3032,Z7775,Z3032,Z3032⟩,Z4150⟩,⟨⟨Z999,(R (R Z6819 u68 68) u85 85),Z999,Z999⟩,⟨(R u48 Z2044 48),Z7450,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3322,Z4332⟩,⟨⟨Z1317,(R (R Z6946 u82 82) u83 83),Z1317,Z1317⟩,⟨(R Z2319 u47 47),(R Z7542 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3616,Z4562⟩⟩,⟨⟨⟨Z308,(R (R Z5977 u68 68) u83 83),Z308,Z308⟩,⟨(R u32 Z1580 32),(R Z7120 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7659 u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3885⟩,⟨⟨Z654,(R (R Z6750 u68 68) u82 82),Z654,Z654⟩,⟨Z1879,Z7266,Z1879,Z1879⟩,⟨(R (R Z3104 u108 108) u128 128),Z7807,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4198⟩,⟨⟨(R Z1121 u54 54),(R (R Z6838 u68 68) u89 89),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2136,Z7476,Z2136,Z2136⟩,Z3420,Z4390⟩,⟨⟨Z1375,(R Z6984 u89 89),Z1375,Z1375⟩,⟨(R u48 Z2360 48),(R (R Z7572 u83 83) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3675,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4698,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1456 96),(R Z7068 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2518 113),(R Z7596 u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3761⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z6403 u83 83) u85 85),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1648 96),Z7162,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2959,(R Z7702 u89 89),Z2959,Z2959⟩,Z4042⟩,⟨⟨(R (R Z746 u11 11) u47 47),(R Z6787 u68 68),(R (R Z746 u11 11) u47 47),(R (R Z746 u11 11) u47 47)⟩,⟨(R u118 Z1960 118),(R Z7417 u83 83),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3158,Z4256⟩,⟨⟨(R u32 Z1203 32),(R Z6862 u68 68),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2212 u11 11) u47 47),(R (R Z7502 u82 82) u85 85),(R (R Z2212 u11 11) u47 47),(R (R Z2212 u11 11) u47 47)⟩,Z3493,Z4452⟩⟩,⟨⟨⟨Z161,Z4946,Z161,Z161⟩,⟨Z1519,(R Z7088 u82 82),Z1519,Z1519⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7616 u83 83),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3830⟩,⟨⟨Z503,(R Z6716 u68 68),Z503,Z503⟩,⟨(R Z1761 u114 114),(R (R Z7203 u82 82) u85 85),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2999,(R Z7732 u89 89),Z2999,Z2999⟩,Z4096⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6805 u68 68) u82 82),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u111 Z2018 111),(R Z7435 u89 89),(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z3250,Z4290⟩,⟨⟨(R u96 Z1247 96),Z6895,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2253 48),(R Z7524 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3555,Z4522⟩⟩,⟨⟨⟨Z287,Z5383,Z287,Z287⟩,⟨(R u96 Z1558 96),(R Z7106 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2787,(R (R Z7640 u85 85) u89 89),Z2787,Z2787⟩,Z3872⟩,⟨⟨(R Z590 u11 11),(R (R Z6736 u68 68) u85 85),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1821,(R Z7224 u83 83),Z1821,Z1821⟩,⟨(R Z3047 u115 115),Z7783,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4158⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R (R Z6823 u68 68) u85 85),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2083,Z7454,Z2083,Z2083⟩,Z3333,Z4342⟩,⟨⟨Z1329,(R Z6962 u83 83),Z1329,Z1329⟩,⟨(R u111 Z2335 111),(R Z7549 u82 82),(R u111 Z2335 111),(R u111 Z2335 111)⟩,Z3620,Z4574⟩⟩,⟨⟨⟨(R u3 Z318 3),(R Z6005 u68 68),(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1600 96),Z7129,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2865,(R Z7665 u85 85),Z2865,Z2865⟩,Z3978⟩,⟨⟨(R Z669 u73 73),(R Z6754 u68 68),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7399 u82 82) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z3115,Z7822,Z3115,Z3115⟩,Z4212⟩,⟨⟨Z1148,(R Z6844 u68 68),Z1148,Z1148⟩,⟨Z2145,Z7485,Z2145,Z2145⟩,Z3445,Z4406⟩,⟨⟨Z1413,Z6992,Z1413,Z1413⟩,⟨(R u48 Z2364 48),(R (R Z7577 u83 83) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3699,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4714,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1477,Z7072,Z1477,Z1477⟩,⟨Z2645,(R Z7601 u83 83),Z2645,Z2645⟩,Z3767⟩,⟨⟨Z471,(R Z6499 u89 89),Z471,Z471⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7170,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7706 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4058⟩,⟨⟨(R u75 Z761 75),(R Z6792 u68 68),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1978,(R Z7422 u83 83),Z1978,Z1978⟩,(R Z3184 u54 54),Z4264⟩,⟨⟨(R u32 Z1216 32),(R Z6868 u68 68),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u111 (R u75 Z2228 75) 111),(R (R Z7506 u82 82) u85 85),(R u111 (R u75 Z2228 75) 111),(R u111 (R u75 Z2228 75) 111)⟩,Z3506,Z4466⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5083,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1523 32),(R Z7093 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u49 Z2694 49),(R Z7621 u83 83),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3848⟩,⟨⟨(R Z509 u73 73),(R Z6721 u68 68),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1770,(R Z7208 u82 82),Z1770,Z1770⟩,⟨Z3018,Z7742,Z3018,Z3018⟩,Z4122⟩,⟨⟨(R u3 Z942 3),(R (R Z6809 u68 68) u83 83),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z2022,(R Z7440 u89 89),Z2022,Z2022⟩,(R u111 Z3254 111),Z4306⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6904 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2260 48),(R Z7530 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3561,Z4536⟩⟩,⟨⟨⟨Z291,Z5511,Z291,Z291⟩,⟨Z1572,(R Z7110 u85 85),Z1572,Z1572⟩,⟨Z2801,(R Z7645 u85 85),Z2801,Z2801⟩,Z3876⟩,⟨⟨Z618,(R Z6740 u68 68),Z618,Z618⟩,⟨Z1847,(R Z7230 u85 85),Z1847,Z1847⟩,⟨Z3054,Z7792,Z3054,Z3054⟩,Z4166⟩,⟨⟨Z1044,(R (R Z6828 u68 68) u85 85),Z1044,Z1044⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7459,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3380,Z4358⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z6967 u83 83),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2340,(R Z7561 u82 82),Z2340,Z2340⟩,Z3641,Z4586⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z6181 u83 83),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1604 96),Z7141,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2873,(R Z7682 u85 85),Z2873,Z2873⟩,Z3990⟩,⟨⟨Z694,(R Z6758 u68 68),Z694,Z694⟩,⟨(R Z1920 u117 117),(R Z7403 u82 82),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z3131 u57 57),Z7832,(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4220⟩,⟨⟨Z1160,(R Z6848 u68 68),Z1160,Z1160⟩,⟨Z2170,(R (R (R Z7489 u82 82) u83 83) u85 85),Z2170,Z2170⟩,Z3451,Z4422⟩,⟨⟨(R u32 Z1424 32),Z7005,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R (R Z7581 u83 83) u89 89),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3706,Z4658⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4730,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1486,Z7078,Z1486,Z1486⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7605 u83 83),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3774⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6541,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1712,(R Z7190 u85 85),Z1712,Z1712⟩,⟨Z2984,(R Z7711 u89 89),Z2984,Z2984⟩,Z4076⟩,⟨⟨(R u111 Z765 111),(R (R Z6796 u68 68) u82 82),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1996,(R Z7426 u85 85),Z1996,Z1996⟩,Z3211,Z4272⟩,⟨⟨(R u96 Z1232 96),(R Z6880 u68 68),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u111 Z2232 111),(R (R Z7512 u82 82) u89 89),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3521,Z4482⟩⟩,⟨⟨⟨Z261,Z5158,Z261,Z261⟩,⟨(R u32 Z1534 32),(R Z7097 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u118 Z2774 118),(R Z7630 u83 83),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3855⟩,⟨⟨(R u75 Z548 75),(R Z6725 u68 68),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7215 u83 83) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7755,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4134⟩,⟨⟨Z989,(R (R Z6815 u68 68) u83 83),Z989,Z989⟩,⟨(R u48 Z2035 48),Z7444,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u48 (R u32 Z3280 32) 48),Z4318⟩,⟨⟨Z1309,Z6936,Z1309,Z1309⟩,⟨Z2313,(R Z7536 u82 82),Z2313,Z2313⟩,Z3595,Z4550⟩⟩,⟨⟨⟨Z295,Z5640,Z295,Z295⟩,⟨(R u32 Z1576 32),(R Z7115 u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2823,(R Z7653 u85 85),Z2823,Z2823⟩,Z3881⟩,⟨⟨Z634,(R Z6745 u68 68),Z634,Z634⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z7240 u89 89),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z3082,Z7799,Z3082,Z3082⟩,Z4178⟩,⟨⟨Z1095,(R (R Z6832 u68 68) u89 89),Z1095,Z1095⟩,⟨(R Z2131 u73 73),Z7468,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3397,Z4378⟩,⟨⟨Z1362,(R (R Z6971 u85 85) u89 89),Z1362,Z1362⟩,⟨(R u48 Z2350 48),(R (R Z7568 u83 83) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3666,Z4614⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z6297 u83 83),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1608 96),Z7145,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2924 113),(R Z7689 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4010⟩,⟨⟨Z703,(R (R Z6779 u68 68) u82 82),Z703,Z703⟩,⟨Z1925,(R Z7409 u82 82),Z1925,Z1925⟩,Z3137,Z4230⟩,⟨⟨Z1172,(R Z6853 u68 68),Z1172,Z1172⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z7493 u82 82) u83 83),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3462,Z4432⟩,⟨⟨(R u32 Z1432 32),Z7010,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R (R Z7586 u83 83) u89 89),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3719,Z4670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25433 ok25433)
