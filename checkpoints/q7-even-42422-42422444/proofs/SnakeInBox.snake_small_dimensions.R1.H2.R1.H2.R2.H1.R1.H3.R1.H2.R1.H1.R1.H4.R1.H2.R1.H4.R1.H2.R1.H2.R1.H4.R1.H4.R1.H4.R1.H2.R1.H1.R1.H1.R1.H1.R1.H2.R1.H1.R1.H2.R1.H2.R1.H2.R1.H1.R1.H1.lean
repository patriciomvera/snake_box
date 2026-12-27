import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s32401 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 128105521160357) (lf 8855274917277769089064) (lf 128105521160357) (lf 128105521160357)) (node (lf 12175328519692063694858) (lf 1157560353560641548) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 68727597867061) (lf 747680004065902612) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95117487743109) (lf 918828887084204067) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282405011) (lf 8043708253324154880046) (lf 12282405011) (lf 12282405011)) (node (lf 7852433477) (lf 2105452) (lf 7852433477) (lf 7852433477)) (node (lf 13946306041455445885018) (lf 9002749780780306956310) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1243039680132513813) (lf 1080983770423492698) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16711622837) (lf 9371909862027747311674) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 141303619682412) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 134155988795496) (lf 3326217) (lf 3326217))) (node (node (lf 1319069) (lf 9372080980121890029592) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 9150666041026793046100) (lf 1548465) (lf 1548465)) (node (lf 1908841) (lf 127552744914956) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 9003056054142271029322) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723173) (lf 9150539916047970631720) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082829) (lf 1157560353694859278) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023543) (lf 16778215444) (lf 2023543) (lf 2023543))) (node (node (lf 25839664226315) (lf 963869282075574307) (lf 25839664226315) (lf 25839664226315)) (node (lf 64324987297813) (lf 9372080992216517935150) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986667543) (lf 1157559255659610148) (lf 7986667543) (lf 7986667543)) (node (lf 114852675792889672121417788) (lf 8560199059796312801302) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118208171532435) (lf 7526974222785304559632) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124085) (lf 8043744296414825070664) (lf 4094124085) (lf 4094124085)) (node (lf 6375989279) (lf 747672307484491784) (lf 6375989279) (lf 6375989279)) (node (lf 3326231) (lf 909817289648930852) (lf 3326231) (lf 3326231))) (node (node (lf 125905424130181) (lf 8855419025868775440412) (lf 125905424130181) (lf 125905424130181)) (node (lf 178126521466949) (lf 9298276025712291807322) (lf 178126521466949) (lf 178126521466949)) (node (lf 9150666052579047833768) (lf 78072573493262) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293511))) (node (node (node (lf 110510650499207) (lf 774698303698001936) (lf 110510650499207) (lf 110510650499207)) (node (lf 4228243495) (lf 7822230229749414133804) (lf 4228243495) (lf 4228243495)) (node (lf 122609439695047) (lf 738678859641421846) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372063017957968363734) (lf 127550328700948) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 113811198828687) (lf 1144016568389681187) (lf 113811198828687) (lf 113811198828687)) (node (lf 11437260579666835849238) (lf 7896107283534492270646) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973286937) (lf 141300532297796) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099733975230) (lf 127554355527716) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 828750302635278472) (lf 9298077826646756917264) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980091061) (lf 9371900864724097204300) (lf 16980091061) (lf 16980091061)) (node (lf 1827025) (lf 108860778528776) (lf 1827025) (lf 1827025)) (node (lf 3260709) (lf 91266713419814) (lf 3260709) (lf 3260709))) (node (node (lf 96218610196615) (lf 8043618172535514284062) (lf 96218610196615) (lf 96218610196615)) (node (lf 7896134315035445444742) (lf 1157503178686709768) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314407980) (lf 134149948997646) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293523))) (node (node (node (lf 7379454317793297612932) (lf 954848888546943004) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288702993) (lf 9372080991117006307372) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 1157562553255018518) (lf 14027448525) (lf 14027448525)) (node (lf 9445854497302812360920) (lf 90170020102166) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 82209907429036952849055752) (lf 981897974504865827) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655861) (lf 9150666024534118629430) (lf 3825655861) (lf 3825655861)) (node (lf 8255168603) (lf 1157559257941311558) (lf 8255168603) (lf 8255168603)) (node (lf 3227907) (lf 884804) (lf 3227907) (lf 3227907))) (node (node (lf 10551960966121102950414) (lf 7527055291976643887128) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 17114325179) (lf 9150548944137946316878) (lf 17114325179) (lf 17114325179)) (node (lf 1990885) (lf 909801896486141960) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 1126010965704917060) (lf 3359023) (lf 3359023))) (node (node (lf 89462576903014139050622984) (lf 7379481348182792060968) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1044953874766045382) (lf 1098966828892192776) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7584194665) (lf 78072573886478) (lf 7584194665) (lf 7584194665)) (lf 3228003)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123428) (lf 7822320299542938452008) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119860459299010) (lf 10805690382) (lf 119860459299010) (lf 119860459299010)) (node (lf 1675407238955171892) (lf 82470620020756) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 112711552868493) (lf 1080958476085461027) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856851) (lf 9371873826633658515502) (lf 12550856851) (lf 12550856851)) (node (lf 102762974726248130400518164) (lf 17248993398) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204578660539) (lf 7305658333195195957270) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 47832447000599) (lf 1144034165206794330) (lf 47832447000599) (lf 47832447000599)) (node (lf 9150418326558640242840) (lf 9150666026733141884986) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832804045) (lf 1157562559563251828) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 16509747308) (lf 3408145) (lf 3408145))) (node (node (lf 319523) (lf 8855148809891132719132) (lf 319523) (lf 319523)) (node (lf 1515681) (lf 9372081013107238862932) (lf 1515681) (lf 1515681)) (node (lf 66527500509225) (lf 137448349712396) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506497) (lf 9076897090125446414440) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 11068532865973856010252) (lf 9150548923247225389096) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 990906280989769868) (lf 10805084180) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826975031351) (lf 909817289648668692) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 43433863553039) (lf 1144013269854748707) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 9371864822732938641460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441649815) (lf 1157562554194542628) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606779068) (lf 1044917584170647574) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7896026202252887867526) (lf 6420223621556246741008) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 9371909869724328706120) (lf 4094074925) (lf 4094074925)) (node (lf 17114587355) (lf 1044909887320129544) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 1125990074983940132) (lf 3522841) (lf 3522841))) (node (node (lf 810742502202318980) (lf 6420223629252828135454) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 179225630408775) (lf 9372063014101892137072) (lf 179225630408775) (lf 179225630408775)) (node (lf 7315742795) (lf 675618013994729486) (lf 7315742795) (lf 7315742795)) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 981863889644052496) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879702695) (lf 9150503889449974857772) (lf 11879702695) (lf 11879702695)) (node (lf 999913480378728590) (lf 88520752922646) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9372063017957162926262) (lf 1044943972181000212) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 927837191354318991) (lf 1117002666804314147) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639127) (lf 9371864823832450269238) (lf 12416639127) (lf 12416639127)) (node (lf 16711885015) (lf 10805411908) (lf 16711885015) (lf 16711885015)) (node (lf 1056895) (lf 137449960325156) (lf 1056895) (lf 1056895))) (node (node (lf 1286173) (lf 9372026932528314974224) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 9298140910026889052236) (lf 4228341815) (lf 4228341815)) (node (lf 1810641) (lf 134149546344456) (lf 1810641) (lf 1810641)) (node (lf 3211559) (lf 9076689888258703278118) (lf 3211559) (lf 3211559))) (node (node (lf 819750800968704134) (lf 7896107270340352737310) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1646665) (lf 10805641224) (lf 1646665) (lf 1646665)) (node (lf 7584178223) (lf 738668408778031118) (lf 7584178223) (lf 7584178223)) (lf 3391835))) (node (node (node (lf 5033271307) (lf 783713199668355102) (lf 5033271307) (lf 5033271307)) (node (lf 7583703057) (lf 7600959373956556062766) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 17248337958) (lf 14027432137) (lf 14027432137)) (node (lf 9445854496202495295672) (lf 111060741341206) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6493974569610265067656) (lf 963886874261880867) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639465) (lf 8855337977568157040698) (lf 3825639465) (lf 3825639465)) (node (lf 138003676356811) (lf 1126008769299300422) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293443) (lf 111063962566726) (lf 3293443) (lf 3293443))) (node (node (lf 122606218043535) (lf 7527109335172172431384) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 9150566958536455831630) (lf 12819226783) (lf 12819226783)) (node (lf 133056343867586) (lf 7453376393276635529224) (lf 133056343867586) (lf 133056343867586)) (node (lf 3506479) (lf 1126027458379579460) (lf 3506479) (lf 3506479))) (node (node (lf 89464347826477860678565896) (lf 8043564134837543878696) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443769480) (lf 1125988426656464904) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140753663492304) (lf 9002902898769591320590) (lf 140753663492304) (lf 140753663492304)) (lf 3178857)))) (node (node (node (node (lf 106662426886276) (lf 3309941) (lf 106662426886276) (lf 106662426886276)) (node (lf 8560118009301034107016) (lf 9371846801737359360040) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928820162635) (lf 1157516373229092878) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104664330421) (lf 11140382740) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 774704907479523460) (lf 954870335063883822) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102266796671122) (lf 8855401021365870575662) (lf 102266796671122) (lf 102266796671122)) (node (lf 16376332501) (lf 1157516374705487908) (lf 16376332501) (lf 16376332501)) (node (lf 1135045111048782010) (lf 9076545764274534137878) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1252047979033116695) (lf 1144046259834699888) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1414197357364871227) (lf 8855355999663247949896) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14832738461) (lf 6051171642093026263048) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 137455463252086) (lf 3522833) (lf 3522833))) (node (node (lf 1315075283132653602) (lf 7379481341585722294300) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 2105505) (lf 9371927891819419615318) (lf 2105505) (lf 2105505)) (node (lf 1621361843598065704) (lf 1125976880844734476) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195205))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 12684992677) (lf 9150566937645734903848) (lf 12684992677) (lf 12684992677)) (node (lf 5436465227) (lf 141302814277652) (lf 5436465227) (lf 5436465227)) (node (lf 1684415537855774774) (lf 1107975676205760532) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 43433863667727) (lf 981884780365135907) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443220149) (lf 9371909858729212428340) (lf 16443220149) (lf 16443220149)) (node (lf 999917878962077846) (lf 1157533967026012198) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8523833439) (lf 1107967979624955926) (lf 8523833439) (lf 8523833439))) (node (node (lf 13745439023113) (lf 7822203192758487072784) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 9372062992111659581512) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 675614715459846152) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 9076689887159191650340) (lf 3490077) (lf 3490077))) (node (node (lf 1026919682631049348) (lf 7895963155152276619294) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127007486189767) (lf 88520753422358) (lf 127007486189767) (lf 127007486189767)) (node (lf 68726792478797) (lf 9002686725987477143566) (lf 68726792478797) (lf 68726792478797)) (lf 3293515))) (node (node (node (lf 110512261111941) (lf 918841536568459288) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819226767) (lf 9371873825534146887724) (lf 12819226767) (lf 12819226767)) (node (lf 7583965263) (lf 1044923634303172630) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445950812216) (lf 1126008766681628692) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26939175854093) (lf 981896874993221667) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577454263) (lf 9371873831031705026614) (lf 16577454263) (lf 16577454263)) (node (lf 14564368537) (lf 141303753916484) (lf 14564368537) (lf 14564368537)) (node (lf 2105599) (lf 127554489745446) (lf 2105599) (lf 2105599))) (node (node (lf 85837127663781805736230924) (lf 7526974227183351070744) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228309023) (lf 9372026965513663807564) (lf 4228309023) (lf 4228309023)) (node (lf 2105561) (lf 738665110243147784) (lf 2105561) (lf 2105561)) (node (lf 3326247) (lf 1044926380263669798) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981531652230) (lf 8855401012569777553438) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120437257) (lf 141296371531784) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523702319) (lf 9002749776382260445198) (lf 8523702319) (lf 8523702319)) (lf 3408225))) (node (node (node (lf 42333143932939) (lf 981871586225446942) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174686383) (lf 7600977388355065577518) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 17248600134) (lf 16174948497) (lf 16174948497)) (node (lf 69827377979451) (lf 135249997512726) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252833928) (lf 1135023662652096547) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 9371864826031473524794) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967399051466) (lf 141300801044554) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3416479) (lf 135253218738246) (lf 3416479) (lf 3416479))) (node (node (lf 999903581619609742) (lf 9371864807339775852568) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1056831) (lf 9298239990318203011150) (lf 1056831) (lf 1056831)) (node (lf 134155989721252) (lf 9395404812) (lf 134155989721252) (lf 134155989721252)) (node (lf 3359031) (lf 909835983628353606) (lf 3359031) (lf 3359031))) (node (node (lf 128104447402149) (lf 9371729708147047514152) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829979623499) (lf 17248124940) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577896691) (lf 9002920913168100835342) (lf 16577896691) (lf 16577896691)) (lf 3178861)))) (node (node (node (node (lf 90169349832837) (lf 3309943) (lf 90169349832837) (lf 90169349832837)) (node (lf 1425580) (lf 7896134297435675148328) (lf 1425580) (lf 1425580)) (node (lf 59928820162629) (lf 1157536164438687758) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298276040563618382004) (lf 15570108436) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 918828892453707908) (lf 1116988373152940067) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 133053390700690) (lf 9150666020136072118318) (lf 133053390700690) (lf 133053390700690)) (node (lf 5973401623) (lf 1157536165915082788) (lf 5973401623) (lf 5973401623)) (node (lf 68727732019293) (lf 1098960780235669526) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 100615985504407) (lf 7379382255796850196496) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564859) (lf 9150512912042392404040) (lf 1564859) (lf 1564859)) (node (lf 6376087583) (lf 9076437670186895654920) (lf 6376087583) (lf 6376087583)) (node (lf 3326229) (lf 9002758795676143108132) (lf 3326229) (lf 3326229))) (node (node (lf 95119098552453) (lf 9298077833243826683932) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 9372062999808240975958) (lf 46734412161093) (lf 46734412161093)) (node (lf 9150666052579048063176) (lf 78069889138702) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342661))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460010125) (lf 9298239969427482083368) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214671) (lf 141303753916436) (lf 5302214671) (lf 5302214671)) (node (lf 135805995245751) (lf 1098969576328445972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 113809185431687) (lf 954865381221548067) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 9372026952319524274228) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 141298385125414) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 115457138711704186634616894) (lf 91270471270436) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 84628054252200188107194376) (lf 9371765723749927010320) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 9150512914241415659596) (lf 12685107357) (lf 12685107357)) (node (lf 778329) (lf 9002686722688942260232) (lf 778329) (lf 778329)) (node (lf 3522847) (lf 1098968476817391652) (lf 3522847) (lf 3522847))) (node (node (lf 1324083581899038754) (lf 7379517371482252951582) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 127008023109831) (lf 141303619682337) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930605) (lf 108861181181966) (lf 68727060930605) (lf 68727060930605)) (lf 3162451))) (node (node (node (lf 110512261243017) (lf 1080947480969109528) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719401) (lf 8855419034664868462636) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 1098966829831716886) (lf 7583965257) (lf 7583965257)) (node (lf 136905775456473) (lf 127550597431316) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 82208726765350394861289480) (lf 1144026463994478627) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 105015642742935) (lf 8855401025763917086774) (lf 105015642742935) (lf 105015642742935)) (node (lf 9150562459341049888920) (lf 1157552660871446598) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3162371) (lf 137450094542886) (lf 3162371) (lf 3162371))) (node (node (lf 990895282853224588) (lf 6715371531134182948888) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341855) (lf 8855392031758801862734) (lf 8523341855) (lf 8523341855)) (node (lf 9445732885817342951584) (lf 747672309497905160) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457321) (lf 909835981346619460) (lf 3457321) (lf 3457321))) (node (node (lf 31338833174537) (lf 9371927861033094037534) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877768) (lf 1044923633363648520) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1648386740367212590) (lf 747675610717143054) (lf 1648386740367212590) (lf 1648386740367212590)) (lf 3514795))) (node (node (node (lf 42334217707533) (lf 963862685005709347) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653521) (lf 9298077843139431333934) (lf 11879653521) (lf 11879653521)) (node (lf 22683533398) (lf 17248632906) (lf 22683533398) (lf 22683533398)) (node (lf 69827243630683) (lf 7305649325995941199894) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 46732801155093) (lf 1080981565829988387) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 9371873833230728282170) (lf 12416639129) (lf 12416639129)) (node (lf 6241869901) (lf 141302814310504) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 134153975529546) (lf 3547567) (lf 3547567))) (node (node (lf 270365) (lf 9371909843336049639448) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 9371909876321398472788) (lf 1564849) (lf 1564849)) (node (lf 16577781959) (lf 91268860657676) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 1098987168515063878) (lf 3359035) (lf 3359035))) (node (node (lf 128104447402121) (lf 8855256902879259574312) (lf 128104447402121) (lf 128104447402121)) (node (lf 58829979607051) (lf 1157536164304470028) (lf 58829979607051) (lf 58829979607051)) (node (lf 2023667) (lf 1107963581578444814) (lf 2023667) (lf 2023667)) (lf 3342701))))) (node (node (node (node (node (lf 17314365450) (lf 3309935) (lf 17314365450) (lf 17314365450)) (node (lf 128104447385737) (lf 9150422822457658785832) (lf 128104447385737) (lf 128104447385737)) (node (lf 120410416455883) (lf 88520215658510) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528305913909) (lf 82467935666196) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112709673787525) (lf 954857684640038947) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550840467) (lf 8855364992568851546158) (lf 12550840467) (lf 12550840467)) (node (lf 5704818709) (lf 16375881844) (lf 5704818709) (lf 5704818709)) (node (lf 13946297033705294348346) (lf 9076536757075279380502) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1237015) (lf 1117012562409111587) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 8855419042361449857082) (lf 12416524441) (lf 12416524441)) (node (lf 14832853197) (lf 141303753916524) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 135255500439656) (lf 3244301) (lf 3244301))) (node (node (lf 1319065) (lf 6862900449926877265948) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 9298239993616737894484) (lf 1548449) (lf 1548449)) (node (lf 66528037642313) (lf 9396125708) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408193) (lf 1098989367538319434) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 9371900844932887904296) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 1157562552718147598) (lf 121509793849485) (lf 121509793849485)) (node (lf 69827109511255) (lf 747687700647411732) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 43431850270731) (lf 981883680853491747) (lf 43431850270731) (lf 43431850270731)) (node (lf 11363464596172608667668) (lf 7822239241346715402292) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 65427317907479) (lf 1107975679092113444) (lf 65427317907479) (lf 65427317907479)) (node (lf 114852675792886373586534460) (lf 909809595349286934) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6715326495144419672198) (lf 7600770206279531741200) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094124077) (lf 8855401035659521736776) (lf 4094124077) (lf 4094124077)) (node (lf 8523603999) (lf 74771354255368) (lf 8523603999) (lf 8523603999)) (node (lf 3408153) (lf 1044925280483311652) (lf 3408153) (lf 3408153))) (node (node (lf 99517413499013) (lf 9371927859933582409756) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 9372063002007264231514) (lf 1630279) (lf 1630279)) (node (lf 9150666052578913616040) (lf 1098956382188765198) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342663))) (node (node (node (lf 92919001325703) (lf 783705503086960656) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154436111) (lf 9371765739143089799212) (lf 3154436111) (lf 3154436111)) (node (lf 113813078204559) (lf 1157515274254319638) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372063017957968363702) (lf 7248314388) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 783713206245908614) (lf 954873077803057187) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11437512784544570728486) (lf 8855337975369133785142) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8120901657) (lf 141300800766020) (lf 8120901657) (lf 8120901657)) (node (lf 1153061709118423230) (lf 11006738468) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 972878685320454294) (lf 9371864802941729341456) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12684992669) (lf 8855401037858544992332) (lf 12684992669) (lf 12684992669)) (node (lf 2105567) (lf 111059801817096) (lf 2105567) (lf 2105567)) (node (lf 3309861) (lf 1098969576328691750) (lf 3309861) (lf 3309861))) (node (node (lf 127005875314855) (lf 8855274911780210950174) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 88519813005320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429734148749316948012) (lf 135249460641806) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3342675))) (node (node (node (lf 7379454317793767399558) (lf 981870486713819164) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7583703085) (lf 7600869301964008489006) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 11007172644) (lf 14027448521) (lf 14027448521)) (node (lf 9445854497302812360888) (lf 91269531746326) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 79724190736521) (lf 981897981551394894) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655849) (lf 9372026953419035902006) (lf 3825655849) (lf 3825655849)) (node (lf 8255135819) (lf 1107994370789785670) (lf 8255135819) (lf 8255135819)) (node (lf 3252619) (lf 16375513156) (lf 3252619) (lf 3252619))) (node (node (lf 10551960982613844549654) (lf 7822203197156533583896) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819292335) (lf 9298122896727891165262) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 74774039003144) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 127550597431364) (lf 3408175) (lf 3408175))) (node (node (lf 89464347826477860678582308) (lf 7600842277067709333544) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 972891882211819656) (lf 1157559253780561928) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7584194641) (lf 1098956382189158414) (lf 7584194641) (lf 7584194641)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 7896107275837910876200) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119860593516738) (lf 17248141326) (lf 119860593516738) (lf 119860593516738)) (node (lf 139104933028021) (lf 1098960780235292692) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 95118293049477) (lf 1135001672419213347) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308986039) (lf 8855392014166615818286) (lf 16308986039) (lf 16308986039)) (node (lf 134155184308437) (lf 16778535034) (lf 134155184308437) (lf 134155184308437)) (node (lf 1144052860663513306) (lf 7453232285785140805654) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 47832447049751) (lf 1117024657037197347) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 9372026955618059157562) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 1157562559697469558) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 16778215532) (lf 3440913) (lf 3440913))) (node (node (lf 1351717) (lf 9297870667660967264284) (lf 1351717) (lf 1351717)) (node (lf 2105529) (lf 8855419057754612645974) (lf 2105529) (lf 2105529)) (node (lf 1621361844068098120) (lf 9002758782482003574796) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522881) (lf 9224480049914646020200) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238059478307602444) (lf 9298122875837170237480) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120960038027404) (lf 17247535124) (lf 120960038027404) (lf 120960038027404)) (node (lf 1684415537923154006) (lf 1044925280483049492) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 25840603750411) (lf 954863182198259747) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416622757) (lf 8855392017465150701620) (lf 12416622757) (lf 12416622757)) (node (lf 135804653068439) (lf 91270270189606) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153060609204125884) (lf 9003056025554968707094) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 7896026205551489900678) (lf 7379454313390888255504) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094074909) (lf 8855419050058031251528) (lf 4094074909) (lf 4094074909)) (node (lf 14967070879) (lf 1125974681820758024) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 8560181053094384680996) (lf 3391773) (lf 3391773))) (node (node (lf 1026919682631073957) (lf 6715371534432717832222) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 179226167279687) (lf 9372081028500401651824) (lf 179226167279687) (lf 179226167279687)) (node (lf 1007723) (lf 7453160223793056235534) (lf 1007723) (lf 1007723)) (lf 3195211))) (node (node (node (lf 110510650499205) (lf 1080943082922598416) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702671) (lf 9298077842039919706156) (lf 11879702671) (lf 11879702671)) (node (lf 999913480378695822) (lf 891801246972297238) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9372058511608756486326) (lf 108858899480596) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 927837191354310790) (lf 1135017065582231587) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16577405111) (lf 7896134305132256542774) (lf 16577405111) (lf 16577405111)) (node (lf 14564384921) (lf 17247862852) (lf 14564384921) (lf 14564384921)) (node (lf 1056893) (lf 11140628518) (lf 1056893) (lf 1056893))) (node (node (lf 51129237020685) (lf 9372062961325334003728) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228341807) (lf 9371927886321861476428) (lf 4228341807) (lf 4228341807)) (node (lf 2105565) (lf 135249057988616) (lf 2105565) (lf 2105565)) (node (lf 3227943) (lf 9224263840848648126502) (lf 3227943) (lf 3227943))) (node (node (lf 1035927981531660455) (lf 9150485867354883948574) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259987013) (lf 738678858701897736) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523751503) (lf 7305649321597894688782) (lf 8523751503) (lf 8523751503)) (lf 3539291))) (node (node (node (lf 5033287691) (lf 927828389891694622) (lf 5033287691) (lf 5033287691)) (node (lf 11879702701) (lf 8855337970971087274030) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 1318980) (lf 14027432081) (lf 14027432081)) (node (lf 2056315) (lf 127553416003606) (lf 2056315) (lf 2056315))) (node (node (lf 7674566190327676371080) (lf 981901273039798307) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825639449) (lf 9150485882748046737466) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967399051466) (lf 1126008767151816774) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3318163) (lf 127556637229126) (lf 3318163) (lf 3318163))) (node (node (lf 855771900802154638) (lf 7896107267041817853976) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 17114325167) (lf 9298140911126400680014) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 9224263824355973709832) (lf 16443580645) (lf 16443580645)) (node (lf 3375413) (lf 134148204101700) (lf 3375413) (lf 3375413))) (node (node (lf 97318121824421) (lf 8855220874082240544808) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044953874766045320) (lf 88520081440780) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 140753663492272) (lf 9224263827654508593166) (lf 140753663492272) (lf 140753663492272)) (lf 3211625)))) (node (node (node (node (lf 9463472261) (lf 3211639) (lf 9463472261) (lf 9463472261)) (node (lf 12550791341) (lf 8855355982071061905448) (lf 12550791341) (lf 12550791341)) (node (lf 59928551710789) (lf 88520216051726) (lf 59928551710789) (lf 59928551710789)) (node (lf 134705544077493) (lf 557076) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 918820095555379332) (lf 963865983540641827) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133053390700724) (lf 9150548926545760272430) (lf 133053390700724) (lf 133053390700724)) (node (lf 16376365269) (lf 90170758561828) (lf 16376365269) (lf 16376365269)) (node (lf 1144052310303523002) (lf 9224119716864478986262) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 87421443301523) (lf 1144050653250650147) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548475) (lf 9298077857433082495048) (lf 1548475) (lf 1548475)) (node (lf 16980353181) (lf 7453124191697502322696) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 747687702660694052) (lf 3178773) (lf 3178773))) (node (node (lf 1315079681179164706) (lf 7379517370382741323804) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 9445588753034933305504) (lf 9150666042126304673878) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136904835915945) (lf 675618010907705358) (lf 136904835915945) (lf 136904835915945)) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611185293) (lf 9298140890235679752232) (lf 11611185293) (lf 11611185293)) (node (lf 5302214727) (lf 17247862804) (lf 5302214727) (lf 5302214727)) (node (lf 140204444672183) (lf 91264028819476) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9961593105863934074890) (lf 1116992771199516707) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16443154597) (lf 8855419039062914973748) (lf 16443154597) (lf 16443154597)) (node (lf 1108007568621101206) (lf 1157536166049300518) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8523833407) (lf 1125982378402873366) (lf 8523833407) (lf 8523833407))) (node (node (lf 31337759301641) (lf 7379517363785671557136) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107741) (lf 9372081006510169096264) (lf 8389107741) (lf 8389107741)) (node (lf 17114587343) (lf 7453160220494521352200) (lf 17114587343) (lf 17114587343)) (node (lf 3359007) (lf 909817291930681380) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 7822203200455068467230) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 1319041) (lf 113812943986823) (lf 113812943986823)) (node (lf 68726792478765) (lf 90169483231246) (lf 68726792478765) (lf 68726792478765)) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 954846689523687448) (lf 92919001391241) (lf 92919001391241)) (node (lf 855780697969049742) (lf 8043735273822407524396) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 1157552657650221078) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445145505848) (lf 1044946171204288532) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44531361898509) (lf 1080976068271767587) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282290327) (lf 7896161326730020814902) (lf 12282290327) (lf 12282290327)) (node (lf 16711885001) (lf 141304022384708) (lf 16711885001) (lf 16711885001)) (node (lf 2105597) (lf 11140956198) (lf 2105597) (lf 2105597))) (node (node (lf 103364831715468) (lf 6198817661073102192664) (lf 103364831715468) (lf 103364831715468)) (node (lf 8523341879) (lf 9298276018015710412876) (lf 8523341879) (lf 8523341879)) (node (lf 1777825) (lf 7453223270889304653832) (lf 1777825) (lf 1777825)) (node (lf 3375401) (lf 1098969576329019430) (lf 3375401) (lf 3375401))) (node (node (lf 1384489) (lf 9371909846634584522782) (lf 1384489) (lf 1384489)) (node (lf 48933166948361) (lf 891801246032773128) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181295663) (lf 9076536752677232869390) (lf 7181295663) (lf 7181295663)) (lf 3440993))) (node (node (node (lf 42334217674763) (lf 1144001175226703902) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879686313) (lf 8043699246124900122670) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596500) (lf 13556596769) (lf 185823505596500) (lf 185823505596500)) (node (lf 68727732002907) (lf 137449020801046) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1237139) (lf 1144030862041055267) (lf 1237139) (lf 1237139)) (node (lf 8120639513) (lf 7896134307331279798330) (lf 8120639513) (lf 8120639513)) (node (lf 137453719216330) (lf 1157559258209747018) (lf 137453719216330) (lf 137453719216330)) (node (lf 3449251) (lf 137452242026566) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627843072142) (lf 7896161310237346398232) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788214909369626001440) (lf 9372026966613175435342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577798375) (lf 747674506507747340) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 9002920943954426413126) (lf 3408183) (lf 3408183))) (node (node (lf 128104984289447) (lf 7379517376979811090472) (lf 128104984289447) (lf 128104984289447)) (node (lf 50032947060747) (lf 88520081833996) (lf 50032947060747) (lf 50032947060747)) (node (lf 16846332147) (lf 9076707889463073259534) (lf 16846332147) (lf 16846332147)) (lf 3195245)))) (node (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 1523884) (lf 8855364989270316662824) (lf 1523884) (lf 1523884)) (node (lf 59929625468997) (lf 1157552657113350158) (lf 59929625468997) (lf 59929625468997)) (node (lf 9150688575524852891828) (lf 884756) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7527046286980976582788) (lf 1144009971319816227) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482805) (lf 9298239972726016966702) (lf 1482805) (lf 1482805)) (node (lf 6376054807) (lf 1044925284308811812) (lf 6376054807) (lf 6376054807)) (node (lf 68727732019261) (lf 1107967979624628246) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 118208171548823) (lf 7822104113566684741648) (lf 118208171548823) (lf 118208171548823)) (node (lf 16845889723) (lf 9371873840927309676616) (lf 16845889723) (lf 16845889723)) (node (lf 8523604055) (lf 675614712372822024) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 9076545771971115532324) (lf 3211543) (lf 3211543))) (node (node (lf 125905692598437) (lf 9371864809538799108124) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463857270853) (lf 9150666044325327929434) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9150666052579048063144) (lf 891790796242714638) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162439))) (node (node (node (lf 1188972293469110281) (lf 119859854393379) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 846773498580074636) (lf 9372026945722454507560) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302181903) (lf 141304022384660) (lf 5302181903) (lf 5302181903)) (node (lf 140204310323383) (lf 1107976775717404692) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 113811198713999) (lf 981886979388424227) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424767508519) (lf 9372080995515052818484) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901719) (lf 1157559255793827878) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889919) (lf 11006410788) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 101715094462601) (lf 7822320286348798918672) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091067) (lf 9298086866831360507980) (lf 16980091067) (lf 16980091067)) (node (lf 106390194915959185433296928) (lf 90169080578056) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178789) (lf 1125990074984267812) (lf 3178789) (lf 3178789))) (node (node (lf 1324087979945549858) (lf 7896026205547059920926) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 118211393151111) (lf 725156514947497992) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722466349) (lf 111060204470286) (lf 62129722466349) (lf 62129722466349)) (lf 3195219))) (node (node (node (lf 6198790635083801870468) (lf 1134990677302861848) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719377) (lf 9298140892434703007788) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 1157559254720086038) (lf 5436416017) (lf 5436416017)) (node (lf 136905775456441) (lf 1099005860212703252) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82209907356971112272592904) (lf 1144026468625399884) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135801968320663) (lf 9150548930943806783542) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 108862456561734) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 13288128580) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 7379454317788934766616) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 9150539936938691559502) (lf 12819325111) (lf 12819325111)) (node (lf 876579) (lf 747672312182259720) (lf 876579) (lf 876579)) (node (lf 3375405) (lf 1044946171204288580) (lf 3375405) (lf 3375405))) (node (node (lf 57727112241161) (lf 9298239963929923944478) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906183) (lf 1157552656710696968) (lf 128107668906183) (lf 128107668906183)) (node (lf 1648379043382935598) (lf 9002758783581515202574) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3539297))) (node (node (node (lf 42334217805837) (lf 981877083783626787) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686377) (lf 9371864819434403758126) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 15570575464) (lf 1744981) (lf 1744981)) (node (lf 69827243630651) (lf 7453223278585886048278) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 46732801187861) (lf 1117010363385823267) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 8043744288718243676218) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 1157559260223012968) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 135253487173706) (lf 3383707) (lf 3383707))) (node (node (lf 270361) (lf 8855419023669752184856) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 8855419056655101018196) (lf 1564833) (lf 1564833)) (node (lf 16577781927) (lf 9395798028) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 1126008766681940038) (lf 3391803) (lf 3391803))) (node (node (lf 97318121808009) (lf 9150404808059149271080) (lf 97318121808009) (lf 97318121808009)) (node (lf 12175328519692063703115) (lf 1157552656979132428) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2056435) (lf 1125977980356362254) (lf 2056435) (lf 2056435)) (lf 3162479))))) (node (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 128104984289417) (lf 9371783751342576058408) (lf 128104984289417) (lf 128104984289417)) (node (lf 981897982156300482) (lf 725162012908371982) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 68727329169461) (lf 909809593067159572) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95118293082253) (lf 963864884028997667) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308986037) (lf 9150512897748741242926) (lf 16308986037) (lf 16308986037)) (node (lf 7852433429) (lf 17248977012) (lf 7852433429) (lf 7852433429)) (node (lf 13946306040904549089338) (lf 9224110709665224228886) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 30238650343447) (lf 1135026961187029027) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622825) (lf 9298140900131284402234) (lf 16711622825) (lf 16711622825)) (node (lf 16980353243) (lf 141304022384748) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 137454523727976) (lf 3293453) (lf 3293453))) (node (node (lf 1319057) (lf 7379409283991684235292) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 9372026969911710318676) (lf 2105533) (lf 2105533)) (node (lf 66528037642281) (lf 134149814779916) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440961) (lf 1126010965705195594) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 11068316686594672459788) (lf 8043744278822639026216) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120960239378634) (lf 1318932) (lf 120960239378634) (lf 120960239378634)) (node (lf 69827109511223) (lf 90164517175316) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 25840603766799) (lf 1116991671687872547) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363716799950966136868) (lf 9371765743541136310324) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426780905495) (lf 1157560355171254308) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609606975676) (lf 9002920917566147346454) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 7895918115861830975622) (lf 7895918111459421437968) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124061) (lf 9150548940839411433544) (lf 4094124061) (lf 4094124061)) (node (lf 14967070935) (lf 891787497707831304) (lf 14967070935) (lf 14967070935)) (node (lf 3424537) (lf 90167201792036) (lf 3424537) (lf 3424537))) (node (node (lf 125906229502117) (lf 9372026939125384740892) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 9372081016405773746266) (lf 47834058006599) (lf 47834058006599)) (node (lf 893035) (lf 82472901722126) (lf 893035) (lf 893035)) (lf 3457353))) (node (node (node (lf 110512261111943) (lf 927820693310300176) (lf 110512261111943) (lf 110512261111943)) (node (lf 4228243471) (lf 7600977387255553949740) (lf 4228243471) (lf 4228243471)) (node (lf 122609439694991) (lf 747686058896179222) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372063017957968232630) (lf 137447141310484) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 927828394321764486) (lf 981894675969933347) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11437512784544503480342) (lf 9150485880549023481910) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564384981) (lf 127554154201156) (lf 14564384981) (lf 14564384981)) (node (lf 1153061708849987774) (lf 134151425392676) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7969822190145161576584) (lf 9371900831738748370960) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091053) (lf 9298122895628379537484) (lf 16980091053) (lf 16980091053)) (node (lf 1826977) (lf 127552476479496) (lf 1826977) (lf 1826977)) (node (lf 3326245) (lf 1125991174495567910) (lf 3326245) (lf 3326245))) (node (node (lf 127005875364007) (lf 9297996769550045495326) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 725162012505718792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845393964) (lf 137448483930126) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3391829))) (node (node (node (lf 7379454317793767399556) (lf 1080949679992365084) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288670225) (lf 7896026214343152943150) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 11006910500) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302812229816) (lf 10066886678) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 97316511015049) (lf 1080977167783411747) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655833) (lf 9372062982216054931510) (lf 3825655833) (lf 3825655833)) (node (lf 12765696389844770185290) (lf 1157560357452955718) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3260675) (lf 16509747268) (lf 3260675) (lf 3260675))) (node (node (lf 10551960982613844549646) (lf 7379517368183718068248) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819292319) (lf 9371909873022863589454) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1098953083654275080) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 1099005860212703300) (lf 3440943) (lf 3440943))) (node (node (lf 89464347790445215167578120) (lf 7822203205952626606120) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1044949476249747592) (lf 1107974028146950152) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7584194609) (lf 7453376396575170412558) (lf 7584194609) (lf 7584194609)) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 1597575) (lf 1597575)) (node (lf 8560118005452542083208) (lf 8855337967672552390696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679437) (lf 738678859104550926) (lf 1679437) (lf 1679437)) (node (lf 136905641205973) (lf 1125982378402168852) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 112711552835717) (lf 918829986595848227) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953235) (lf 9298113871936450363438) (lf 16308953235) (lf 16308953235)) (node (lf 14765719765) (lf 17249026170) (lf 14765719765) (lf 14765719765)) (node (lf 1144052860663513274) (lf 8560036930209727168534) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1252047977422454807) (lf 1135039055815114787) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 172627486801979) (lf 9372062984415078187066) (lf 172627486801979) (lf 172627486801979)) (node (lf 14832803997) (lf 6124949611188743929864) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 135256305746036) (lf 3457297) (lf 3457297))) (node (node (lf 29140078370853) (lf 7379454319987958022172) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450145) (lf 9150566962934502342742) (lf 1450145) (lf 1450145)) (node (lf 1621361844068098088) (lf 9224119711366920847372) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3244411) (lf 13356032135) (lf 13356032135)) (node (lf 11879686309) (lf 9371909852132142661672) (lf 11879686309) (lf 11879686309)) (node (lf 120960239378572) (lf 141300800765972) (lf 120960239378572) (lf 120960239378572)) (node (lf 1684415537923153974) (lf 90167201529876) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 43432789794827) (lf 954870335600754742) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443187381) (lf 9298113875234985246772) (lf 16443187381) (lf 16443187381)) (node (lf 135804116066455) (lf 141298384797734) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 9076843001849941131286) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551422750854) (lf 7822176171160722800656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107765) (lf 9298239987019668127816) (lf 8389107765) (lf 8389107765)) (node (lf 14967038159) (lf 82472499068936) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 891802893421166628) (lf 3440925) (lf 3440925))) (node (node (lf 1026915284316102788) (lf 7379454321087469649950) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 179226167328839) (lf 9372081032898448162936) (lf 179226167328839) (lf 179226167328839)) (node (lf 876619) (lf 8559964868217642598414) (lf 876619) (lf 876619)) (lf 3244363))) (node (node (node (lf 92919001325701) (lf 1134986279256350736) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819226791) (lf 9371864818334892130348) (lf 12819226791) (lf 12819226791)) (node (lf 5436465229) (lf 1157533965952270358) (lf 5436465229) (lf 5436465229)) (node (lf 2039929) (lf 1098987168514752532) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 954875276826345507) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 8855364996966898057270) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368585) (lf 134151224066116) (lf 14564368585) (lf 14564368585)) (node (lf 1056889) (lf 108862791794726) (lf 1056889) (lf 1056889))) (node (node (lf 10478164998020239958036) (lf 9372080975723843518480) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4228341791) (lf 9150666036628746534988) (lf 4228341791) (lf 4228341791)) (node (lf 1810593) (lf 137448081276936) (lf 1810593) (lf 1810593)) (node (lf 3260711) (lf 8560199068592405823526) (lf 3260711) (lf 3260711))) (node (node (lf 1035923583082487942) (lf 9298077834343338311710) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 40136939708425) (lf 747686057956655112) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523751471) (lf 7453223274187839537166) (lf 8523751471) (lf 8523751471)) (lf 3318163))) (node (node (node (lf 1155085) (lf 954849988058570782) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 9150485876150976970798) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 2105412) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979499) (lf 10067214358) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 7674638256168252850316) (lf 1080980466318344227) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 8043699252721969889338) (lf 8120639541) (lf 8120639541)) (node (lf 122060556427466) (lf 1157562556476244038) (lf 122060556427466) (lf 122060556427466)) (node (lf 3326211) (lf 13288439878) (lf 3326211) (lf 3326211))) (node (node (lf 999887088878010510) (lf 8043699234030272217112) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 17114325151) (lf 9371927887421373104206) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 8560199052099731406856) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 135247849947204) (lf 3391797) (lf 3391797))) (node (node (lf 101716168335525) (lf 9150368779262130241576) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 1157507577001721868) (lf 1663051) (lf 1663051)) (node (lf 140753663295664) (lf 8560199055398266290190) (lf 140753663295664) (lf 140753663295664)) (lf 3309929)))) (node (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 12483674284) (lf 9298077839840896450600) (lf 12483674284) (lf 12483674284)) (node (lf 42336231399437) (lf 141296774184974) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298276040563618513108) (lf 13288128532) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 918828891648401540) (lf 981880382318559267) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133053122248850) (lf 9371909855430677545006) (lf 133053122248850) (lf 133053122248850)) (node (lf 134155184308437) (lf 141298250580004) (lf 134155184308437) (lf 134155184308437)) (node (lf 2072701) (lf 1044917583901917206) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834835) (lf 1144052852273938467) (lf 100615582834835) (lf 100615582834835)) (node (lf 16845873339) (lf 9371864833728054919240) (lf 16845873339) (lf 16845873339)) (node (lf 1826911) (lf 639585921125171208) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 7305658340891777351716) (lf 3277077) (lf 3277077))) (node (node (lf 1315079681447600162) (lf 9371765730346996776988) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1630403) (lf 9372026971011221946454) (lf 1630403) (lf 1630403)) (node (lf 128108608430249) (lf 9529622542) (lf 128108608430249) (lf 128108608430249)) (lf 3260741))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992653) (lf 9371927866530652176424) (lf 12684992653) (lf 12684992653)) (node (lf 43435743043599) (lf 134151224066068) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905775440055) (lf 1044926379994693652) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 87420906365063) (lf 1144014369366392867) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702591025317) (lf 9371927873127721943092) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270018969750) (lf 1044926383820439590) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523800671) (lf 9076897045045469675542) (lf 8523800671) (lf 8523800671))) (node (node (lf 84628054252200188107210772) (lf 7896026197850478526480) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 7822347340931912024140) (lf 12685107381) (lf 12685107381)) (node (lf 14966972575) (lf 8559964864919107715080) (lf 14966972575) (lf 14966972575)) (node (lf 3408159) (lf 9224281854147646013476) (lf 3408159) (lf 3408159))) (node (node (lf 30239724216359) (lf 8855220868584682405918) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 141300800765985) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930564993069) (lf 91268994875406) (lf 59930564993069) (lf 59930564993069)) (lf 3391821))) (node (node (node (lf 110511187435657) (lf 963853888912646168) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450033) (lf 8855392013067104190508) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 88520753250326) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955257345633878072) (lf 111057922768916) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 26939175854089) (lf 1117004865827602467) (lf 26939175854089) (lf 26939175854089)) (node (lf 16577388711) (lf 9371900852629469298742) (lf 16577388711) (lf 16577388711)) (node (lf 14564270233) (lf 1157536168196784198) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 134151559610406) (lf 2105593) (lf 2105593))) (node (node (lf 120958896832669) (lf 7379409281792660979736) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228243487) (lf 9372062994310682837068) (lf 4228243487) (lf 4228243487)) (node (lf 2105553) (lf 738665112927502344) (lf 2105553) (lf 2105553)) (node (lf 3408169) (lf 1125991174495895590) (lf 3408169) (lf 3408169))) (node (node (lf 22542605918217) (lf 8855419026968287068190) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1157533965012746248) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523472943) (lf 9224110705267177717774) (lf 8523472943) (lf 8523472943)) (lf 3473761))) (node (node (node (lf 24740957921293) (lf 954855485616750627) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 8855355985369596788782) (lf 11879686289) (lf 11879686289)) (node (lf 22683500628) (lf 13557309514) (lf 22683500628) (lf 22683500628)) (node (lf 68727732002875) (lf 6125057705276382412822) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 29139004497941) (lf 981902372551442467) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 8043708259921224646714) (lf 12416639157) (lf 12416639157)) (node (lf 137453853434058) (lf 1157560357721391178) (lf 137453853434058) (lf 137453853434058)) (node (lf 3482023) (lf 127556905664586) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 9371900836136794882072) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 9372062995410194464846) (lf 1564861) (lf 1564861)) (node (lf 15638257863) (lf 1098955282677137420) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 9003056051943247773766) (lf 3424567) (lf 3424567))) (node (node (lf 101716168335497) (lf 7600878305864728363048) (lf 101716168335497) (lf 101716168335497)) (node (lf 58829040082955) (lf 141296639967244) (lf 58829040082955) (lf 58829040082955)) (node (lf 2007283) (lf 1044913186124136462) (lf 2007283) (lf 2007283)) (lf 3244397)))) (node (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 1523886) (lf 9150512894450206359592) (lf 1523886) (lf 1523886)) (node (lf 59928551661581) (lf 88520216379406) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298262528114529304756) (lf 16375513108) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1171471) (lf 900818886352863267) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 9372026949020989390894) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667591) (lf 1157552658589745188) (lf 7986667591) (lf 7986667591)) (node (lf 68727329366077) (lf 7453376400973216923670) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 118207768879239) (lf 7895891089861657165840) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056379) (lf 8855392028460266979400) (lf 2056379) (lf 2056379)) (node (lf 6376054815) (lf 9126969352) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 9224119724561060380708) (lf 3277079) (lf 3277079))) (node (node (lf 99517145063557) (lf 9371873816738053865500) (lf 99517145063557) (lf 99517145063557)) (node (lf 178125984563269) (lf 9298239996915272777818) (lf 178125984563269) (lf 178125984563269)) (node (lf 8855486620552901755048) (lf 909805195020632078) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211591))) (node (node (node (lf 1188989886728962057) (lf 684626310546522128) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1433647) (lf 9372062974519473537064) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 10805755926) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204310192311) (lf 1125991174495322132) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 96217938911367) (lf 1080966172666970147) (lf 96217938911367) (lf 96217938911367)) (node (lf 65425170161703) (lf 8043618185729653817398) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901717) (lf 1157560355305472038) (lf 8120901717) (lf 8120901717)) (node (lf 1153061709118619870) (lf 108862657576996) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 119307280507017) (lf 7896107262643771342864) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058221) (lf 8043735291414593568844) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 91268592222216) (lf 1827037) (lf 1827037)) (node (lf 3195173) (lf 891803990382641190) (lf 3195173) (lf 3195173))) (node (node (lf 1324087980348203042) (lf 9150404802561591132190) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 127007486173319) (lf 1157502079175065608) (lf 127007486173319) (lf 127007486173319)) (node (lf 68726792233005) (lf 127552879132686) (lf 68726792233005) (lf 68726792233005)) (lf 3227987))) (node (node (node (lf 7379382255801213173892) (lf 1143997876691820568) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703087) (lf 9150666019036560490540) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 1107974029086474262) (lf 7583965201) (lf 7583965201)) (node (lf 136905641238713) (lf 134148204101652) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 82209907429036952849072140) (lf 954876376337989667) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651826838) (lf 9371909859828724056118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8255152219) (lf 141300532609094) (lf 8255152219) (lf 8255152219)) (node (lf 3195139) (lf 13556596804) (lf 3195139) (lf 3195139))) (node (node (lf 52231030431767) (lf 7822176175558769311768) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325103) (lf 8043744299713359953998) (lf 12819325103) (lf 12819325103)) (node (lf 23757406242) (lf 9002758780282980319240) (lf 23757406242) (lf 23757406242)) (node (lf 3391789) (lf 111057922768964) (lf 3391789) (lf 3391789))) (node (node (lf 57727649128485) (lf 9372026940224896368670) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125705) (lf 88519813726216) (lf 119310502125705) (lf 119310502125705)) (node (lf 1648386739964330030) (lf 9224119712466432475150) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3162467))) (node (node (node (lf 9887797121270329483274) (lf 1116985074618007587) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686353) (lf 7822347324439237607470) (lf 16174686353) (lf 16174686353)) (node (lf 5973385285) (lf 17248878696) (lf 5973385285) (lf 5973385285)) (node (lf 69827243499579) (lf 8560027923010472411158) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1243039678521868309) (lf 1144031961552699427) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416622761) (lf 8855401027962940342330) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 1157560359734657128) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 137452510462026) (lf 3178761) (lf 3178761))) (node (node (lf 270353) (lf 9372026936926361485336) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 9298140914424935563348) (lf 2105535) (lf 2105535)) (node (lf 15503777959) (lf 108861046964236) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 9224480031222948347974) (lf 3506491) (lf 3506491))) (node (node (lf 128104984289445) (lf 9371765736944066543656) (lf 128104984289445) (lf 128104984289445)) (node (lf 12175328513094859710474) (lf 141296640294924) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2007157) (lf 10066509844) (lf 2007157) (lf 2007157)) (lf 3211631))))) (node (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 7600959370658021179432) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 113263389532354) (lf 1157507577135939598) (lf 113263389532354) (lf 113263389532354)) (node (lf 1675405039931916340) (lf 1044917583901540372) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 112710479126669) (lf 981879282806915107) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308936851) (lf 9298086850338686091310) (lf 16308936851) (lf 16308936851)) (node (lf 64327135043605) (lf 16510099574) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067032763) (lf 747680006079299606) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 47830836387863) (lf 1144034160575987747) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622809) (lf 9371927876426256826426) (lf 16711622809) (lf 16711622809)) (node (lf 14832853149) (lf 1157560360539963508) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 16375513196) (lf 3211535) (lf 3211535))) (node (node (lf 303139) (lf 8043492070646436053020) (lf 303139) (lf 303139)) (node (lf 1515697) (lf 9372062998708729348180) (lf 1515697) (lf 1515697)) (node (lf 62129453998121) (lf 135249326424076) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473729) (lf 1099005860212736104) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865974057410572) (lf 8855401018067335692328) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114362968260748) (lf 90170758299668) (lf 114362968260748) (lf 114362968260748)) (node (lf 66528440148023) (lf 891802890870751252) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 43432789811215) (lf 1135006070465789987) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716799950966136852) (lf 8855355988668131672116) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804250415303) (lf 1125990077601628196) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345000124) (lf 9224281846451064619030) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7896026205551489900690) (lf 8855148803294062952464) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8389107771) (lf 9298122893429356281928) (lf 8389107771) (lf 8389107771)) (node (lf 14967070927) (lf 909801896485748744) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 1098968476817063972) (lf 3490073) (lf 3490073))) (node (node (lf 125905692565637) (lf 9372080982320913285148) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468220762757857351) (lf 9298276037806919712880) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8255283307) (lf 6051207674188580175886) (lf 8255283307) (lf 8255283307)) (lf 3539273))) (node (node (node (lf 84122371432581) (lf 954842291477176336) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142112670088899641358) (lf 8043699245025388494892) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 999913480378728646) (lf 1157516373765963798) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 9150697582724241866934) (lf 909835981346619412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 927837190414786694) (lf 981894683016511560) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416639143) (lf 9371846809433940754486) (lf 12416639143) (lf 12416639143)) (node (lf 14564384969) (lf 141302814277700) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 135250937036836) (lf 2105473) (lf 2105473))) (node (node (lf 972878685320454280) (lf 9371927853336512643088) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091037) (lf 8855419052257054507084) (lf 16980091037) (lf 16980091037)) (node (lf 1810649) (lf 9127690248) (lf 1810649) (lf 1810649)) (node (lf 3162407) (lf 7453376409769309945894) (lf 3162407) (lf 3162407))) (node (node (lf 127005875298439) (lf 9371783745845017919518) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486466157489704943750) (lf 1157507576733286408) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523751531) (lf 6125057700878335901710) (lf 8523751531) (lf 8523751531)) (lf 3359067))) (node (node (node (lf 1006739467) (lf 1134992876326117404) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 9150404811357684154414) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 11141390374) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302006923448) (lf 108861718052886) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 97316510998665) (lf 1144027563506122787) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639543) (lf 9372080996614564446262) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139083) (lf 1126008766681628705) (lf 138003542139083) (lf 138003542139083)) (node (lf 3285391) (lf 16778215492) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614550765582) (lf 9371765728147973521432) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325175) (lf 8855419053356566134862) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1107960283043233800) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 1108013059601662020) (lf 3457327) (lf 3457327))) (node (node (lf 89464347826477860678582280) (lf 7895990182247599030312) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044953874296258696) (lf 1157560353292206088) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 111225898279994892218925104) (lf 891790798793261070) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342691)))) (node (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123400) (lf 9298059825442386935848) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535388921925) (lf 747675612126429198) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104664461493) (lf 11006148628) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112711552966797) (lf 927837185984806947) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308986003) (lf 9371900848231422787630) (lf 16308986003) (lf 16308986003)) (node (lf 134155184308437) (lf 747687708901818404) (lf 134155184308437) (lf 134155184308437)) (node (lf 1144052860663316666) (lf 747680008763654166) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1252047979033067543) (lf 1144046255204073507) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1414197357364871227) (lf 9372080998813587701818) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16980353229) (lf 639585915219591176) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 137455329034356) (lf 3490065) (lf 3490065))) (node (node (lf 10773132750418941878306) (lf 7822176177757792567324) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105521) (lf 9298140915524447191126) (lf 2105521) (lf 2105521)) (node (lf 1621357445551554600) (lf 7453376395475658784780) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 3277179) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686285) (lf 8855419032465845207080) (lf 11879686285) (lf 11879686285)) (node (lf 1695823) (lf 127554154201108) (lf 1695823) (lf 1695823)) (node (lf 1684412239320891446) (lf 1098968476816801812) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 43433863536651) (lf 963870381587218467) (lf 43433863536651) (lf 43433863536651)) (node (lf 12685058213) (lf 9371900851529957670964) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568621101254) (lf 891803996489564198) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 8523833463) (lf 1098960780235997206) (lf 8523833463) (lf 8523833463))) (node (node (lf 1253401) (lf 7895963147455695224848) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 9372026963314640552008) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 6051207670890045292552) (lf 17114587351) (lf 17114587351)) (node (lf 3473693) (lf 9002902910864219226148) (lf 3473693) (lf 3473693))) (node (node (lf 1026919682362613892) (lf 7822176178857304195102) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118211393167559) (lf 141296371245064) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 675618016679084046) (lf 8255266891) (lf 8255266891)) (lf 3260747))) (node (node (node (lf 110511187370117) (lf 1143993478645309456) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745419407) (lf 7896134299634698403884) (lf 11745419407) (lf 11745419407)) (node (lf 5436465225) (lf 1157536164975558678) (lf 5436465225) (lf 5436465225)) (node (lf 66528440393833) (lf 1107994367903711252) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9346855575561) (lf 963882476215304227) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292327) (lf 9150512902146787754038) (lf 12819292327) (lf 12819292327)) (node (lf 16711885013) (lf 141303619682372) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 111061815083046) (lf 1056881) (lf 1056881))) (node (node (lf 10478164998020239958028) (lf 7379400274593406222360) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228309039) (lf 9298239989218691383372) (lf 4228309039) (lf 4228309039)) (node (lf 1777873) (lf 6125057697579801018376) (lf 1777873) (lf 1777873)) (node (lf 3309863) (lf 909818391442309158) (lf 3309863) (lf 3309863))) (node (node (lf 1035927981128999046) (lf 7896161313535881281566) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259986953) (lf 88519813398536) (lf 57729259986953) (lf 57729259986953)) (node (lf 7583948847) (lf 738668411462385678) (lf 7583948847) (lf 7583948847)) (lf 3375457))) (node (node (node (lf 15944059559947) (lf 963857187447529502) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879702673) (lf 9371846805035894243374) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 13288874054) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979483) (lf 134150485868566) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7674638256168252850312) (lf 1117009263874179107) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 9298077849736501100602) (lf 3825541145) (lf 3825541145)) (node (lf 137453853442267) (lf 1157552661139882058) (lf 137453853442267) (lf 137453853442267)) (node (lf 3350935) (lf 134153707094086) (lf 3350935) (lf 3350935))) (node (node (lf 999903581619609750) (lf 9298077831044803428376) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 516145) (lf 9150666037728258162766) (lf 516145) (lf 516145)) (node (lf 16443547813) (lf 78074720927756) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 137447141638212) (lf 3424565) (lf 3424565))) (node (node (lf 92919941079177) (lf 9297942731852075089960) (lf 92919941079177) (lf 92919941079177)) (node (lf 50033081294923) (lf 10805673996) (lf 50033081294923) (lf 50033081294923)) (node (lf 1153054011328954544) (lf 909805197302775822) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3342697)))) (node (node (node (node (lf 11074117765) (lf 3277175) (lf 11074117765) (lf 11074117765)) (node (lf 12483674284) (lf 9371864816135868874792) (lf 12483674284) (lf 12483674284)) (node (lf 59928551710733) (lf 1157533965415399438) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298276040563618513076) (lf 13556596756) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 918828892453732493) (lf 1080959575597105187) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 133053390684306) (lf 9371927869829187059758) (lf 133053390684306) (lf 133053390684306)) (node (lf 1761367) (lf 891802896977936420) (lf 1761367) (lf 1761367)) (node (lf 68727732084845) (lf 82470620397590) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 118207768879251) (lf 1144052856904466556) (lf 118207768879251) (lf 118207768879251)) (node (lf 16845873339) (lf 8855365006862502707272) (lf 16845873339) (lf 16845873339)) (node (lf 6376087631) (lf 9002650693891923230728) (lf 6376087631) (lf 6376087631)) (node (lf 3293461) (lf 747687705345048612) (lf 3293461) (lf 3293461))) (node (node (lf 99517413531813) (lf 7896107269240841109532) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 9298276023513268551766) (lf 1663171) (lf 1663171)) (node (lf 128108474212521) (lf 738668406630416398) (lf 128108474212521) (lf 128108474212521)) (lf 3293509))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 9150666016837537234984) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 141303619682324) (lf 6375989323) (lf 6375989323)) (node (lf 136905775308983) (lf 91266713174036) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 96216999387271) (lf 1144021519950659638) (lf 96216999387271) (lf 96216999387271)) (node (lf 1098981675520925860) (lf 9298239976024551850036) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798002144061472918) (lf 1157552658723962918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800639) (lf 9224480004834669281302) (lf 8523800639) (lf 8523800639))) (node (node (lf 84628054252200188107210760) (lf 9150404794865009737744) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 8855365009061525962828) (lf 12685107373) (lf 12685107373)) (node (lf 17114587295) (lf 675614718144200712) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 1044925280752042020) (lf 3490079) (lf 3490079))) (node (node (lf 10846928735012546469922) (lf 7822230222052832739358) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 118210990497927) (lf 141302814277665) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930637) (lf 9530015758) (lf 68727060930637) (lf 68727060930637)) (lf 3293521))) (node (node (node (lf 110512261177481) (lf 981868287690563608) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719405) (lf 9371900847131911159852) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 141297311383574) (lf 7583965261) (lf 7583965261)) (node (lf 136905775554793) (lf 1098989367538040852) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 44531361882121) (lf 1135019264605519907) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577388695) (lf 8043744286519220420662) (lf 16577388695) (lf 16577388695)) (node (lf 16711884953) (lf 1044943976006484038) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 135251071254566) (lf 2105585) (lf 2105585))) (node (node (lf 990895282853224588) (lf 8043492068447412797464) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341871) (lf 9372081008709192351820) (lf 8523341871) (lf 8523341871)) (node (lf 1712289) (lf 9076536749378697986056) (lf 1712289) (lf 1712289)) (node (lf 3424553) (lf 9224471006431507546150) (lf 3424553) (lf 3424553))) (node (node (lf 57727112241189) (lf 9298140884738121613342) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 1157536164036034568) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1648386740367212622) (lf 7453232281387094294542) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3490145))) (node (node (node (lf 42333143965709) (lf 954870334661230632) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686381) (lf 9150503890549486485550) (lf 16174686381) (lf 16174686381)) (node (lf 22683533396) (lf 13557047370) (lf 22683533396) (lf 22683533396)) (node (lf 68727731871803) (lf 738672806824542230) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 46731190542357) (lf 981902379597906006) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639145) (lf 9298086856935755857978) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 1157562556744679498) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 13556875338) (lf 3514795) (lf 3514795))) (node (node (lf 270367) (lf 8855401009271242670104) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 8855401042256591503444) (lf 1564857) (lf 1564857)) (node (lf 15638257831) (lf 90169349013516) (lf 15638257831) (lf 15638257831)) (node (lf 3473719) (lf 9224416980828165046342) (lf 3473719) (lf 3473719))) (node (node (lf 128105521160359) (lf 7896026211044618059816) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033081278475) (lf 891801246301208588) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846348531) (lf 1098956382189486094) (lf 16846348531) (lf 16846348531)) (lf 3309933)))) (node (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 8855392010868080934952) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1157559254183215118) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298276040562678857908) (lf 16509747220) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 17043571204107) (lf 954862082686615587) (lf 17043571204107) (lf 17043571204107)) (node (lf 64325524299813) (lf 9372062977818008420398) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839052823) (lf 141298250907684) (lf 5839052823) (lf 5839052823)) (node (lf 114852675792889672658288700) (lf 9224263832052555104278) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118209782161559) (lf 7379400270195359711248) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 9150539933640156676168) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 738665108095533064) (lf 8523604047) (lf 8523604047)) (node (lf 3293463) (lf 891802890871013412) (lf 3293463) (lf 3293463))) (node (node (lf 125906229469349) (lf 8855392004271011168284) (lf 125906229469349) (lf 125906229469349)) (node (lf 178126521434181) (lf 9372026973210245202010) (lf 178126521434181) (lf 178126521434181)) (node (lf 9150634525732254580904) (lf 1044913185855012878) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260743))) (node (node (node (lf 92918464454791) (lf 711647908310794256) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288719399) (lf 9372080988917983051816) (lf 3288719399) (lf 3288719399)) (node (lf 114912858300559) (lf 17248206870) (lf 114912858300559) (lf 114912858300559)) (node (lf 135805189939383) (lf 111055641018388) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 113811198697607) (lf 1135009369000722467) (lf 113811198697607) (lf 113811198697607)) (node (lf 65424633159703) (lf 9297996782744185028662) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 1157562554328760358) (lf 8120901705) (lf 8120901705)) (node (lf 1153061709118619838) (lf 111061680865316) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 119309428007049) (lf 9150485859658302554128) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058205) (lf 8855392030659290234956) (lf 12685058205) (lf 12685058205)) (node (lf 1827033) (lf 9127362568) (lf 1827033) (lf 1827033)) (node (lf 3227941) (lf 1044926379994939430) (lf 3227941) (lf 3227941))) (node (node (lf 100617059377319) (lf 9371765731446508404766) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489772093634) (lf 725157614459142152) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314408012) (lf 9530343438) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3277139))) (node (node (node (lf 7379454313395251101828) (lf 878288799225069596) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703017) (lf 9372026947921477763116) (lf 3288703017) (lf 3288703017)) (node (lf 101553901283135817486237712) (lf 1157560354231730198) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136905641107641) (lf 137447141638164) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 82209907429036952849072136) (lf 963883575726948387) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1515577) (lf 9298140897932261146678) (lf 1515577) (lf 1515577)) (node (lf 67626206978123) (lf 1098987171535028294) (lf 67626206978123) (lf 67626206978123)) (node (lf 3219847) (lf 15570108484) (lf 3219847) (lf 3219847))) (node (node (lf 10551816850933027094542) (lf 7895963151853741735960) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12819325087) (lf 8855401038958056620110) (lf 12819325087) (lf 12819325087)) (node (lf 1892581) (lf 891787497708224520) (lf 1892581) (lf 1892581)) (node (lf 3506477) (lf 1098989367538040900) (lf 3506477) (lf 3506477))) (node (node (lf 57727112224777) (lf 9372080983420424912926) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 141296371859464) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974385) (lf 891790796243107854) (lf 1974385) (lf 1974385)) (lf 3195235))) (node (node (node (lf 86321394720901) (lf 1144006672784883747) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550856885) (lf 7896134300734210031662) (lf 12550856885) (lf 12550856885)) (node (lf 6241820741) (lf 1319020) (lf 6241820741) (lf 6241820741)) (node (lf 67627146502203) (lf 738672809508896790) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1243039680132481045) (lf 1080983764853276707) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416622745) (lf 9298122885732774887482) (lf 12416622745) (lf 12416622745)) (node (lf 8389369885) (lf 1157562558757945448) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 15570141288) (lf 3211529) (lf 3211529))) (node (node (lf 1319071) (lf 9372062965723380514840) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 9371927890719907987540) (lf 1548473) (lf 1548473)) (node (lf 1108013067185733798) (lf 111060070252556) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3350935) (lf 1044946171472969802) (lf 3350935) (lf 3350935))) (node (node (lf 101716168319113) (lf 7379535391378320605224) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519691929477130) (lf 1157559254048997388) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 68727597867093) (lf 738672804676943892) (lf 68727597867093) (lf 68727597867093)) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p32401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16dc4df806d01c21c24385870d0de21bcc37a87b50e4a1f5420f81370a7610dc5688f8d15ba19142518d02937f1b4436b8ae30da62b9c2db8bfd00ee26fa0aec6d10dae2b8c36a8ae508a216144fe8057127201644b390b1215a15542a5815d085926fe843899482bb1b4436b8ae308ba1b5457284c302f61b4c573806d01c21c24385870d0de21bcc37a875d0e4a1e1c3ea813702ba26540478a430b720cc4113415d82061b4c3688ae70d8e150c1c8837d09fe0ccc29d837302ba05bc4df44518aa2152c855848d08a142ae36886d515ca15441c8838b05e642c484f44518da21b545728ad5097a1b4c57385ff0dae2b8c22885b7159216e452186c7071e0e1432a881f0de61c2c8578bdb213a2f8c49c856b04d2187c30a90ab0aca08ec0cb859aa15f1b4436a8ae515aa12f43698ae70bfe1b1c32a881f0de61c2c36b8ae308a216dc56485b9148615542a590ad085a42ae0368089127205f485544518da21b5457286d715c61b4c57386c717be33e41ef90ad08a22024379881f216242bc56a85ff097a1952857c6d10daa2b945ef90b119f20f7c6658cdd079211ec85784bb216f0eac85ac39f21673ef43cd50b185e20bcc4fe805912cd42be5ef8cf907be1b4436b8ae3215a114440486f3103e1b5457286c70aa2152c32a84578bfa1252228c6d10dae2b8c36385550a96150c2f3845708a211745648ad1127210b4071844aa15b099c13489fd00ae24e2855c45d01c142a6134845d0bcd429e19984ff0caa1a8c852c81d214720cc41850a1a13a24e4019909f828e259a84ec55507220e3c04480f0a1371d0c84cc7cd0f2d425e5528197056d1ca637c8728a12b120c61b50938daa1b4c1c7838b0ad2185c2be8197041142460288010a11f30e43278c30a11b0e743c7c55d0f1e422e41487dca11315441c8838b028600740a350878a960e441c28158a10b01ac1fe508383ae28ea840c43319d941fe2b78fcf8bea3f3a3dfc4790dcb000c3df88010dc941f62aa855100260faa83dc7470dfb20a437e50799fd606f280dc75120360eaa83bc02b078d41d61508194a0e71b442998558a0e309cc0cb8206878f0e541e3506f8a86112a836c37d0a8605c2835c53b0d7220dc3e75069867e419e0c08154a0b30d8c0df9058a0cb17cc2b445ef8dae11b42f74bf597e62fd41c950638a8615141c950618dae17ba82fc78306e541762f085daa0b7065c1084649872a0ecc00846458c8a1594324505985ba415e2fc8296a0ab1be43ed50538de6207a828c373044a1e0c827c8330eb9411e1a49046a09b0604288808f02ad1f5e37b87d70a7520de41c88368e3720ac38d504786420b841b990470545412e419876ca093083c01683e8a08f1db44198782a08b134c3335043992a324c1c94ca78a8e0faa3b7cca719520e4a396c15105521cb4410876ea08317dc2b4503f8aee15a281ec33d04e60e4a0a0c183028105ae0bf816aa077143c355500ba0161c6a0a2c18309aa051281cc183028940de0bf835f02d540d63d687bca06708f48175031872e102a3bcc8390ef140be18e821c877f0e541df502d9066201a815c7bd205320544164b0f84660242582c56f0ad12a862fc85688fe320a43f84a7b9fd606e2501c7df0ab928063a6871d90021c7233fc6d70da61b445508a9d0b6e29ea33dc54b0a8613ba33ac5550a9600740088013085919ce36986d10ce619d433d867f174927fe36b86d5140627fc2c18a008ce71b4c3688b05160e19cc5874b058cf219b45825017a02e0ea2813c7cd0f41409615c812c8ddf1d4423c86ef0f85408e00d80c4a0433f643a350138dae1b54809501f8dde1d4280ec751075a406e37787a2a0331b7c3ce83ac8e0f20ac38350178f421f343a750158dca000a570c6d70daa161c2c48ae0a027161c2c48b92a0230eb4807c479201b1e74805c82b0f751eb640a87aca0130e8436dc78f0db61b6636c80028fc716942ae47458dde1d12373c1d70daa1b4c2ae87dd0fc61b6c373873b0f7e064c23b829b08f61862803c397200b17ec2b450038da61b442b08fe6a0031b4c36885fb1fcd3ffe36986d10aca3f9a7fecfbd0f713ece0018fb303291c4e41487129fd306247f44ffb803a00423e0c7cd0f813fe67f9855c9fef18147fac55d08ee3fce3f18ff190021efa7f7c25304393fb60db8feb8aba1d2441587de9fd3090c0de4fe7863a1a327f1c5ad1fc53f960eb81ba9fc716946784fe181f230da7efc55f0dae1b542aa85510aea0f8c2d14fdd8aa2152c24a4fdb8fc615727ecc8290e753f5e7cb87ac9fab038c00d80c69fa718a454f4fd18c4e2dd27e7c6d50da60acc30b4fcd9f8610023d8c7cd0f613f2e64c81d719dd3f2601380109f8f32840eb8cfa946f1b5c36a86d1147a28dc2e689ec9f8b0ffc3d686e30dc31b840014fc39f461eb27e0cfa50f553efe3d48fbd90521e3a7ddc55d0fca1ba637586e900053ee60798fb7804600427dac0031f671cec41486d89f63006c0084faf831215727d6c3ad1f571e7436f86dd8dba000a7d4c55d075a3e9e3ef8fa590561e727d1c6e31f431f842ae4a638daa1b4c5318a850c022a1a7cfcb6d0b9a2d9a7cec6411f370b5c2584f998b7616f45ce4f97902a1f827cac82b0e913e4e0c481bc9f231b5436986d10c8a190413f855f0c2d3e3e2bd86429f1b15542a883af07c1) (ReplayFast.packedGroup 6 0x3c4526824512850aa601886d10aaa15441c8838f07160aa40788ae285531b543688b5505e2074c018809b0b0207a43698b570dae2d44363855107220e2c1c281471fbe25c42cd84c3006615ac4a182b7010201fc5548a4d133618042dc90a681371b543688b550dae2d4404d8a170b0a31f204dc1e901360e3c36886d516aa1b5c5a8838b04220aa42288b1485530e141c781e90476004c2a5839100ae0554049409b83d21b4436a8b550da62d5c36b8b51071e0e2c52685b919f2160c2c28b15142e084402b80511286026c4cd8095210d07a636886d516aa1b4c5ab86d716a207a400b82a9142e16144ca8a4d035a16e42b68cf8932b08cc0f444599f4e1572154c1e900da062c36886d516aa1b4c5ab86d716a21b1c1548b15097e11642c1822b149a065c5548601065a0bb432a881d0eab1bc43b682a48e5b1b5436985510a9619fe24686188457098c2dc83310456179c816875c85531b4433f80570552250a33fc6d10daa2d543698b570aa2152c39685fd0cfd1cb60f4801700da062c36a86d116aa1b4c5ab855107220e2c251899b013213fc199819715520bb439680f513291cb60bc872c89470e442a5838502a90aa606681e9002e128a0f4c18b0daa1b445aa86d316ae1b5c5a885510a960e441c5838503d2160c2c28b15142e1d544a18ad502fa41a40cb8aa9065a05644cd82a9028e25c407a85e118650aa6176803100b225c426180f502720aa48258722a09315542a8838f071601148245097805a083a834c6d10daa2d5436b8b5103d2160c58a8585142e1d544a186d316ae152c1c88385149a09162dc8bfd00ea091256ac6d10daa2d5436b8b5103d2160c58a8585142e1d544a186d316ae152c1c883850c022aa40cb819d149a026c12247558aaa0e441c7805701e107a6368854b07220e140f49097048b05644cd41e9848a1b4436a8b550da62d5c2a8854b03d219fe2ff848f168107a683486d70daa1b445aa8a1705e2168c84e818b03d10916834909d0da2062c36a8b550dae152c1c883850bfa05644cd9097142e168c17881e98da21b4c5ab83850a960e440ac899b066613fc0bc85510716427c4a181e900622b520f4c6d70da22d4422e82670da62d5c363838f06fa07a43aa87570de21bcc418870b0f0a1a8c06f8373013a0914129867ea13f1b5c3688b5104ce1b545aa86c70aaa0e441c780f1006201540f489710eb2130c37a88230ca9425e3689097155241a43698b570dae2d442aa8391071e065c0ce8203149a03c404d8942a13b15b436b86d50aee07c42cd5097a0fe1b443698b570daa2d54176832d0c02062c36382a50eda1bc440e8655097a3f745a050698da21b4c5ab8cf920fe33ec34b8fd7a00233fa578c78f07412b9e3ee855c95cb15747eb83fc95c7250c56ac03313292b2636a86d116aa1b4c5ab838b070a17f43008ac7856e2aa2521c72b10661c8a4cac14712e1259e5788677169524e6009823a8137052410f85b900ea026c5fe45a38b46157c2d047a597aa2f441e58bda8c3f202c3d246198c3e158430c48b7802e00423dac38f07160824107815d802a3ec2021c15d1fba010a20fc2030359057636886d715c61b54572815d158e160c22c86d315ce1b1c2a585fd0f6a15ac2cc85650c2e107c52182630b720cc42f388070de220c435184ff20d2265220fc7b50ad61b5436986d702ba16642b286170aee168c2fe86d1116e0e3c1c5838520e2065c018823b0026107c5528966883f01b436886d715c61b54572815d158e160c25f84590d8e0bcc32a881f0de6107c0bd870b132a021449c826901c1107e03686d10dae2b8c36a8ae502ba2b1c2c184bf0da62b9c36390a7083e16dc49c808915912a962a883910716050c84489fd81e600423dac6d10dae2b8c36a8ae502ba2b1c228c58318f9010e36986d115ce1b545728ad50bfe1b5c571815d158e160c2aa854b07160e143da8ac9085a01b4021909d1a0216e45218089011e24e44ca845105e20bb484b89fc8087152c2aa86d10da62b9c36b8ae302ba2b1c3da8ac9085a01b436a8ae50b0622dc2a88391071e0e2c67c85b914860224046808f1272265422882f105e60bb44fe8967154a065c1088043002203cc0a1509d8dae1b54369856b0c2a15942cc47b58b6e0e64665415d8da21b5c57186d315ce057456485b70f6a2b544dfcccb09fb120c61944a3846602520aec15d00621b5c36a85550aa2152c25184fd07d63f7c2cd856b092913f636886d715c6128c4fe815d00621b4c573855107220e2c27e85b92142290a27ec6d30da22b9c36a8ae515aa17fc36b8ae3094627f42c28cf91a0215ac4df44a382ba00c42aa8551094616041f544a3894613f46808cf90b2e2b463da89bf8daa1b4c2fa86148f6b15442a5848c89fb1b4436a8ae50da62b9c2a8854b0bfa17fc24a8ad48947057401886d10dae2b8c3698ae70aaa15442a585b92156290c84e8939085a0fac036808f0b0226542288ad50946115c20f44a382ba00c436886d515ca15441c8838b0986427a20fc6d30da22b9c19984ff02fa1b5457286c7083d114636986d115ce0ccc27f817d0daa2b9436385ff097a107e32a881d0de21cac0a7415d8aaa1544228858107d61b4436b8ae30daa2b94228858513fa16043698ae70d8e42b4858805900ae259c49c817b098611740ae8ac909fa)) (q (ReplayFast.packedGroup 6 0x36e5e38c470dae1b441c7838b18a6083c06d40b9988e1b4436a86d717522d044be82f302f601b43698bab0d8e2a741218241047e301c05c8045031608cc52f833120a1036e0ed8a3a816b1b4436a86d717522d044be82f3098605ec3698bab0d8e15442a580b5006204dc39386f7104a036c2c08fe10ca9036e36886d50dae2ea45a0897d05e6130c0bd80b5006204dc39186f10eba1cac623838f0716314c06d82092106310a06dc6d10dae2d044be817b00da1b4c5d5818b0466297c19882250452098404d89490092021c4d284ff029d02d61be80db071e094c05a40db988e31345a086d70da2243c0f3823d01b62ebc02280170ada08cc0d681d303721d2c37187ff0bb2169462b40db813a00fc36886d50dae2ea45a0897d05e6130c0bd806d121e00c400980e3026e252402d805d0e4a074c1e486f303721c2c3a780db0dd6114c3d083a883cf1b4436b8a9d016a02e604e86d10daa1b5c5d48b4112fa0bcc261817b00da00c4071813712921c9412d86f30e16036205ac04504660862022cbc7188e1b5c368838f0716081c62181d5147500fe36886d71222011401f8027004602dc05c8b73016a31342198c4f0432022420340b58da21b5c0228b4112fa00fc05a89dd01722dcc29080b7153a0d54013801b004a2ebc2c08023013a1b545d482f3098605ec3638b570c42194c40d86fb0e660592020c27f157100fe36886d50dae2ea42aa8391071e03bc020803f0e1a168c63e40458da21b5c1c7837d1292079c5a8803100360074010801f008a2cbc22d87090b022f541298a9c97ab1b4436b854306fa0e440b989dd0daa2ea45a0897d05e6130c0bd806d0d8e096c05280e1180e1c2c5ab86f30c42207c32947098da21b5c4a481e716a20114597845b003e00c41c7838b0412062c36886d7168225f40bd806d0da62eac1198a5f0662098411280e10eba20cc3844b5183ce1b4436b8949168225f45a8902d165e00d48298bc117aa1b5c36885550a86112c21d8b72a0a7002c36b86d112221b541c7838b004600943da8bc7040e2d5c2b685730b313e9e07a8fa6a05b1b4436b8b4112fa25240f38b510aa215541f14b55871e0df40e0825296a3002c00286d70da21b542a18391071e0e2c1be802b004e00b40b9820f040e27742ba856d16aa16645ca8649020e2dcc0538c0683cf1b4436b8949001600145a0897d02f601b451d803304ca40b422881e70de61c2c07080d908a602745b9864916a1079e13280330da21b5436b8ba905e6130c0bd86c70aaa15443928757103e04dc081905307d216040f38653036618845ab50538016001436b86d10a860e441be8649004e2dcc5e08173014e2772816c6d10dae252451d8265168225f401986d517520bcc261817b00da15442a1839106fa006c00e802102e6277481680e10e161bcc3928137020e12c45ca502d8da21b5c2aa854308a6112c5b94fe18bfa17fc24a8b849f4f05544d24be382f604e4070872510421c2a5d7c5550aa20e3c1c5820f07d211425abc6d70da215442a1838b06fa12dc16e8b950212010a5aac6d70da215541c8838f077600841db8b7301de2cbc4a48035014e2f025a8c6d10dae15541c7839101de25242a8845b07c62cba5a0d089159203cc56a8b158dae1b44488801095c720e43b84ad58aa20e441c58013028d2b261c8838b0aa2050a563c3cb093a3342554cbe3079a333a46dc58711b529be66c843319dd26565378a89074a2a523d2c0250021054619981508edb1db43d28cc1079e331a4a1ccbb18b60e2c1be82dd1a0e0afc021470d8dae1b44386858313291c3636b86d112862cba37ac6f50e19298641c8732949b1b7c3ce83a8902720ac4094a178ade185a508c38f070a024c11d476d8f4a0f543b6479799ba1274681409b8dae1b4c368809b0f2e2eaa4cdc0f1129126562c48a3a92ff15bc0d7497199a2104c67a49438b0a284246dc03717b523664bf862712f120263138b948fa714ec32a90530fa51e5e2dd8a6081371b5c368809a8edb0f3466c44518dae1b542d186d1175225f451d8b2f0b1200e45ed409b8b6e16f452f40498da6026c024856b0daa15442a585f503d3123430a404983d21b443698b570092236c36a8b550aa2152c1c58385056e2a942478aa912e22d04154c6011fc109163b688331039022e1d0909b032501fe36886d716a21b4c5ab8385071e07a411d8a4d0b723202024c09b03d21b443698b570dae2d4436a854b07220e3c1c2807f011608ec52685b917fa2f7c0ac899b00ea250c024804b0b45022e03f809b0b0207a436a86d116aa1b4c5ab86d716a21b1c2a88391071601b40098ac917be2ebc0a385b912e2293426182f3010219544a1882704d2117407086f90e2101fe04d858103d21b543688b550da62d5c36b8b510d8e15441c8838b070a00c4122814712e2130c179808b1286020403f8a4d133616e461990a701ea17f4563408b8daa1b445aa8391071600c42a88245028e25c417984c300da026c1c781e90552285c10385770b0223643698b570dae2d44134845d006a2c542cb8451149a022c4cd879715521cb430080f5186d1e5e1c281e90da2236c1c582b70bcf17d42b444518d8e16e411585e7199620241ce86f30f2e207c37586550e8618040c9424580620e3c0f486d10da62d5c36b8b510aaa152c1c883850476) (ReplayFast.packedGroup 6 0x1160228048822720d43ec873081b715d41f540d98daa1b4446c409b8be215a2027d07f00aa013c024809b1901035e2be825281ab0e54221840a81a71be439c40b5807e1b543688b0d0b0a281202ac38f070a08ea020c03f0daa1b44598894b11b628f201fc6d70da2152c1c88385007e01040ac89a4808b026c5fe4041808a040c01f86d70da61b442a1839106fa05bc4ee8041173e14645f880b512fa0414021805501ea2ae40698c8d04fe1a3a069c6d30da21b5c5d5867704fe2c2a02ac6d10daa1b5c5d482f309861b4c5d5833309fe05e401f86c70aaa0e441c7814d0e561bc439187d1027214ec01880d71335010602281030da21b5c2a883910716015436886d706fa150c0228103072205bc4ee86d30aa2152c0838105172a010c02084ef096618e434640b5808a040c5644055828625f2020c6d10dae0df42a1804502060e440b789dd0da62eac36a8ba90d8e15442a584c305e6041c0828b95008612cc27786210cd60154300804080ab0ccc27f869f214a1942022c045007e013e2aa854b08590116022803f0dae1b441c78385009208ec52f809b00f62ff2022c03f0aaa152c21680450de2013c02a85510a96115c05a803f20fe2ffa05ac6d30da21b5c5d5804906660114378883109fe1b1c351869f0b4e243c48884170aba1f7c36f87fd18f2101c21785d680ab012400a88310da61b4436b8bab066613fc36a8ba90d8e2e142ff84bd0d4601543e2872b09fe05e40a8841d0911015636b86d1122203dc02a407f8136012202acaa512f9013e36b86d1008a1bc402a804f1709015636886d70aaa0e3c1c8803f01e2252439586d3175613fc0bc854b00fe054403b805480ff1b5c368855107220e2c07b814712f90156216807e809f15442a5907f0929011636886d702f200fc36a8ba90d8e15542a8854b07220e3c391881d008a25f426182f3026e04d401880f701e22e144a48035165e0fac24a85fd0b021952022c55107220e2c0a1881d007e1b4436a86d717521b1c2aa8391071e02d45ca84bb008a252407880d900a6015451d85a305e22fec0698652808b1b4436a86d7175202d45ca804505e2035451d40458da21b5c0228ab9016a2e5436886d70d8e207436a8ba9097615441c8838b070a051c06d8015009e0adc2fe865481b71b4436b8911154903561c8838b0aa2051c84486d10daa1b5c5d484bb0fa21b4c5d584ff02f224443638059009a2cbc22d853b0a3a27740898010816b1b4436b87830da62eac19981790daa2ea4363811b022e047c08e89dd00860b9c1a883730da21b5c39a8179007e15542a88391071e0e2c0a380b5129203b404e815e816b1b5c368891104ca28ec0268010808b1e0c39a87230da61b4436b8bab066605e401f86d517521b1c2aa8391071e0bb4022897d016a14e425d84bf172a2cbc564811b023e2774021835106e6059c04e80ed1292035436b86d10aa20e2c1b7826501a228ec0b3805913ba046c81c40d58da21b5c36a8ba9016a12fc59784bb172a14e4391804512fa0bb43c187350da62eac1998179007e1b1c5f6811b023e2774021835106e6059c13280d5147601645de40d980a6015438640d38fa21cd436986d10dae2eac27f8179007e1b545d486c70aaa0e441c78627008604644ee851d0a76058404e80d301da252205ac6d10daa1b5c5d482ed0da62eac30086c7103a194432a8723008a25f42a883910716051c0a1804f016a045c08a8b950c4e010a027c04f009a1c3205ad089162901161768179098603d409a403f8da61b4436b8bab0daa2ea40368b4112fa05ec26182f3007e2ae402284a301b5011636b86d1168225f40f489dd020e2e5408180450aa2150c1a584b2807f1b4436b80b5007e24445a0897d008a0d2c00880f30502036411f804288a3423c61b434b8daa1b442bd82d50bf2190a154c80b0eb108fe36886d50dae2ea42a8854318be12cc404422990421c9205ac6d10daa1b5c5d48b4112fa005c05a85fd05e6130c363838f00260e2c11482110b02195440f86f30f0a206c37d87710e5a07a44ee8045036608fc021810506a20b0205ac6d30da21b5c5d586d5175215442a5838b070a02d20f4c03f0da21b5c48882410022005c5a0897d0da62eac36a8ba90aa2152c1c5838503d202d2120c54307220df4079816e83d317d483f86d50da615442a5838f0716004c11482110ad607a211fc0450da21b5436b8ba9168225f4179817b0da62eac363827f037e2c2c54e832706960dcc12d82571292020452f422980262d0436b86d50aaa1544228907d07c615d42b5859a81b7269427f80f502a2290c09a40b98f0a0dca022c03f0dae1b4448880b913fa1b4436b8b4112fa011401f8911017200443698bab0daa2ea42a58391070a036455c860101b63e9c61b40db9682011436886d712fa00fc48880b900221cb406cc6d70da2150c1c8837d0502010c0b7810513b902e636886d7168225f43698bab0daa2ea42aa85510a960e3c1c58385002e004c103845120fa0f8c2ba859b0ad602d624a82b7170a0aa455c4045871e0df405c8253007e02d436886d50dae2ea45a0897d05e6130c0bd806d071e0e2c04e80450062004c07181371292016c02e872507be1bcc104870b046603641308a5e808b00fc05a86d70da2244402280170466004406d85750ada15a40f3c2870361))) (q (q (ReplayFast.packedGroup 6 0x15542238155197e318467b849f210216b4513415582aa25247c987510efe20140ab87118866127c62741578ce61b4c2ee870b0e4a1c420aac6d70da21cc43928b0115fa172c5794045808a31c205bc8150ffd011664480450a8603cc4d38c8d0cf6154425786d1016e1cc439286af160102de02280f3050615442a585650da6157c36a8617091e150c25786d1191a269c357805912862de43028ab080ff0afc2508ad6808b31c42a1854b09de29ec2bf85670aaa01148188409017e2994216407b856e0a52022ca7b191a150c2a584ef0afe154425783910aaa0e142238a9d152e084c0228a65000a02dc0aa8090808b1b441c885550a960e140ab842900fe1abc2198a51133a011403d8048952f159c2b28a96953b33d421984e316ba269c0118a65153929ee638857f0a8608642a884af0ace32346448c690d5e29ec2b286d107160df4011801b05ba269c14a86df008641c4516c1b514592aee414873b032128fe36b86d119ea10cc2718a3e9573161c5184a9d997a33d460081890b5e138c0348fcc952f0e2c1be821b05320b740118a7a95273e543c84a7b802229945334a6d8d5e1a12535c5b7009101fe67a8cf10d5e01fa534c5ab1f5d299e1c783850476066400a8fde94cb159c008838f0716004c00b82071fbd297e3ef87e2948b0f240e985a2948716245b74a3f9f3e2a02398c6d30da21cc457d4a3b8d0a3e8c4164a378e6a1eea517c5ab144d28ae23c8ff30fc5289e0c48fa8943710bc8184a078dae1b545958b9b0b1228ba46dc6d70daa236a502c18920f127fe2b386d50f6a05444ff89dd0b0e161457549fd809a051a4cac9a7132a33924d3c49d134d27ee0c4881e93f3159c26d84e3081630624f8cb75150a17345b747398dae1b4439c8a7e93df08f483c49eb959618945b049cf8dae1b545c9862515b125ce2a8854b091e0e441c581430a8612bc6728c3918be341c242849f139e2b4c082897293d315f40ce82d3038620c424e899589423132418c70d106217344a6c6d7132906762b380110aca157c36a86d30aa2152c1c58385052a07240ce894c93cf0b4c09649dd8e1a1b5c36a872b0ce227fc584858915d11cae36b86d50da61caa4c0c6d70da606d42e68a390cde28ba3c1c9810e1a19bc35787830eb1269e24f8c5e934b150c2a884b70da2336467e8c530d5e129401f8a950c62173c40c899ba04e0eb241ac5430aa212dc36b8ced19fe342c63084a5106a26565139013164526064c0870d0d5e1e0e62f849f19c91c3636a86d1007e1c343c185871661260636b88d90d5e339423c87bb10561e741d683ab0b96404c513497d8d0a40ac23c494d891a185415b494b90621b5c36889490f4210bc1d289950b9629aa4a4c49f188d1e860de874f0ea21f343bf87a1100a0ea42ed85830b0e28da418c6d70daa20c248bc5850b0e29b2488c6d30da227c44f7866f13d1236e54c89eb0b1229aa46cc6d50da200fc5cc8585145920d62f08d0490632a4c4f385851521207e7fc847890131b5c36a880915c22b0c2c28ac490131b5c36a89f913f6160c4f947fd9fd606ea3f3c01502c11f1656c89f70b0a2b6a3d3ca1b143a160c50347838daa1b443868a3c8ee31abc2ee46df8daa1b4436f475d8dae1b545428a830b0629a23acc6d31456404c593473996ca17345af46df8dbe1ce4312862314c91ce636886d50dbe010c3138a948e6b20ac3fe47338b0628a2398cb8f0ce22e42396c7e70ab91cae5d38a390b122cb2393c6d300862af43378abe8e4b19f433b80588e471c2c5b687118ce22daa387c43319b91c2e36986d115ea2be43378af68e131b4c0248aef0cde2bb237dc5d50b9e00fa37cc18914f51bde01f85cf152d1bce5a48b470b72291a378c0490dae1b4c59b85cb148a16e459d406594d22c6c2e68b1680c7019400280628dd709d407646e38a521b1236fca671fa62a4a351c5d90b0a18b21f3c47104fa03ba1f2c3e50a9e0f9a350c3470d5118e623485030ab105660c081588b2b04b4093801d05fe051a244c3330d41115e2fb811a86df0e1c1bb80d6847f008c0614161803a27f202cc3850716152c2a883910da21b4c48b8059047e0dbc4c0849502c2115c5c48159134e03ec55d82b7002a2a921b7c45700b21b4c36883910aa2152c1c2849502c2056424441618da61b441b784a302c10dbe009801706dd05864d380590da61b4448b85510a9612545c4845701ee058222bc6d30da201642a8854b08ad14e680d81ba8a43093c10e4489971203dc4d3436f80b21b4c36883910aa2152c1c58385056e051c1b784951576260461b80f9171108fe02c86d30da215442a5823f08af30dc24a8c2b09022e2211fc6d30da20e441c58551028e260402c854b094608fc4d344538e221e343d3423f81ee08fa1b7c0590da61b4436a8bad0aa2152c1c58385056e125455d860317110bce6808c9f054230ca11fc495171107a63ec870e81bb09a422e80dc82c32a944c0405980b22b420afc49f18a505462aa855107c105360098010826f087c04c40598ad61b4c36886d5175a00fc2aa85510a9612345c481350b0616145998a3f07d6016402b803113022534134803f08ba1b4c36886d5175a0bcc25e83910a960e14027806d17c603dc0aa89a6826b30c42418cc6823b17c42b5811b8ae615a208cc5950ad104562aa85430891) (ReplayFast.packedGroup 6 0x27843cb89811009273e3f389cf1a0927a62a88543095e1b4c368873915122a1c540866f13c125ce2a1854b09de154425786d70da208f439c897313c1236e36a88da93c7173452147a78dae1b543d347c58dae1b543e249e199da1274685473b8e7632f24e7c6d70da62d7c5b185b9149d269666c849d19f9252636b86d114fe245e54885cb15291b9e022809d06fa0e3c37382530a86155422585730aa2152c7ff84ef206225f448b84b10e6626944d34917808a1b9c2a18555013a112c2a58fff06fa0e3c129821d09de40c44be85650daa1b443228f91122e0b5c13f89491502298c4c08d08929325241218cb09293090c4a449a78a86152c27786d70daa2a0c5428a8113c626042c28cfe934b150c2a584ef0aaa027422586d70da2090c6588cbf087625ce4c08f9e922f150c2aa809d089625f439c48db91b6245c4f6858313c11b9e3738ce5008a02742aa854b0a860e3c1be8fff1a16112c12984ef206228fa3f3c54b0a8613bc4ce473b893a32c2399c567071e0e2c10487e7041d067636a873303391b9e2a88543095e011404e85670abe15542a5838f06fa1b9c7e78fff0afe112c1298219043a08cc53384ef206209044b98161057209fc39d897d0e721e5c4d28cb119c2090c53149a5991a2aa4357869700b125f621c843b19a9090604e837d071e094c1c582dd048125ce0798045013a15941c88551052a41b42ca494d857e30fa41accb1057e31323c3c6d10f0e28b463447878daa189463481b514511b9e022809d071e0df412986e68f0732fc15f8c608dcf15442a184af008a02742b386d70daa0e441c7838b06fa0874817906d0dce0ae416e828904fe15fc39d83c90b46081c00e8161009a049239dc5430a9613bc2aa8045013a112c81885650da6157c36a86170e7632c466a8ce1048610e4531473b808a10ec634824312851cce36a894d20261cca373c5430aa212bc02282418dbe090c63440458aca1b4c3688fe7008906764a68b250b0a282a06cc08d0859022e0ca807f8aba422c39d4055830e022a022c54b0a8613bc022857b0afa15442a184af0da2155402a8c23182e112c61089f90d5e12745c84055808a15ec2be85510a8612bc2bb824f004a01540ce815105a6070c41a807f0f0633f203fc19d05a60ae42bd857d0aa2150c257857713d2269202ac21d008a15ec2be85510a8612bc0d985670aca157c36a86d3000e0a24141824101e6185c55289730dbe01542e686af139e127467640558da21b1c02c803f0086036412e834f02f60b94123876710161e1c3bb837305820cb40848ab0808b159436986d11fce19ec02280552062110c6054055991a01142bc807f0aea159c36a86d30b56260402a8c2119fa32f43da818912f61b9c683897d061619c44a58a330b0a2e82373c1890aca41fc373497d82be340a02ac07f008a260460586af0b5615d42b386d1004e1ed4008897b146a32dc4be89a704fe086c0d18c9d03aa2f6c0098054934f1b4448380590aca157c36a86d30c2e2ad47fb8cfa92fb1abc2d585650532010c185845112f926062718c7892f71b54368803f1746161451a47278a96150c27540b58e4e1c9405a44518daa1b443578627174502d636980430e4e19c456f407f808a31a42ba845118fa15e433d80f307160df416e85430aa212cc05a897b1a1601fc630497b9296178464046e78dce32924a5c6d70da600fc5ce8671160502d62bc821b0aea159c2b2855f0fc6424c6468725016a24463578c8888a315d463e85750af219ec2b286d30abe1b5414186170aa2152c247839101e60e2c0a187e308a217844888d0488a31b5c36a8b9b16f625ec55980f908a124463688ccb1a06340461984870d5e2dfa3f1cc8d0aa2152c24786d70da632042f0803f0d5e19bc61c8d07090a2e0a022c5650da61b447f380448f4316947ed463f89b611e2022c0451815057e2d586970fc61a0c81487e0808b011463841558bc23372022c5430a9613bc0228155191a15cc0a885670f6a15442a1815f092e18fc25887a1129624442198c789297159c01183910aa20e2c8188409018219d40a38122922316ac418ca2718d120162f08b668f431b5463e87111222245c46d47118e1a20244c08c6882bf15cc0a885670f6a1b54368864505720b5c3889031085e1e8410e8157047a25240af894313fe2774392858315711e8636886d50c8a0b5c15c85730aca09fc7c88805129206242d5815f13de16ac0c487a10daa1b4441889a70b9a01643868ba312962ad24d3c6d70daa1b4c5ce8a0715662e6c4a5c60119f520c6418870d18f920c62e6866f0e5631f2402c6d10daa191415c85730eb208f43b68cb7197217844a6476da03a3e4a3acc83118f91c461be8543072205bc2aa84470eb225240c485ab0eda08f43888f930ea21dfc40285ab0daa250c63e85db0b06161c50e476d8aaa150c223876d00ca29bc37d894a80cb1b5c36880648eb315542a184470e62267453787590e1a404c3378a24933b1b4c3688b6316ca19bc5ae476d8196006c3b647318da61b445948b210cde2c9a0aac5430a9613bc02285730daa1b441c885510716001c00580f3028612c432282b90512087411e8155206210bc05d8731128632fc4a481569287405c7c94731879201743b641578da61b443988725160219bc57f41558aa2150c258854b09de)) (q (ReplayFast.packedGroup 6 0x102c2b485510a8612bc33581510cf6055a0a8c3970cd601142aa854b0a860e3c1c284ef206210242258151049e00943ac821903a2066c144823b11c70234008440b8f6a231c1cb85430cd61554471821d049e112c33d840a91c701142aa854b0a860a2c277903108962366127802503a1231e2a88543095e01141c88555088e20bc4ca802905a603cc0e8812d049e41b2417c54b0a8619ac27586d1133a10cc67a89810d5e2e423dac5510a8612bc0ce838f071632dc65e873b0d5e1ed446c864f041241fc65d47e7872e15a23dac66b0daa1b4c368854b0a862e5c5cc866f09de2e323cec24f004a15a43cbc28b03a106760ce8725a00232321d2c4ef0815067636a83a50ac20114368819d0e491c2e1298218833b1b541d28561008a1b440ce86430c82125c15c81890b561e5c38583ac8f2f16ac0c484588cdb16ac3578a3a833b15442a184af0cda19ac1d28563036615542a584ef20621024217844b081a054463e819d132a03cc3da870d0d5e2b1c66889350e6342cc1ce419d875a1cc43d1901f036606241c7838b202606740dc8209047a066c10c466d8daa0e942b080450da219b4392c7250c8619042a885431f351c9633581548cdb15441d285610daa1b44022866d0c82150c7cd86428e171bec83c466d83660e942b1872501e6152c335854309e22604336897d14de10cc67a8c190d5e1ed44bd466d8aa2150c2578555088e19ac36986d10fce2db45b589a50cda1c2a392c5430aa212dc2a5866b09e2155422386d70da226044ca899d1722172c5c5470b8dae1b543688b6d16d22d9c2c285cd0df119ce38587250ce50e961d28723808a1b5436885510a8620ba388c69719f519ce36986d10e4505566728cd919da0554357803e874b15542a8867307c240042a58543072e13ac36883a519ca33b4357898112110e962a58543072e13ac2aa84470aa212bc6468981118e238c1d288f68ce731c40d9837d071e1c44800821d04a608f42a1854b09de15442578797081610bc05f80c10ce6342c4f088170eda03cc812467383661c44800821d06fa0e3c12985430a9613bc3cb840b018202fc217823d0aa212bc3398157132a26940798151025a1ed415c86f913ba161c4a147978a86152c2778551095e32344c08157129626942f087968f0f010c2e68ad88e2331c42a1854b200213bc022856905160a3c2a884af03661554388878708160864217844b047a02fc06087b5025a05444ca819d102e33f23c3c711200201142b4828505160a3c2fa830b036606241c7837d191a24fc4c0823d04a61ed40d585ab0aba1f7c3f0882b102a1d2441681b90d063f2c7e386970f2e1c3c51747118a86152c80084ef008a15a4145828f03661554109878710561e7449f840b085e41bc1d483ad0f6a0f244d289e10e22236a3c3c5430a9640042778551095e06cc2aa87df127e102c83787b514d2342c67f89e10dbe1e1c3e2493f8a86152c2778551095e15542238c8d147e1b7c37d8972926f00748484935875a2b1c1d44675871e0e2c2d08675040d24960c3808a922f12941d6482f8bf23e7432145a1808a1b5c36a85550aa2168433a83e2902f25343b647e393fa00423d3c9bb014e24d23a8c6d50da21d447e880428ea3188c3148ace8e730e442aa838f01de004c0764733937a029c49b46e78c9e18ba1dec9cb014e24fa1dac6d70f4e0ed42c48585162d0ed636b86d516de161c58c42418aaa152c0dec23308590656400881682bf061c0ca4065900220ba022c1bd0dce15d42be838f0ace019424b8045013a0df412982190abe1594849821d061615e47ff8733048231a467e8d0b1a0e340c0c487e302bd06f60de8045013a1b9c2be837d071e094c2bc85750a96150c7ff84ef20620ed412189a7087233bc67b8cf50d5e26044bd43b5996e32f46598cbf09c61abc4bd41bd808a0274373857d06fa0e3c12982190aea0e442aa838b07620ef40de8209041e08cc0cc80ed13c506f6022809d0dce15f41be838f04a6019424b85790aea0ed40c4824311b633f436f82b9037a3ffc3a88cff0efe16ac39643b5996e32f438686af205e32fa032c045013a1b9c2be837d071e094c2bc85750ace0e442aa85510a860e2c10c8065076a082410782330332008407680110e7227ac21789248e730e4483643b580ca10bc022809d0dce15f41be838f04a615d42b38739076a1bec21c88db19de102c7ff867a8e730194022809d0dce15f41be838f04a61b5c36886fb122d0196022809d0dce15f41be838f04a608642bc85750ace0e442aa85510a860e2c0328209041e00541198021002203b44f4873913d70ed4259811700b927a6022809d071e0e442aa857d06fa094c10c85750716082411980ed041e008400a83b113c701742b38aa480cb011404e86e70afa0df41c782530af215d436889e30e720ed40328cb719fa090c544875d8d5e3f5a032c0650dae1b543ae870c93c7011404e857d06fa0e3c12985790aea1b441d883b9033a32dc67e8243152a1abc7ff8cfe8ebb1e9c4f1875c939f27ac5b24949809a0842492c949100b02a405889248dcf15442a186e70af612bc2aa8045013a112c2b28fff100a08740e282990cf603cc818897d132a1f9c64648059ffe15442a186e70af612bc2aa8045013a112c2bb86d70a9613bc818897d12e627a410989cf134a) (ReplayFast.packedGroup 6 0x2ad67de882089a313440a14ab384ee17b2558c1950e992a562bb8a9495530ae40dd4aa5879a35124f5c4a113d52a7624e83aa952f11941e14a9583e20732548c3d50ffd2a261598294950b1b6c47b4a83856a25fa540c47514ff0f2424b83c494f742641d04a6f8dc228b43d6881694d31a4434683670dc5299e1a086aa94cb0bec3324a63873a426c0c84a51847a074c37c4a4f87960e72521c497075528fe0ed81ba902f0f2440b4a3b8fe22b9a51acfd913d128ce7de839c8f7b11d43de87b90f5a3ef41fe8831073528be1e483c2945315dc5144a2d8db60e72514c1f7059a073a513c4650bd9287623d89a48803100481a847693ff17842c749fd83e607324fccee3090a384a4f7c48508e927b62f9856b0ad127ae15f811093d307540c849e788b2278e21983ac93c30afc7c943738e6e0dca3bec1950fc90af639b877c85770af415d877093bb11641d549cf88262b924e5c4c90cc926f67df83fc9377038c02f49a787aa35024d2c8150ab9267621a83fd1f820eb24cac3ab12fb403423a49738d2a17124a6c4810741252e2418e1892870ad40f6897e927f11ac0774937879a0eaa49ac49d094239e240bc8170785244624084851c49242679384831c5d23de20984830741231e0ef81909073074c0c84835892e10bc1e34833890a1e3423a87c10e8520c61e4842f078520be241880e905b033c381c6e10e0601f2415c7930fb61712414c48108e9177e34a85df0b7d208620983a0902f10bc1fe48158f8211d2407c475101b3ff41d0480b8be62c12400c3fd1f7e0e6a3ffc41307391fd62fd80f305311fae14d815e8fd310d41d647e58c6211e435684db0d251f6636590a68f9b0bdc82c422b8d9608aa244c6cb09111dfe17e903c8cab1b3432a46538d9a194a0a7c179029d1ae636486b88ca31b343284191830e06420c9c1870325063e0c3818e81c305f4070413982f604e234fc6cb0d3d1cde3ec873680071dfc00147218efe1c8238cc77f0e311c063bf870088bf1f3422f471f8f9a1c7a38bc7cd0e2d1c163e687048ecf202c3b3477590421dd23e4c8330f911dee419877a8f8f20e43e347e19002203a38ac8010e291f6e40a87f48e07205438147d590561faa37fc82b0dfd1f46414880c8f9f20a43f4455d8fca157229dc7db0a751ede3ea853a8f131f4429d46ed8f9e14ea22fc7b708bd0dce3c4837280071bb4001416382ee058a0b2c17702c9037e0be80de837706240dd41b7831206da0dcc1890371059e0bb81668dc71b4437147df8daa4112350c6d30d411bae0c286ea81bb05f406e47dd8d9e42a23c6c18720e91e2e00b8b0e8f0f1b4c81d40f1830a03c2075c18501d503a60c280e881df061407740ed830a03b20a9c18102a5101e1cb840682e705fc0b9416f82fe05ba2f6c6d70bd917ae36b85ea8bd31b5c2f443c5872a0f121e0c39507810f0e1ca83c2828f060c0a341438306050a202c397080910261cb84088d571b4c35546698daa19a2362c6d10d89199e36a86668ccb1b5433246638daa198a330c6d50cc105b60bf816c82e305fc0b846c38da21b0a360c6d10d811afe36886be8d7b1b4435e46a98da61aa2353c6d30d4d1a9636986a487cf06141f34785868641323c1c3730f0a1d5e41087568f031a54348477186e614ec82a878a8ec3157455d87dc8e771e041b9472586e61e343c5472381c6025237bc1891fc91b7e24e87248ceb15747cb87fe8ce716ac3b845a1847a0872228c7510df61b7a1d2c8390ec10e463578cf682a340040a8419d9f4a1cf20a8c72302a215542a5854308a206741cb83a5008a0e442aa838f0ce50676228819d19da339435786d10aaa152c2a1844719aa13ac49a84e3182e2db412786f6874b112c1d24451833a33b467286af0b4203cc22883970a86054402286d70daa152c277867508111686672838b06fa0b7441a804288a30674658818919da339435785510a8612bc2d586d10aaa152c2238cd509d6138c5c8890916da11444ca86fb01e616840e98fec8b4305442d0804919ba104c6604539831214e20cec723033a150c2aa873b0896152c3a488c71919067639d85430aaa112c2a5819d0e930e5c1d2473b82a201141c88555071e1cec1cb87490ce7093c01288d90a4208640e682890ce607e400880c3010203c23a4c73b072e150c2a583a50e760e5c2a88543095e054402286d70daa152c21784ef0e9210244f087df197e342c36b838b06fa0b743c18787102d1d2639d839702a2011436b86d50a96150c27784090e921f7e07986758b421f7c2cc856d0ce91f7e2aa8551126e0f8a3a4c5ab132a20c239dc0450aaa150c223819d11b21f8c339c3910a860df447b419d991a152c2a184eb0aaa111c2a884af0e7620bc2d581890aba1f7c4158749033a19cc4c086fb08663e4c2288cf4833b1f8440a882d0b560c2c4c089110d09055610f821a82a305440ce8cb120020d2c0aa493599da1b442a5854319aa13ac4be84e316d923de169816e8fc7093c01280ca8f6b1b5c3698187192241fc65d8cb90d2e178448641518e460542392c4e3202105460a887248ea31d4436a86d1139d1d6601489e68e77152c2a1866b09d61544257873b196610cc4ce440b805204b20a8c5510a8612bc022839107161ed4463839702a2265401482d301e604a43f181ce82a301143da88c7072e)))) (q (q (q (ReplayFast.packedGroup 6 0x86c204830b09b61a0a40fc24119022a6c2f0803f0d5e19fc10f85a5008a1a5c2de87b51a0e15bc6688ca5030e3e845738151016e3ef41ce8219079208f45b583c3085e41723dac5e1007e19bc2d286d5008a1b442b08641092e0d2c40f81890f6927ee2b080450da21b543208497069627ec65d4a9b848219fc6408561008a1b543688c7d0ad62a6c2dc86970b7a00fc66786af1a0e190424b8c0a9537090402c86af0a9631f42b58551091615b433f8c810b4a1b5c3698a9b1a0e33446528481030e2e0c57385bb18852a6e0a88c810b4a158402286d10daa190c15c8c7d0ada15ac33f821f153632840c3834b0e5a33945708b2e95370904335854b0a860d2c5cc8748950f016436b86d315362a1a5ccc67f043e2b842a5856b0aa2122c369838f06fa110c1298b9915192b8611e82188cff09046408ae1148a33541208c8115c2016434b8a450ac2011436886d50cfe190424b856b199e302e4178c3682b73e4c0ad823d01952b8666c82410daa011436885610cfe190424b8c810b4a0d2c6058ae10b8617142f08697129b2534672ccb70ad632ea4a6c18912992b8657087f6981719fc1a5815119b21b5402286d10ac2190c15c82411902169426d866f2062171422187f31f2a31a47f48c0a99b30904335854b0a86103451dc4ef081125365708b1a8cff0904640894d081a10244a68a450d5e169402286d70da615442a584db0cfe341c34b8a3b0ada33442458ca50902061c5c18b1b0b9a05445b08b6b151928ee2d286d70da633f42f085c1121a28ea33fc6d50da615442a5856f194a249414d867e948b00fc2db8058929b169436b86d5129a1abc02c869719aa15ac2b68ccf1942061c5738fd91f7a0644522839c99ab00fc2f085a50daa1b4c388856f198e32740c38ae71fb23ef40af83a118a30a6c23d8618929b2534683856f194a061c5bc494d8b4a1a5c2e287f7213225346684711807e01642f0871096f316945738af50fe233f42e2856b0d2e341a120c6d10da6158466a868b190210245bc8cd9048231446854b7999aa1b4436985610d162de46544c5199aa05448188443071e0df4628821896f3061c66a8409081a40c421786d10da615843458c810b4a2b9c7d08fbd016e2de410f8219047a41746698cff074215ac2408d0896f3061c2d28af519fe15ac6698b791a11338614b821f0fd5336636b86d50aa2152c2b7856d19a6122c6848cff090217843278b8099ab152c2a1900109dd330601481cc996317844764c71879242346694c6183123fac7f44c53a0023412628c34b04a5313e250881e989b3f640af4c47803e0042621cfbd0741271e33789c6987f016c2cb805c8f5710d43d59084987311ec5a84c318faa280a615c02d0789306611980170359305e0228bec982b160448083b49133400444c8c8c822f045c0a14c018b4a090c37c4bff8bee12ca5fdc5550a86093c2244ba9802a2ea25f6c3950ad12406022838f071624025deccf70826334a480c3c30042425a44cc6d70aaa152c2a1866b113200fc5f6866f120210942758b4692032fb45de8899007e19bc33580450dae152c2a184f1120215a42fc86af12e12fb644c8bec97e317e43204bed8dae1b4c2a5866b0a8613ac4c08b9c97c7034c29d4bbd91321b5c3698cf1177a1c9c5edc4e317391c9e3358726977b33c42d78899007e19ac02286d70daa1b442a585430cde1abc68184eb11fe3f6c7f885f90c822eae24b847891332ef41e485830bc205442d780450aaa150c4f88449004e0f1424b8b29031222641278cb891331b5436888990b9a244a4f8c045175627c254cc045085e2eac54c4bd5947617125dec5e119e12ebe0c38760975b075c0dc4bab96d60f0a5d4c1ef03592e86150819295172a2c6678b99890212146154b1f8dae1b5458f8a090b0a2c725cbc54b0a8613b25cac1d7032240840dc47efa03e1fba5c9c29b05290536010814c972315442a180f309652e3e0c38b50971b25f41d64b8b885e0f1c24b8b858c7e40c2315c64f0c552de60c3855d213225325bad09b02bd2dce0e98b6d843e06425b5c38f06fa009c0168252902b205458d4b69892e20a25b2c48113491a16032868496c7090c0dc4b618f8242642408b5d16bf29fc1cf4b5d890211ca5abc02107892d463c7839e9683001c0d18296966700840084b31a1461e224f8ca990dae1b5436889f08ddf1bbc7c94b2fa03e3e4a595c4e308f12ca6271881e9537172c54d4b2783123e82592c1890ab92a3e2408cfa9517120484a4a7d8dae1b445478a8b0b9629f2416c06710592c8e61d86af18712c8667f86af19f92c6e2e3855c963300b41034b1783222c5639e8b0f9f2a06ea526ca030faa16423d5ca4d0f552c3638087a2953f07bc5854a998df61b5c36a86d11532172c54f4b0b803e073246dc8db0df60ed2584c49f105d2c161e58730960742cc1d447318e620ea2580c3cb21192bfe1c7838b0422004c07184a301252bf617d866695f709c42f64af9805a074257bc36902e12bd62f08a3b0b852bce6098c150ab12bae327858c95d319343174ae18f8211e256fc49d07592b6e097806095af314c628839295a71a7c851905e95a3128423a4ac9857e06ea563c2b91f252b1629a817095870cf4135839294cf1a4c346850514cd2afe209882e957b12043044abb9f2a06da55cc4811c71) (ReplayFast.packedGroup 6 0x152c21284fd0ad60e442f085b700921d7427e83910bc215ac2db85550482152c21280490bfa158402286d50da61b443208b97092e1a2c67f866f069625321c8c3910da21b4c2b0868b09b607742aa82410a96109404584fd1fc61064218c41318d9106636b88d302410e4601f856b03ba1554120854b084a022c0a884fd076a3f8c36b86d507222c8420c841b84823f8c357866f194a25c40c38120872300fc2b585550482152c21286d70a8613ac1c88cc719fe104c3378b468723152c120854309d6158402286d10daa190401f8555084a3f8c36b83910cde10666698bbd169a284c20d858907390e4636b839116cd077627e824103ba400c67b869719e615ac3da8cee87230ebc50341dd89fa090467a81dd0ad633bc2f0803f20060e420eec241076a3264661818709fa3f8c36b86d5143906361208fe30d5e19bc4fd8d0682433f0c1fd408b84821b5c36985550a961094045804903ba172c5a7408b811615542a5818d087210bc0a884fd0ac601142a88543071e0e2c1c2837d0826105c5798cc717ea009c46d907d078e0fac00880e3018a04840b741dd89fa1554120854b084a28841da808b031a10e437d842f02a23f8c02286d7071e0e2c1c2837d142629d44698b6b07860f2420c81dd211a410a0eec5550482152c21286d70aa2150c0eb841b073a0774579441b91a61e3a20cc5550482152c21286d711a64234663408b8aaa09042a58425031a054427e83b50dae1b542c0856b0b460f7c1e4841b14421554120854b084a10e421884370df610bc7f186d7071e0e2c1c2837d0116410c20988d32119022e2aa82410a9610947f186d71fba10645098a1f0826022a20cc6d70aaa15442a5854309f62cfc53e8413083113ee36b86d50d8e13ec0458413169a2c6417884bd17721f4a045c187199e2c6430285bd0115106e21c86fb085e1b5c36985550aa2152c2a18059150e172c51c8b4f0826325420ccaf317a207540eec24f1959063637d842f02a213f41da8241008a1b5c3698bb5193225ec02c8a870b96147c5b58a3907860f24661818d19de15ac67981dd1706121c61641dd84820ed464c8cc3030e3f8c61c418d8dae1b4c2aa82410a9610945a7841908361b545d382f11fc616040ee85710a7611ec309839f156e1e4c0c687db0b8114ee2fe86d30daa1b5c5d380590d8e2e0c30c84bd05361f5c29d88250ca21adc49282210e49236e02283c316d6236a4bdc4fd048215542a5842512f628862e58a6a92f709041da8c991986061c27e8fe30dae1b544bd8a1d99e615c42d183c9211a16f44ddc1870e5a2b9c3a28fbd02be18141cf497b84820ed464c8cc30aaa152c2128187085e13f47f186d70daa15ac677897b0b7a284c5a68589211925ee1208cc3076a32640a88fe3048215ac6778187008a1b54369872d15ce24943a28fbd0536231c30c8bd708f60084517839e89fb13f40a846758cea19ca27ecc53076a327c4dd8d0309fa090467886d10aa2152c2a1866b0d5e016427184eb12f633e42b5848b1a0217fc5bf49f197f607324ddc187048233c47f18561008a1b543688641092e400c5948d0490fb12041cf44fd876a327c0c382411fc6011436a86d10aaa154443e856b19f213f46818fdb032a400468286af0c5a28f438682b903ae0fac65c8021039d161e01681ce89fb15ac1208fe30ac2011436a86d10c82125c50e8cf9199613f436b86d50da22e045c38a210b96161c5ad8f8d163d21f61da8c9f1996061c36b86d50ae234042d183c904823f8c5738fbd10fa0e7a1dac56f14aa332c68083b510fb121c61943b58ade15442a584950769205643e8a4c876b15bc52a856d19f20ed440a8ccb0daa1b445c388ef14422c6c2c39099073d20566808ccb0ac2011436a86d10aa2152c2c2864f1a06190424b848b090221d440a8a22876b29542b78d01048215b467c8ccb1fc6158402286d70daa1b442a8854b076a193c6818641092e122c240870f91da26921daca55199609046788fe30aaa152c212856f1a0215b467c8a9b082a2ff400b83b50dae1b542a1890b15ce1f3c2c583c907aa27c45ef8449004226ea1daccf919e215542a88543088e0f8438783b494ab09042b6856f15a633bc2f08a5519e6330c36b86d30aa2152c2458481170529561208cc31fc615542a584250ade33cc2b68cef0bc22a6c20e8bf90dae1b542de8a5d048215bc67986d70c0217fc7ee8aab034a295254dc6d70daa2a6c5a68a1311a617fc2c48b9895a71554120854b084a15b45698a8f998e104c0248a8f0ebb1d7467e4a8f8ac2011436886d50c82125c2aa82410a961094024856d198e15bc36b855109162a3c59f88cd10292b4e12086d70da6152c2a185e115a6104c597900319a613ac5ed4b2f882615bc66782410d2e2c468018bbc94bb08cc52e4ad38bc200fc2aa82410a9610942b6856f1fc6158402286d70daa1b443638a9b169a284c46982f10b122c445978bb918162cfc25e84fb15a6341c3288641104a3e3459b851f08621f5a569c2f10d5e1adc57a833104be2b4a605cccf08f62e663c7839a965f15442a5848b16331b5c36a8b4d0bfe2cfa54dc6d70daa1b4c5a78a150b0a2d4a40fc38f0716008458c468388ee1ee47f88fbd1fb619fe2da83a0848319fc10f82411902169436b86d31536178440f890d1f421f6c81485bf081a)) (q (ReplayFast.packedGroup 6 0x166c2cc81510056009c1d983b716aa10940d082411842340c4b88243087229c2120c38b06fa06cc0d082dd08a1010e0a881b318f215542a88543071e0e2c1be802b0042009c81c817301de083c12083c907660edc0d082dd00860ed46038bc11842076c15f89ab13ee041c4ac43b587160df40d981a105ba0ed43e283d903b62f9c15f8bc687b326c450c80a7125d0ed61c5837d03660b742a890390daa0ed41ec8c57178e317c2d481db0c4e20521ecc2bf021604245f381db12a50ed636b86d508722b344fa8585159d010e1c5837d0366068416e854302e61b541c7838518362b5c67e8751057e010c3d386230e650906013818918f209040d08497076a306c800806b19fe138c3df43b5836609040d083bb07230e3c1c58021041e236a120c02b0aa2150c25980270a8601142aa8449077d07767da89e88343011436a86d117e106363698049169219c438441178dae1b4c379408b871e0e2c1c2837d0832105c5fa84130831015e08b81dd011606340d085510b2e15541f5805703360254120839107b22fe21c8c2412002045c0ee808b031a066c0d085510b2e15541f58057012a3f8c0f7819f0ade074c63e8c85076a10642f0841307211066665841517f90ed602483b50bc2173420d418d822e0e2c045838f0b2e08440a8818d00a2082482482410ac601141a5821900222fec5c883c687af0b4c091418d8116045c2cb838b071e084402b805103ba152c1c290671421045e04581d30482045c67885a5031a087c0cd8baf1931063612085550a9610940a88241022e33c42d2808b03a601141eb8bf907b2326411181911fb2106440f818d078510661208cb303122b9a1ecc24119e215bc2b6819f198633cc677841d0bc20ed21ebc1510116090402285550a860e3c1c5821916d60f0c2248bfb0176088404a8017040d08860098722822f10c4110856d04823f8c04581d3008a15542a1838f0716054440f83c30892027408b8219047a093c05d820700620f5c37c8cac87af086411e856b07ae1be465d43d78aaa09042a584250826086411e8151074615b42c086d3092a178c20c83d70df232421ebc3d714962c4c4a08223097e037422983d8822f15541208543044215b40458151103e01141e18449078a10c47f18563071e0e2c10f8117086e081a08bc385071e08ec2a8838b01c6004c08b8010886f15b4120856b03a62fec21b8baf194110de2b6843707160e141c7837d175e410a21bc5550482152c2128413009212542e68436892b1554120854b084a15b42b5838b070a0adc1da443788261b54369888d14f229dc57385ff156910c6110856d04823f8c04581d3193e061c218821f0ec110c604582210ada15541208fe303a601142a18151103e0f0c2248219047a093c20dc6f9197101fe0c3860100fd0f5e30085ff00a90886120808b0aaa152c1c7838b07ae15bc21282090442022c12085550a86106c0a884491201106e1c2838f15fe08ea03fc07f03250f5e12085550a9615c421283d7151e33e220cc6d50da62d4c2dc8a4887af32140458571033e1554120854b084a06840cd8fe303a61b5420c8ccb07ae10c41e58583083633745fe8a9900d2105446a8ae48863158402286d50da61b44218864f1a06190424b8b65113a180446544318b222324618441b8aaa150c1e583d519ba2f7c480872308910f5e36b86d507ae242c618858c87af0f5c36b85510a9617fc300848b15550f5e36b86d50da615442a583d6883332140458571033e1554120854b084a1b5c36a86d30aa217841da8b2f07af2adc5d38603092a2e0a1dac6d70daa1b4c5a78b4d0c022a9a1c8c6d70da60e3c1c5838506fa334c5fa8697082e2d3a08bc11700b90886045824102a224040c6cbfb0431022e27e808b086213f41c8808b0b7617841da82411fc6326467781870ad633cc39687450f1a30b2045c39109fa17841da82411fc61b5c36a808b193233bc0c385a319860f24846408b831a01641c885cd09fa17842f2808b02a20ed41208561008a1b5436986d10d8e15542a183d703ba2cec53c8a1516a6235c22483af01820bc43208b45139a188c25d851b02ee0d6465286531036209c41b87250d7208845bc43d7831a090436a86d30aaa152c1eb842516a50f5e36b86d50b46063412086d30aaa152c1eb842516250f5e27e83910bc20ed464e8187176e063402c85cd0bc6022c0a883a304823f8c36384bf07ae187c7d090010f5a33fc1fd86b109be1eda1ebc6d30aaa152c2a183d9084a2cec53c8a15089202ec01b8940872306340458151074613f41208561008a1b5c36a86d30da215542a58ba716e228e417883910c4219041d785a3165a1cac25f8cef0ca6208c30f83d7084a2d3a1ebc45508260f5a1c8c55504821b4c36b818d00b213f42a58425169e25c43578b1083bb09042aa854b08490636045815109fa0ed41208561008a1b5c36a85550a9610940ee83910ae2168c1ef818d007e10642188b4d14262cdc1d783b31686188c6528be703aa27c465e4419808a1b5c36a86d10aa2152c32083af09162dbc59b8b59082617fc667418d87921554120854b084a158402286d50da61b442a885b70092173420c8641075e122c53886f116722cd410985ff0d1a063468444198b7216dc2aa82410a9610940248fe3083640046848cd3137632a21c8c5550482) (ReplayFast.packedGroup 6 0x7c2c14589830a06042c4878b0c26187c0c48c6707ae30f2311c3d71809187e0c48c670c0706040c2878b030615643018583802a160a309c18918ce0094014801f187a180e0c28183184a2f246048bef0262033c41e4589830e318a1ebc17f03060f5a2c1c1ef00b515660c2817f0aa115562a183a08aa3093c061454b881a0e822a1cffd08ed14ee24f90108a3f07540dc8a350e8d13f6232827120c113ee2be83c289d711b42f444df82220eb439087a289ab14b40a844bf8bf60a5a25ec35f0a5605ba25dc2b30525088607180130442024c1a19066894703c424ac26f0431122e31b8a6488bf0d24170905e88a7087410c833704ea08ea228c3450d5110de26b8307028d0ef613e80f08727076c2c887ef03750e4626b84cb0c890e3e26384d502510e2e2fa82b105250e1626b81428233165c08c412b8ada06aa093c127001604aa1bec5670ac6166a1a5c21906ba086a01fc03f15850bce01f8638844f00fc3bf4151807e156209ec03f072503660098023027a063205ac49d074d015e36d839e808b2bd4501821f0e6a0864021c23d20b900fe021803f072e015c022900480ff136c50d4059881a013e2178406807f015c021807f071e0df401f8151009e094c10c854b0a8613bc20480d9043a0a3c81886490bea17e463481890dae011436a8599081a087c64083bd0b561c4457a8b20809f010c0a8854b0a86110c3a4403f82a201fc022802d007e1e5c10e403f82a208f4127803f005a010c03f8397016a00442fa85f9009e1ce41de85ab0da615442a5838b070a005c2458a8b056e089c34b8059155a1abc59182a11949089e1de86d11a0e307c65086af030e1cb433a89450146000a0abc41d105d02d61a58b9100fe0a3c113834b00b201fc1de867b051a055c05a86291911089e1a5803f00fe0ef434b85f501e619ec1478b911a0e089c62d403f82a200b40218397007e004403f83bd0bf203cc33d828f1a062e4462b82278942055a01fc3bd072200fa020c0670dd100fe12787390082084c01f8043009f15542a58543085a28ea01fc059007e1b442a8854b071e0e2c0368013002e2b545ef8ccb186612342418a5712ea251413183310066089c511904f0422201c2c087dc808301fc36885510a960e2c1c2821b1996010400b8c33091a17d424182b705e62aba020c03f0da215542a8838f070a08ec027909d002a06647ee8a8b19f20fac0208585144503662aa854b01b110c630484770f82204220dc39f2136064a20cc1ef039d10460e981ae877b341436b86d5071e0e2c1c2837d082206240c38cbf0ede41fc1a5909d1a12342c67f864f0779104668285a500ae011436b86d50aba104484c8cff0b320f24669839f090630ea208c1510086104420684070886308c2178d050b4a015c1cb80450ad23e8405b905d047a090c10e8cbf005a1e5a208cd050b4a015c02286d70daa104467f8c710b31104668281510b4a10445b58af5082f087c10c44119a0a010c0a885a5008a3e842ae8af5016e1f0410f8219047a2e2c82e440f8a460d6483543d997fe15a21dec5e112150ed6240880e84830ef41d0422b94061f544ff4043a002010c646418d81c6017208bc3f31f75022e0a780dd0dea1cba03fc15100ae305a024c1d30b21010e335854b0a8613ac63c84e30086012466580570dae011436a85990792166c0e98c790b5e022c84e8c9f04820ed436a86d30da21abc2ae8ae700b22e8c84c8fd900fe0e7c0c98c511a01022e0a8804300ae1b5c02286d50b320f7c2cd838f0716081c024907f045501262aa854b02a2010c21280570dae011436a859907be0e3c1c5859b0cd631e42a1818d040e012404584eb09c608cc1ec40498aaa152c212866b0a8601242758116809306342aa854b02a2010c21280490d661ac402b86d7008a1b542cc8c790da61b1c1c7837d09be19bc5a78b530b9a178c2e58a791676094c06083af013a27345a2817702ca12ec5f1418d8aaa152c21280490d5e0632024ca4500910f6636b86d307b2291c52d85b714b106364c085550a9610943938117069625c208bc6d70092045c0c68b470426173453943d9843e1b5c3698f99022d0ef60c3878e876f06243fe422b831631e4271854b0cd6150c27580431996155421286d70b021b4c2a88d010916120459e8b7d16f61054207808b045608cc529413583b606e2021cc790b5e19ac0a88043008a1b442a5854309d60edc67c84e3026a0d2c5908a45120e068209ac3b718f2138c2d78cb7031204d47fa41a19f421eb47ed8ff103420fea1dbcc7909c6015c44c854b0cd6150c2758c790b5e054402180450dae1b5436986c7076e178401f8b9b173a23fc35786b10d661a6c34b869914063f6c2ae8ff50faa3fc425e858f09460bc423c89a10ca2125c0bc8825104e0f1c3eb8725085e1044132845e876f152c335854309d631e42d783b5137e3fd21dac6d10312241c65c83918d5e09061a58d02834310bc5d583c6822b20d4239404382a2010c02b80450dae1b54016811503420eec1db8599072232da08ac043005a009c6088555071e0084077854306fa00ac0b98057008a1b5c36a838b05ba32f408a83bb076e16644808cb71132305438688090c4a0ef208ac043005a32f41c5837d00560b740138c1118f2045421c8750808731e402b80450dae1b542aa854b0086))) (q (q (ReplayFast.packedGroup 6 0x28e42598a3d148a15dc2ba86c51456128423c87bb1f4a25e44e8891715960afc65749d18aae0e342f684a10b9625de0bf818315b22744082897692f305fc0c18add13a604144bc4a2b800231546258a1d145529161cb8a190bcf15ac2f34a3d8ad60e241bd82dd0bea40fa51cca1b14320e5c2a9854502fe15341c6837b030603cc27789ed0aee15d42578125004628d6129902e945f15142a6902f09dd288e0918127144300ac2574a1f97de019c6044a1d893a127c62e4a19880e103450c4a1b880e10341cb811d1433136c50c8ccd186a120c2aa4a1989b620d46354a159892298c62049238b563f6a050c18502fe02ac05780a11245284e1e481d30b3d28460c2817f204528264ad81071359281e2a981850aae060c1f0806293f706140bf89f5804e110c06242298042154c0c2855703060f84114806293e306e463349cd8d2e121c15086088a3f2f3c649851f195526fe0ea8a62937b31bc1e68bc892f706140bf81810122025c0028403018925d65e281d51881253e1c48185071a060c009805b00ba0464104493b8cae185a090c0010b5e048248fc69717a924660c2817f0302030c06480050806024a34fc5530a8a155c2a6848315e5188e2418bf284530e241c68211003e082207bc011187a00745e44057830a06040c18057123e246461280f712f624ea05cc2290171015e02b8c248aa30ccc34f405797de004c00285530a8a06140bf85570a9a060c311895500ae027c4a789750aa22bca4a7cbef002e318c5f780131792060c0bf862312aa2fbc02b809f000a06146048483073e1e4437f803d03aa15446334057830606044a7801718d6318c2c489bd01f6015a4c6c98d039d26f62c486d91fb206140c08a2d02be103410f8096931b154c2a2857b0afa12da4b8c5530a8a06140bf85570a9a08f405289bc8c472fbc0098017000e00143118bcf026200cc62483d70aa60e240c0854d071a081c4b8898c937b030c5794993830a05fc11e80a1130b030c5df4623800a001c5f780170026188c0198bc88c47318c2c4838902fe06041c68183130226ec4c2898d040e08442bb8623037e048c4c981050db2027c46c8c04932317d414a4623830205fc4c28185018626440528bbf0262188a4ddcfbd1fb20e7c07c8192934306140c181d30066018c5dd498181ee03d420d497b8aa615342464933830a060c4f98965006624ca4bac553071206041c1854d071a0dec0c18bf519562f3c00b8c93040e30a40ea898d12b625c607b848d141125361ea83cb17a50c562fd83150d19251617c81ce907b119c41e490f85fa0bd40e748e587aa193c1cf88e50b2124361ef8021078512e602d806108de1baa1bec26d04e20df225ac4b90a7e12d2485c2f704da06fc10749018a6e05ca266c01d025908e626684c50789079e2b081e681d703ac41e8a9e846f08dc11c813c91f711d4473cffd073d239684c87ec91b7110c20345ef8bde2a5c83048d584d604f2469c57b20811986264866085b300a416c81d09197127c23a48c98e321e6245ec527089522ce2899066913b07bc00a801f0ada15dc54a81af175222660e78363112f0bd401f488f8466086a446c6a50d5614f428286c50d25222e1f583c49113143c354486b86da14dc0b848458a0a1aa2421c469194e10b2398c3cd0e6120fe21d87308ffb210c43587fd107d210e444884301622112444c0a50ffa223a440c21b043a08c41168869849a04f2420c233108113f623284fc90cb15b422b484d8e6a1fca425c8230d85026e2b7809a89fb13f430990609083086410d834b0f891d1e2878746907b09bc05d80ec906f22f44878671121920d62408554904f19c433e8904903f207c41388970baa2392413c5cd0b96223a412c53d0859208e1b583610439207e473890f0b9e226a30fc3630c3d206e1b5872e902b1a3c34985f30d551d1e22887470d512026203903107860f1c179c52505e5201e2988af68ffb02a405388688fdf0d2c12947c5802e08cc60c87970f8a06c23e9c005043608640d681b10f6e0cd43e947c5866a1f123eec0010ab610544de83a08faf086c10c87d386ba1f16136813c8f7f14440ac47b783620bf40d647b5802a07fc0d747a787aa0e723cbc233002e306417e81b08f07210442685b9109513ee01684fa8ec300540f787608eff1a5c3b7c88b10ce01d44264761835a0cf40d7475d895a04a23a8c02d078d1d26118821a8e8f0cec10d442b866a086a213c42b0a92109a2dbc5b711a622042dc88d68b6f1d1c2dd85b711151d1e44485bd121917962f2873a8e731c043cc4733879a0e72397c5330d891cae45988fb0c52244a393c0a5109d1c9618181228e47007c0fa81c88e4315f457c4711826200f2386c1c304321bec31b827502791c261e5839e8df7087419b82188deb14cc36146f38686086a378c187031200cc17786db8f06078236bc1f916151b56238827d0bd9131e357863085e7131c17946d38d5e241a368c31704351b1e3c987ad21091ace2be802d0d651ae610c835b0d6f0bdc34546b3839a0bdc10e835b0d331a6410e46b1849a085234dc24d04391a6610c868b84e60cdc09e467b890e0e7a329c1f10aee167a324c86500ea222231cc7190f8518de0e4861f86b60872309c22d0431180e01285508b1306242c4800b01e6319c61e81870c06318a2c1c1850306) (ReplayFast.packedGroup 6 0x322a3c0cc7f0d22322c2c4868e817f31fc2d2840d0436087c10e823d085e0e5c2a28557017e319c127844b0afa1e042b4856b18f6178482e884d0b851e062c485f30be2322c33a8c86817f155c1c6840d043a086c2a6837b0366094c4fd80bf0bea06f43c047fb893a2e323c0c1b3043e0e5c1c1838d18c608ec4a78c6b179226f44df468f8b4e247a202c4050f021a3c3fd83970a9a0e0c3558c7f0bc228ac63d47fb90be05543fd485f98ea31fc2098c6a8ff71a3c63f8c750b521a542c48bd48d1f1e04347854506f6286a3c0ca2f0d1f05fc2a2837b19161a3c36187810cee19c44ec4781938e2702347c17f191615341c186a90a8a0dec4eb89c50cfa1b0c4ef45c1847a06140bf842f130510160bf83830aae15341c684050d52322c2f689c313aa19dc4ed4405945e101442f854506f61b142fb878118fe16940bf81850aae0e342f689270d5a06042eb87fb0fe216fc2e0840d00ee087c04b8bee880b217c1c1854d0d1e20542ab838d0bda10bc0c2817f124e10144da8983819228e2202c17f030a249c4ea86ad18fe08f42178185030216942ec87fb0fe216fc2e0840d00ee0fbc10f8405012e35fa347c54506f61a54347485f82fe06042ab838d10be17b44c4485f82fe06044c389830a8a0dec42f898b0cee322c347c68f1437286c362485f82fe060463f85e118f6217c1c1854d0d521aac5158814947302a46044a2f8706153440a46338a8a0dec31986c4817300cc13280b9027128ae2a2837b023a1b1250dc5f70d2124e60c28383071a060c031805d040624e21b9c10505ca0dcc0b34a15893a27ba488c9af0f460ea2484c23902a11de607d83a087370e6c383c7910f2a3e947f883a900fe11da363c36b04a615ec36245e584d608ea2cbc50720cd0d7e00583c3078e0f2424b88fa816715ac14e818901663ae214ec911121102ce2b0856b06be10bc2af800b142a03cc43680b305020a2416a889f0a42157c2b58a151cc222e41a6842f016605dc3638ec31c1e0c842c4855b1d8a319475f8ec7061a0a74359843d09421de457d85e50e1d02ce000855f0ad6285445581cf03a2165c0fc81f7047a0f144618141092e214c23a81050f7634bc38388d9006a02cc6d3435f81e614d40b7837506ee0d941af82b70525285611c84908d8f383c75d8ec31b66104c47b85a90d8d1b96372847693530c4c10d488b9352222a508c17b02ee127c08649dd879627724f2c24f039926ce13a80f0935f0624001497f8b5a01ac4bf49a9878a118c1e349a1830e1e34150855d132f16cc3044993a16a0e9a4c7c40913031184818473d8faa1cf24bfc4391f9925ee3ca8ff1126125e629b86c092e30acc2fa861c92c70944125813c81b714fc2a083c701b60f0235bc35b03621adc4bf495d843a1a4c12886c49263120c23b492d8b4a2b9a494c7150e811cbe0098fb08d3f1a44346836b0dc50fa6817831d043609ac2fd903107d21a4c09e872f0d070b2c307c2ad05250fa61ba831b10462052188cfa1016e417215ec34d06220af40b2406f80de15342a284ec847f40643dd40a384460642037c06f0145027e0af90211f2501be037809f085e06140bf818309b631ac1f4823f047a180c6128c670906404423b84970f76049c7ca8ac687d3027c037842f09b614ec61e40a38aae1514037809f0746112a04fc09f01460fa450f451f847a19ca1f4c18502fe180a051c09f00de100c0c28181012600142ac809f145e155c2a2806f089615f42018181030a024c00b8007012e0e5c1c483830a9a084c27785fb097e0a642b482b70c1e028616a8a68813f31bc633806f0806236c50f838d06f6094c2a98389030a06042a680970126087c00280170026081c246809f1806309c5e181d513d240845b1409f830a060c04f8c0d19262f2c121848313ca258c0198930813f061404f80a1125a24c40ea8243177d02860c2869f0906090c5e781d51251027e0bf80a10d3e120c121809f179e07544d440a182fe06040c180a303aa263c4ae89af13ca02844c08970814705fc5df8993013e26ca050c18312ba279401a899280df02840c2817f018a008c01280c9047a28444fd8407081a0604051868300de1e2c4bd821f0a3e25341ce87911f4a0eac24f8c4512ea2852037c6830146154c05089fb0a8a06140bf80c5004612c41c68a1112f20e24012820f0aae0fa45e48c3d079e127c0374683814227ec637406f830a06040c1893d12d6265c505806f1341188e159897e814725e463d40a1880e10344bc80a1198a028c1d08483185d028e3ca8ff109b611dc2418c248143101c206897909b60284051806717e61a0c1ce87951fe211dc3118bea8d070e240c2838d03060f241e583d517ee2eec27d80210453018c02e80150411028e203840d0aa615142ab854d15e608a405183a084531e547f880a308ed0286203840d12f2154c2a281850302155c2a6818309b61e2c0508af3183a30343418a1b1456298c0e981df177e08a402d4a2b8a9a155c2a2855315e60f241ea89d3177d286e2a685570a8a154c579806d00260fac5df8a1987aa015a341c54d0aae15142a98af300021a0c051c69f1805028663f80a112f2155c1c69061000216947d080b7030a05fc2f0905d015a028c49349d3830a060c009822900b927462d28af492f30e5c2a9854506f6136c50d8a19190e)) (q (ReplayFast.packedGroup 6 0x379a51cc5a50b5637ea4e7ca45154e273c51c8a4c945728ac1e24a39956e06242b0855f145e157439689a52132407c24b839f14720f246f683c513e2002c689829503aa2aa2526cac3156e06245268a2f1bdd29364e18de51b5613045268ac7893a2692561c189156a2ade2d685a51bdd2ad651789a5093e37921f9c55d0e5a42647fa83a107e6000a557c4e708112aae3a18192954f2914553818912de16ac2d285611bf61b44555847709b610243c3831d0d212aae3dd8f95205e0c7411e8ac705252a9e5228189152e2a6e2ae90991fea2a6626d854a952f16946e74a8f8aba3fd484c84db0ef2373a522cdc7148a294e5298dd6948b2a1c5224a8b8a0214242044a878b4a3762529c9c31bb12716529882f0542271253ec4db081129e64068472932f265c6ce4a77825e00f253acfdb0aba3fc48138a73875a29c62178b8494d728a46f64a5d8796296e581839e94b3158c0098ffa94af364c6878a5580260582529cdef1453061c5148474949b37cc4e18df880ff0e843c887951f4a3fc41d6807f08e5292e0ea89e90372292610f8ae0948f1d143f089a0948b061c4b74a3d8796202a51cc55f073e1fe41e48b571a2528be0c381178482045c7fa4a2b892e2692514c7b91f7a1b941d04a1b9be2270c6fb49f180420f7c1e249e587420fcc23b49df895a124e01583c48923124c2a3849093b70a847ec87d113b31e342de8abc938716a42098240932f16a46d0460993ae18241d087990f2a1d143f0899702bd18262da85b102be270c30449d7830e3f6c39682410fc21d1430485bd02bd27566e389cf9b9a373c0c489c0938f138c7fa46e587e20fd437249c58b6a16c40af8abd13871f843a049c18b52104c57849b5847a2eb24d1c4e30b5e3fd24cecdeb0b4e379a4ccc1d70796106a4c5c64d0c8d262626d90990a97152c2044987879a075420d47078e0e0e7a368c2350da1260e211815092fb1534277807c92f314fc2774971880e40c420684db0aa925be7fa824112db136c2068408826f121c1508fdb0e5a090438a8745081a04043c68149026d25a624084831b45259e24f848112a1258624f895188ea1eec3dc8fa51f7a0e8402c83ac929f40c420384db081a20d21b9c17b06e50c462d283108e1b0614386470380521c0a378c17d0de1103e0bb840e8457169411549478b52273a075c46701d51ade2b786b688bf0c8422f47c586ba1f123d0c1870f4125060c386e88c6f093431b44a39366128a359c6b30e41249e1248612831b004c0c6491f8ae6247a426c5731099154627f8550924300944f2420d8ade25c2105c20d070e082a0f3c00703cd1a0e2fa868287af03cc1eb46538ada194a25dc5f5097524361b586c4891313fc24444c181e613020bac36102e91d462be8750920315d4486489d86da25e2434c36d120121462be8c2a902b160c44e448b8992122a1dec47107790e16183838488a3143c22846a1805228a2289c5130d41202e2408a9d093a25f23fcc3d5073d07ae0e781d103da07ac43447f786260abc14947818606050a3bcc3a1081a10244108dcc8e970d14382c50b0d511c0e16986c7121e13d2363c2d301e613d414c8689866a0ada33bc43b04861db22ecc31312c513d6079829489e713d429e84f28b8312147fa4519816e1d2a260c5f905ae0a52202c5f50c350bae28286a6857b05ec175905e82eb1a240aac5290d8503de2f08c54817f16b47dd40b982fe060c00280070249022e1bd838d1fdd015e63585530aae26f41f1805680fb0554045818118fe02fc63a85a910be10140c280b918c61e2c5f7806901ee05d464586910d2a17143f987f71f2a1c143d883fd00fa10bc0bf80a70b8230243f189f082eb02fc42f8c7f18ea16a42c48bd50cd6176405f885f0a8a0dec361892681ef060405f8c75030a1e2c5f780690bb2022c63f85a910be10142a283830a9a0e340c184c101ee25a44b6885112a214640ba832519160af440a8691013a029435589610d8e202a07bc0f7006600545e444c18b121c0a0bac3830a9a060c33586770d5225ba07bc1d3030a060c0198bc900b6002c006801b004203dc6048c6f020e267205cc5d90116060463f80bf18ea16a442f8405176606140ba83830a9a060c3bc86ab19061a4464586970b8a2bbc4cc894112de1fdc3fc834d064a42643a28c6b073a1e340c884c105de02e23bccc6b01161de43488c8b0bb231fc05f8c750b52217c3c089210b8a249e4b3866f0ce22bb2490c08b0ef21a442a2837b0d85247e2b586570b3121362b586570b351e060c281830fee1fe484c874510420e740c8815f08f60f240e9829b00c618745e4856b07aa31ea3bcc5d9030231fc05f8c750b52217c0c281830d2a17143fb87f921321d14635839d0322057c1e481d300c62f2461280370ef224822ecc0bf0853155c2a6842482431cd42ec408b830231fc05f8c750b52217c2c48545030a0e0c2ab854d071a0dec2f68121190e1b1440a86a919161abc27189a3160e2d2c5cf8ba5128e0c9421484ff00da3f14035808a8243155c1c685ed18fe16a42c48545070615341bd85f70be21aa464586c319061a5c2718b9d174a172c0908fc4817f31fc2c483830a9a40c410e821b085e102411e821f081a02fc3558c830f0221342fb868f1915213663f85a50b1215141c1854d06f6321c3628675102a) (q (ReplayFast.packedGroup 6 0x1c3e4d2870f11f22a2c5694b218da20c74817868312c52c660718fd515e72bcc0624ae594d615ac5728eba95e70da40b74ae581e62b942418dff1c5628ce24f83cb0b662c643cd840d14652b96079896112e22b9473e4a75890625c2535ca6b1e5e15c47138485192e002c7968f1f0b4a2a640c489b71e2929ae2b88a6b01e639dc24f8c931e4a002c53a8189136e3c4a535c29d12c20a74079800b1cfe3a046208dff0b4a2a640c48e75136f093c4db4087810e36da4cbc88d14d1045e2d484851349021e6d9808701e6045c2b5818714d6265c6f38d9b159e3792535caf30906364a4cbc1871642127c53589dd0906265a590cded1b3e2b3c6fa4b1f88664042584c48307962ab61cf8a59a16616ca4dac3cb1fb23ef43e78191149e16ec2c745b3893e0eaa043c0870ad603cc2d98187136a377c6d48de11483127c53a49b5936a366c2418de7030e2b6a4dac0f3136a0f2c52084831b26127c58c83ab081a1e6c7de8a4e9483061c079896f12c216946d749b59b3e2c4c6d648339f2a26d48174787a0220eb426d879b08123ef42068a4e8b6729646e440879612021c141821a810f2c2407981171b92061c0038a4106fe2a1c04380990f0e12446ef8de31b3236a46f08833090a0a8424f8aad0b662692520cab514812c2607981171b92087c419cddf1bc636646d4849f1065290608b80f3000e0adc5848a87010e02643c384911b92377c6f18d991b5237840c3849f090a0a844d28a410b662ab2584c2b7022e304c1178561163e04f44fec9fd0525023e833808f16112c7e18c813c9627120c4b04087a0ce021c584c50708112b4e262848c956b08d44d44a8f8a7a151c2584a8781220254288906694b3365c2418b1e94af04f48318a538aa612c21d7c02d120207e458581cf09160eba523c98302a210f4203414d8ac605323c7c5a90f1d29162308424945f158418c829913fb0d8c10e49e7a062101c292850309dd26762208982927f024449f80988863002c00383df00c1045e08b8431133925a6180866891cf16b44f3441b87aa077c20d473f83020614048433f867e0cf45898381067e0cf40778090886325a42184703880e149c2774431886228bc21885610abe1c0c4738df11bee368c39f8db091cf10c42af85610e0627f447341cb85aa072a4fec55f0ac21c0c14d81870c122bcc6f78ad314522ad24e2c55f00160a0c487821b067a0ada473cdcd1b9e365c6d3873f88262c22363c549089510c621889c51ba110c614d84311b9618246f3443188620a6c2b0855f0e0618244b08dae88570cf421544318ae2373c21886c71baa1584368873e8ef3232c1e688e68e7f0adc18e82c705311b1e14d85610d2e2af440887c11196369c35086c68863303414d855f0016243c2188dd50abe26dc12689fc88631a5c2188abd09b6204484c87788b8b057c2e287db0e7d28be5228dca94370f2c5a8499d92d226720cec19d075127561b1803e933b045c4ce89d514360a6c5228a53130e291c2b18d151bde004c517816115a628a2523c29b0c11267608b829b16462a3c4ce8ddb1bd2261c4b08d1714b236c24cec11705362a3c523818712de2c8c4ce8a57150d291e6f38a471b35295e2b18961130e2c845238a5696432b4c52c8d1495470f3420d4a4795460e843cc87952132291a54bcb75074126765478b21063a061c4b7895113392a3e6e38189152e2a3a591c2831643086c10e833d045e0adc1bb8252963f372c4b08da6822f25a408b4b1b879a28b258cc409080e136c2178479201a0e9a53ac5a514e92c4e04c846b0121260e210898296230d6c1ae8720960f0ce48334b03867622ca392c4a51ba51356818898f09a90b3601482cd0e4a073a57fc01f039d2aa61e5843314b5275e2d389d693b716942ae43af875e276c1d78a270b4527f6368813d049227f2553c36b0d85276e13885a2939f119c22549b78abe087410c81cd03a207dc30f868a822f273c08b8db3155236cc24885710abe158438189b713b62bca4dbc55f0ac21c0c0c38aff0f321e5484c87451fe21f842ae8aa70542268423a8daf136e12846fc4aff830e2bfc1508da115b716944b749db8ac2157c6ca82a113b61e643ca87191fe203fc23a8131092e12844db89f11a31276e150802d07420e7c1e48851092e11d43dc871313b603fc00981f915b52bfe016855f07420e7c20683c90812101c26d843d16c21d0c40881930c0e074c32681cd15f6168a4edc713054203fc4ed81311a292be62d6855c95cb10bc52e4ae18a860e7a08bcdb3022e2aa650d89c5830e2aa44b74117939e36cc0c38ae1138a37942d6811694d7061c24f88cb156a2b9453549c58ac2157c4e2870315e736ac4e18dae938b061c5798187093e271455a4af3932e2ad2572c3cb11cd2b866d9818715ca366c5708de695e342643e08aef87422bb64b6847695cb273c6d98961030e15842af87031b2636bc570c5a515312b662b0855f0c8e190c2628ad895ab2b541d04ad98a5e12c256ac7951fe2232a551c40d0812136c23b84310f7216f462649b785aa0a4c5519037021626da569cde7093e36ba567c5a90f1e23da566c0b30ae12b2e16a86469533157484c8a9895870b4c27a4a99953217024e7c969139d2ade1378252955316946fb4aa78b4a3682526c1870e5a1d140ea89e914921be2522cde51386) (ReplayFast.packedGroup 6 0x1fa09cc29b03250436086811105ca04e23c3c7a30f8629ca39cc49f201e16ca35cc7190c1b04bc07f45db887614ea2ebc7911f4a10ec1d444598b4a1162283c559084b157c12788d912421ae429041378b4a16ac79d40958906120472e408f880e102429389cf000e02540498343011d045e1508485084902ee0058007187d021e0438117026e02ec2b58ebd1a8238540798edb1cce0fa477543a792822aaa05dc0f3017604dc1d3442581fe24a45d043a79d7a0e9c6a08e151db63bbc73381310a32104c77643a79c8e35a474e8f731eb204c415084850a3203fc38a87170e8220444ec8f70826f02ec07983a70849045e0798087017604dc21281170ad6141c2eb85db1a5a399407984330c19176e079856b0bae1ce43c38e13079a38642ed8e1a8f0f15ac46487871dbd1ce62b587391a3a127c69f81870906351c542841307ee29e22ebce690bae264c7298e3f1caa077c1e789b50f3616ca4c9c8c90f0e3d6a2ebcd271ada2c246b045078a0e39842eb8d1f1c56389471683cf0bb7296454845d7893e175c4648eba8baf354455f8d548a0f38a473d8d5311923c8208bc0f30a0e264c08b8dfd132603cc6968e65079a10cc2ed4117822e34747098a451c39045e08b88c90bae3b8a08bc49f030e045a4c9c0f31cd2264c6938e571c7e29161e6899f89022ab24c9cd430bae23247af4787879e1e1c58685b291930f342418aac8a0f03cc75f8e611c1e10cc2838ec48f031eec7d289e2884b257429e854104431094110418d81c6002c003818c8e6b0f341d44639843e154618e821a874f02ec2a84137874e10bc05d80f3026e15ac2a887810c721cd44648e191c26386c2098b04919339547298e3f03be1c3c4da879a8e6b127c39a8edf079a120c4c947819a5a1ce668e849f1a7e351424183cb132504de1d3842f0176154409b445988b21c3a39ac787161a1c3a08bcd47022e3522283c485047d04de07981370a0e18e6732860d879a37f42edc48314b5141e2838ee31c26175e09884850542232c31c80fe8a0f127c1e689930902120c70e41378a0e061c0038d371a6234e468d8d330b5204da283cd3f093e351c68e8abf1a850e9e21780bb01e6154469d83a71cee37fc2418506874f127c75d8507079a120c1d38e2d1c521e6c2098fbd0e6506360c6878100bd15462a88a450441154629e8549088d1466150848701fe23241d0414980160522283c3cd14b513de2ed8519175902ee2eb80bb1db50526071895d0a56031205dc5d70292183405d8407084640c426d818701e6002c2b0855f09ee141c4f384ef0a5614a406280e30112086c18582890c96154453a866d1c9d154674f8e5107d235aa283c40714d640c227bc56b14ea392205dc60d0bae02ec2d5818712de126e2418e1488ab0b5446c40bb8bae02ec0a443e98906077c09883d50ff21ce401e40bb888a10fc2b585fd01e602ec22a8f768177001c368831d205e086c05d808f0126108c201807d07d111562f4842f1ef6339c6758e9f1ca2120c2d285e108aa102420683a10f221e4c39a87db20ba29242e14455880613bc27b854715162a3c283850507c22cfc5bb899f17062c7422a849b09322cc42a845d78292175c306495d80162c623c3c3cf03be1c42387c49f0759175e2b580f30bae40c4203840d0e1e1e1c26d81871d2a3a5c4e8892d0f42178410f87cf1fe211e410d817512b91e1e81884db080e061c24f84791fe23f6c3d085ab14d63dba387c407081a40c426d8a750e1e127c23c87b91fe23ef452787a11cb11c3e203840d2062061c0798e071c12293c84c855d0b4e29ac70645d7885e1114387856b030e03cc3c38e951d2e178449685a50f9e280c7d287350bae1ab44ae83ac93430a240e8495d8ac2157c24b849d1d361904325864d05aa16340eb8e868f0f158424f83ad20223e9426d8a030b4a16ac6648f6f063a2c844ae470f8abe03cc2b5842f030e002c38787871c0e38241e58311045608f40e981d7039a38023c3c187093e0eb43c38fa514be3962387c0f30ad6061c241896112de1c3c26d8409081a20bc24e85a50b5631547588b211d651c3e2418ae112620f2c7f887a11d5105260a4860d1db626843878970934312042418e4c8e1f061c3878e4d1c96120456d470f830e120c4b7870f0b4a3de2387c007054218242d58f7b0da20c74817821b0176087c047878d01261d0c2068a7a829318342b8870f15a640c426d8407030e03cc0a48e431c06127c23c8ff11fb6169c5358e4482932b4c81884db030e03cc0038ae50542121423b87b90f821c4c7ec87d1020203fc3c689a10292087c74b80910262038c6b14a6b89d229aa569c0f3030e2b4c7218a411c052b4e0c38ae5085e12145694ae59ed6290474c4ad39cca08fe24f823f11951c3e3878ad294d703cc0058a6a95a725c4240848315a6397256cc4db1f7a152a387c0f30e1e2b4c72e89671c112b4e0c380f30b4a25bc2408a411c151c3e222842f030e03cc0058007090625bc4b085a51d5e31542d582a11d661b4418e902f0e1e258c10d80bb1d1e023c4c3809314b634dc4c183c9027e0632387c00b0ab21c3a535c31d205e094410d816f011203124dbc42f14b51c3e00589b68c1b29ac572856b1e563c7c71384831e5a03cc4b8843f0bd216942f0870f126a3cc454d818911da3c5430682d515b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc35947ab8f861e64384479f8906157c0058739a1321f04384ca81073d16fe25089a4873316942af800b04560e641e48a2a8b1b40c427d8406873311ec49687f10f9e3f642f0822b0b1a064c1cc864d053616fc34a8618844710741118af4861307d418444fb880613ec179875089d70f6c25383c4876b088c41642398abe002c54582390919017e1da807f01e60ed4736805f0e720ed40798dfd0ada16a420988f7213239ac1e5855d0f56062458c405f80be1ce42b783b501e61e7c248856d1d463a8475283cb0e123ef42f0892d11da13ac46142218a8e153c11043b58e7215bc02f83b5133e3dac7ae89671c85267e1da849f1c26267c242823f138216a421a89a503122b524e0c3b500be3b724cfc3b50e7215bc7714967890a10cc11f43b58e7215bc2b683b512ce2c2477f49679cb2267c72e43b58e7215bc2b6805f12ce2c244e083b508263bd24e0c49f02062afc59149679c3a267c70c473992ce1ce44e080f31cfd259e39c89c100be3b847168b0916522cbc4a887bb1f4a2cc239cc9c10e721e060798e6c8e732704770878113ae061c39c47819382275c5148967093e386c3c08a7a9453127c0c38e1b128212145148b3a93af270402f8ef69383270407989d71cc129ae242847693af275c4e08e0f093e2afc75d49d79382017c75f49c195e601fc53589d7030e27024ebca6b00be03cc4eb8e0494d72d0c07984130b5229ac1e58a4f0f56426452f8b189687017c59fc0f31cd10ed624f83b495e72bcc2d48187167513de2f084f69677127c59d4af38b4a061c2ae87c100be232c76e848100be127c46589dd09062bca59ec31b04392cee2ae90270f821c3c23c83f71f752ce659d856d16712cee760856b1d892ce62b78f00966f38a42b68e52966b0f2c2d94b31893e278a597cb2f0ada15bc7c34b2f9e7215ac79b4b299efe15b479947398796127c39c8b2907f22772596cf4f084a37ba594cfab0b652c967bf856b1f052c8e72b8ea516123e02590c49f1d01270624089c0963b3be42b58ef495e7395c2b58e5295db15bc75d4ad395e6031a535ce6f0ad639aa520c1d314d5276e29a816e92c336fc2128ed292833bfc2b58f0688b336542128e1080bf250402f807f81e6399202fc94100be15b44b08eba80bf1164520807f1282002c00389db1c263b7c24288cb047e1eec2178fa52062101c2d98503085a0f241e7854108d634fc277805f0337066c2a849db93b2383c7618485047e276c0c4843b15a52b860338db288b311644a08ee2956f1fdc0f54a41830e11642af800b13b21d0c2ae8a41156e16947838e1b14be2e843c68ed303a6087c0e7828904352ade7808e1915c23bfa520c9d900fe360c0c389da88b325042b789611e4a3c8c520818908b22ada520c56f128229047924961928227640c3855d0b4a3b823cfc48309021e7a4a8c48111952506576856d0ad6250458680f3090639bc73089511cd92506589894112c12c660798da5084a398a576caed161a26de24189b7162b03cc7354b0d81e637f2576cb1315cb28cc70c49b7879626da570c2230f192b6e0798e068de716cc80688ca8673054c19c86f2933f0f2c4cf4ad59d9610946db4ad39d7210946d94ab79e2610946e4483f890620fa555c483090235d24dbc9b714e929ee24288ca8e1312043844a798f8e1392535c2d5039d05260a4903094b31d3c7c949d7890e254615086088b87121c15089d6882f105c2e1470783aa171658a81928b4f1a542e2404f881a013c1d444258016141a043c1d7032501fe079807f010e2544447831d1cca001c119873f00fe27644e785a71bc23dbc21285ab164a3d022d3c74f0466086411e834b111e15bc2af8289134223642d38706939f223c119834b0432157c04e89a1800e08cc39f800b05120c4c54381eb156d169e24885a70aba06247a18313090a1a5c35288f08e0f001c7a281b903a60a0c0d4408792a201fc73283a3010e01fc52c84591e4a061c4e7445993b2200c2af800b0e0e10ec22c85a520ba062411e8f131342087252cc07f14d61c1c52c87bb1f4a10ec3874a6b9e4615ac21d829d047d297e0eb87430e9e29260c88a491759296e11e89e094b3232c24289679ec615ac7b5495180fe2544701807f13b236646148a590aba10940c48e3292a325444b3807f1c062764401807f0466086411e8e4314b210ec82e495180fe380c1d18951010d29662d28e4292a301fc4a849d9893e409c3e08a710e1d259e03f89d912ce0e8c043496780fe259c4ecc56d1c81273e22c8ee092cf01fc70189519c863894383c18708b310ec22c439b81c6016a03fc707090629d42178a5d01e6273c4b3870714ea10bc241807f0ada157c0058ea912a20e6c24e83cd1d5a34d42d28a9903123a3420cc2d50831273e3838a75085e120c52e896700fe15bc2b680f31d55264e2d28a9a92cf2c4c383479f81e6382a383c96700fe15bc2b680f31c0e382c1e584810e0d0e6e1d4879f07363fc45764967946601fc2b7856d12ce396a41fc4811cb5023e0798dfe80ff0e8c043809d011e103441f80f300fe0a741d087951fe2232c730407f81e601fc24183a10f321e543a287e115aa39b473789cd0f1a18e4739407f9bfa127c03f894189023872494c5a509b63fd2464c4830e0d20fe206856b01e60e8c043883f079639ac1e5849f1296) (ReplayFast.packedGroup 6 0x24a400081a10b52104c586848311ee1e4c3ca87ad1fe204542719005101d068659f800189a20004022800f0016001c708892709320a0480285ef09e6388470c84e30bc223fc20985a915f2068484c84e3152234aa388c0691af113460008e168933160c38840018906002c2d280011d9e0114081828111321694241800b000e249c51384590b123bd438884f70bc2350c24c88ed02620b1c26888588003104c47b90990f7a000457c49299c1e011400790051d7e3b2447b84e312f5230e2f8861a9133120c1af480f81e639ca3cbc7971132203a30dc6570c35226602285a5000e1f9c143828f035e294410e480f9132230c20985a90312002c4078e2109c60682461c8990b521fc244cc5a50fe2385a40bc2b3041a25cc0d8480f808a200600790048fe3062422c47dd846606c23cbc7971c1d1e7e4f383c68c83195c320479783121e062d284598906002c22c855c8503002c00381f105011d2e27b87e68e33186c3a586168e231d8454f81ef1752073c0d7826b06c619d6487813c8cbf2a540f881af113206b231fc90f007d18e61b086c4850306bc14081ce8bd32104119873e8bc7002c27ec559049e1aca27bc00b051a079c11881ea8933162455b4221800e08cc3cb81b105060abc4b18214831b07bc31140778bd608b41388218808b017c0228077011f03cc733404580ee2c3403b80f31cda01140c38220808b01dc0c6808f008a386a0c6c077031a1e0211cc0f31cc10636079818c844316943f8418d80ee39842b78e6f031a15b4735418d80ee08e473485a90442063458c42398b02120c2af835f087a17a411c85a50bc223b43f8442588f23ff41ce441987aa28b21edc5a520b90e662d284f6819f16a40674339826203fa184c3d50e2109060718a86819f42643d88817073902ce84c87c113c901de1cc80b300ee033c70d879f15f206244b040eb830e3eea067c07701660e64067856f00d602742af809506be267421780030fba09046c140cf873201dc03580b3084a267400181871d8501de18480b31dee0e641fb80b31b7e0e642b780b3012a25c44ce823907ee157c00582411b060ce403380030312218476980eb108e033c03b8d47101e10642508f0886130e64059830907b63ccc1cc830907b602cc72a879f0e86061c5968a5f0fe22c942d5878d0c723e1222cc9a521322d7a218c1d714910f6e1fb80b31b7d0c2618480b31ded0c2618480b31d850c261cc84250166386c218858107d215c46a38c7f030e2bc44ce896f14be000c2d58ed300ce3c2c359824d1b060f6c3688249027a0ab4163813f0cbe0c22218c0b312823bfc1508af1133a1d0c38c8ba101fe074c09781310862351a212c4830166386a207c5ab0ce90e66059805f1dd902ce2d280b2831b06243f84115801604541fd414b8aa240bc10f823d172902ce0a580b3031a120c02f855f00160e640c48001081e104c3de8db9084a3b32207c1890abe103c1af84590ada15bc27e849111da12642f08f4c893315b421285e11bd911660c481871d7210946e6440f80be37942128f4687330634567818d0fe202cc02f8ee88297052c04e80b3031a120c2af835f0732062c2b6856f09fa124420788ed048227042138221119a10746bf4399831a120c0a5855f0166002c2078001030e0e6475f440f9252052e02f818d0166103c2b78491139e120c213814b119a104c20e8d8e8297120c461814b1b1d103e02f818d016618fc774814b80d62a12059c5a5031a120c081845904720fdc05985fd129e10bc21e8441100205b443689a10ada13f412088ed031a120c19c88610d9e16240c4879f100617842f18d811da210740a586b3119a203c11e842d0a1e126425085dd11e21a5c20749a1830e2b32059c459031a08e4241855f0166062c2b689a106be13f447689c18bc22ce24d0c56f07ee09046e088c31b0902ce0c684590472120c2af8801030e0d7c21e80b3167217a465849298fe20632461c41d00ce4022400c18d08b21fc63cf855c88b306343f884590ada253c27e85fd0922120c02f8eeb19622a623f8c05f08b215bc777445980be116431fc1871d7911660c6848300be25bc75e43f78abe002c416418d831a01144eb439988261ef2120c55f0466223c10c834b134101162d2856f1c3a12042b68e190922157c00582411c2e104c3de8001106a0fdc0224241984a15b470c855f0016202421784fd0bc223b446142218902157c00584131001063670783990b52061c20989d713820fb412081030abe002c22c8d9514be29bc84c806915220e746b88d1d079208840c643db92ce13a42738a46876b18fc204439993ae09042c085711c2e383c2d2855f00163094404842f030e0e647dd81d70fe23842120c3b50b52104c5148e1d0902090470743af875e27c21dac9d7145215c41ed8a29076a103470e84811c2e24a420443b593ae28a42b883b507b7157c00581870b1202cc4048b36876b275c51485710abe002c70e84810742203c1af8795092e3fc44f883c508ee0f6c26d8e171a3a383c612844312ce36541da8d70945315ac70c49d780be38524b9c21f12e5200603587bd8f7a125c1e283c7079210bc40049c18abe267e005806b14dd26762af87ab80161eaa4b3d031133a1022253c4a707ba0f12461c04512da3fd2416c44313f620223f8c5a5008a0c44206823d0812)) (q (ReplayFast.packedGroup 6 0x20bc23a87bb1f4a100458489170fca269447488f509220fbc2fa903f1de9100625084f31dd23bcc27187e511ea16fa1afcb3f101e023c140c4330dbd06862bb81f9124104be030811501e612d4022812f161a388470a84a10342120470e85f50fce15dc70c85ab0d5e277447e88230d7d068608a8e15161a011423a86f30f720f2c7ec8e190aee0a042858e0e825f04542418a75085e04bc3fd808e825f29d42178483022a03cc25a84a1105e11d420687bb1fe210247d28527122e13bc54588e912463bca030c061025e387c5868189057e12842688e20825f3844030c35f034201843a5818909060454778849f105e26943728efa80c3062424180f3022a0184097849d0c362692097ce9f13463a72030c1890906002c00382bf094220bc23a89a50f761ee4372871b1f2a3ef408781bb073e04bc09881d3079201846a141a19dae03cc1af84f30906045425a81a1094211d43dd8ff108023e94212c9e31d9d068627980f31d26068474484e30b5e127447a8ff488033d2c7a384e30b5e23d47ed43b181e639ac52e808e86bf29d4217848301e604541af81890b4e0ec41dc823f0b563ada1dcc5ab1ef90ec624180f3022a0ec42d587fb1d3d0ec624182bf0942253c23a435f94ea10bc241811501e612d44c9840d0812136c29384ef12621af45458ff106be0ec47498e890b561abc24e88fd1fb50ec6250853b11d226942d58f4a86bf152c29d8f48822b04542008551205e09ac18e8425090615942be857906be25c453a892907620ee4220843d1036094c1b786930d1a0dd41bd861f09b6139c149893102a20a6c15b87b90c161844389860d09b1100608a85650afa15e4212835f12e200042008972932720bc76b84a11cc525f62d58f1092e3000453a892912e225cc4bdc1891da525ce2d385ab1e1525c607980070aa20c74817822d07e2206c1298a6713f91e4e407861b138d02fe0c380be880306240c38f1687e312ec311836305ee0b721afc1150af215f400080f31c36120c77b8e6d1e123b4c2d681890b7d088600184830f861e64396893107e20e8208ac045001e1004802842506be08843f38793088217d421786bd09220114241800f200a045440bc18711e63b1c3578ec8822b04543a280450fce0a3c10e823d0436087c2fa8483001e40144b8878d15e2205c2ae49719d8e103c764496f83121fc60c38eb886bf10940078045200a08843c9844106be0004785896f1da508860078045200a00047858ef70b5e0882212c0011c351006022800f1541088600080451c3631fc7858ef70906138c23b87b91fb2100403580691b7e360c1108ec30fe21094769496f8b561fc24b0c2d10975253e3dd8f9510261742200c0011c36100478545d193c2174431849418b5629b2268c5ab09a124a6241844311b640c420684db101923b62a285530966222a3b5ca790ed520364068930913304c408744598be2116242cc5ab1e69205e2d58f0e8fcb16b42d58efc8f7b16ac6a647ab9df201ac6e0470989021c223d4c5ab15351e7e2408ff48f2f16ac7064781a1321fe230dc5ab0b5a3a9a200c4831132138c21784008863407c3a284308bc7296c81745a789062a6a2ccc52f0d85109646c8921049e0a240e98b6d04290fee2418aee800310941fd8001030e120c4c9450b808a1f9c005828d051e073c5b9821a88b3195c30d86170a1612321cdc00b000e0e6a212c3fb0002061c24184250af2270c22c8efa884b0fec00081870f010fee0008b0d084a38441fd85650af2387c3d084a1057e3fc40ca84c71c420c743f243fb961a00040c38045001e002c2b483fb105a365412185a50e5a407c4f085f91c3d0fee022800f1c2e0fec8028e20884b2c340818001030e0114007800b0afa15a42f18d950f2e385c2d284251c3e12842df855d1f42120484c87c1016e11e426d9031131e10242178441081a0e741e483c50966154c26486b30b4e08f457d8e21062216642f98f00884b15f400081870bc636543cb8e170b4a10942408a9a8f2f104c2d48001030e267a3c9c00b0f3d169e2c686b30a3f10bc28f44258af2011400785690be238721fdc4e3082616a40058425085e0fec3d487af1f7a3fc41ce8a7f08f1109600583c3078e0f2424b8424876b0a6c2d341a181e63a2a0abc0f31c01000600085790afa06840ab848304723ae42d281890b7e0ed23a5c0f31ce1152e0798e9082af068400085790afa01142d283b508b206242c480f31cc6210425081571af111662d28483159e2b9c7fa85bf1f7a136c2a58b3e876b0ed40c48ed6876b120c5678ae71fea2b6477d41a19c1e00042be841708b21d2c2d28fdb1fe22c340d084a1081a0ed23a5c4171c2e16a420981a088b300042bc8e1e882f062470841a1961a12840228fa11fb6280c4d287db032a3e5423d848103420afc4f08631047a173420b41a1800e205c71c40018f2e00040d08eb88003000402287e70342003c3a58483113211642c486b3200a17e42fa881b1d923b1c24886af11e511662d284590e97068470744d19fb6065426341a180021e5c0d0435f801e401426841a1808a003c80281a11c223b64241835f08821f9c2fc81e70bea3b5c35e82311daa124435286af0d2e2e220d0c045001e40140d08899088213463f3874b051e25f20d0c045184a1d2a08ac4830f5500063cb8045001e) (ReplayFast.packedGroup 6 0x21c40528355048e1da43b281e90eae0c8c6e38d1101be07940f08b0b08b61604178857b118a1f7c48141458066051442b4323812222540c4825510e202941aa8247074a05f41c0822d110e249c607832311620b8c198873a8647221c04888950312095443880a506aa091c1d2817d181e0c8c13f88a306520ba439d43238122085208fc1d3012222541c08255030e06240b383231b8e08b4443814710e2303c08f432381222254052814710e1059e01482d30391047e198811e828f024444a837910d605c448385350baa238208fc10302fa06240528355048e03843b483a510ae1cdc39d816705c61474458811f11e902461bc826b0122051c48385510d85089678d86af1e39051e1bc809104d609bc424826d10f609c447f86cf02e221c41ac8887028e040c1128857020a1b7c458832906461174451422584d609bc424826d10f609c447f86cf02fa221c1c3838104aa0cc40a2816305e20e144814163830e062436d4145806200dc0a288c4828f0e04443825510920d64070885706620e1c0b1886320ce054c2a38a870026051a0b1c52306b2061c03a82250eb629840b1445d84fe22ea198c331065e0bbe48288b310c503860c3818900660bbc36f81e106520c8c3a988a311762b8c13f82c11161024629f853d04de212413888ff08ba09b443d826b04920e1c1c080e120ce21240c381890f16024400987971a9d038629f853d110e21ec1c3838104aa061c0ac886300ea0cbc112875f03d2038401887978066051c42b47938a6a23842ea889504e2172e2e588fe8dfb002c00285f505660a5435bc6b7052d00f637e81d5137600f23c7c36304e204f23b0c02b0952051c09144d5830e286a262c4c509a91ca6034841507fd1a0627185af0d011c364c7907320611bce17a82fb0c2d1bc63c787fe813715e404d46ed83a606aa32ac65509ca1f2440e437386a20dca0e3c1c70e19034e00f80d289ef159427b46df84ca1bc22e8c5750ba11af61f687e48933007c24c465f95da3b8a08ac56b022910f62b5843c894f15e425344eb8aea13aa30dc57513e118562bc89de87af00a41eb43bf892e0f241df4611872e0042306c3951f91182e51f8a930ff111562bd84548bd3075c58b45d3802e17a22e8c20307be167a283c0250a0d016602c839c89cf15b427343af8aee0eba27ec02d09f916ce2bb81f915fd063601285770319169e1018015035d156e1e488fa88af0e5408e444f872e1e92110c027105904562f8893a80c3010c5868483022a023c1108b3f00c22aa458a406180c2113c0218b0d09060454047874b093a11d43dd8fa50442278c59f444f808a003c22b42218086113c3a58115011e12745868483044115662178a74889f010c08a808f161a0184022800f08ae26da212c49d0443088453a441781e6398a027d027009d0fd60c4818701e639d21b8c5a51e6508862178b8c831b156412785211242086418d81f70d15059610f8c4c821b1f0c3cc848115dd034e3b0858303de2ea4116860a80870184022800f0086127c069848311961eec7d28f95166a043411f81650ab620bc3728ef508ae3bec2fd85690aee174c76741658086034c24186f3079a043446587bb1f4a2cd424f810300c204540228165096a26940038189030e23a424882211a8a3b040c68ed084431844212416580c201144d2800f0312115c4698ed0821b010c58980d381a604342d68e16821b034c021849f00c2011400789d914661d3c40c8e1908ae387c2e8816481a7010c24f810300c2045408684b501a6385c59d81871c1e0c7470d888f0826109c46740d380862b940308045001e034c0b2c60d1c21034e0c480d2821b010c24f8061008a003c22b88d3082e277470c40d38086127c030866b167626947ed855d1f7611fc23e871d1fe2409c50884790e1e16cc28b844f079a13943e587c70e52034c376810d06e202b40b24043822a010c70a8ee90b4e156c1fa82208b4f04540218ee91c2a120c2d38ef1094211d43dc8fbd11ee3bb22d3c11500863ba470a848300c2011400785a711a63b322d3c18907e5010e08a80430b4a3bb2021c1151c2a120c0308045001e29d457885a7085e200c30a90050aee3bac81780431dd918560c48ecc8c23003c30645d38ba62782306c5772009174615f85d087eb120c1fc83f51019150e27185428c1718dc09e45438a8620822a5c5770af63e2a29dc49d08e9142e3cc87c315dd139e2bb865e887b17c432b8614825f17e42b987e680c304540978061161a385c7108e1502af127c2718b1e80c3003c02280610bf215a40ab848300c204bc079857b0ae610f427381891cc62c2476844e78fca03cc59d8792887b2cfc5848ef482af120c007804500c217e409781150ad215ec3f28ee91d9a3bcc0c489c6825f01842fc8115008a1f9c2bd8573025e38540ab849f082e388470c85ab13b90ec62d585a51cbd055e07981570f2e2b6c0c4855d0796409c1d4842f080e1034580412f80c201142fc87e70ae615ec08a848314ea10bc097823f076104be08a8ecd025e3bca200c5ab0b4a3dea097c1890f510186030812f0e9613cc08a80f3096a3bec788897d1de22cec271849f11e904be0308e1f00c204542418a75085e1d2c11f8ef080c304bc08a80611c2e38841afc2811c29018609784f3008a018408a80f3096a003c241835f0942))) (q (q (ReplayFast.packedGroup 6 0x241a052c8b100ea02140c488a305c21dd4160810300f2215c18c80ef0b1204f4116816b03f6050203cc8b100ea021418c88a305c203bc029809d0b1206240bd807912c604f444a8255045a091c443816b074a0ca413d873b0d9e23fa03cc8b100ea021445182e100a602740c380790eee1dcc3b3904b01222254109888702d60ca418282a3054a240c07a860110c62c0c4824091870e0624123825904ba096c43d88ff109208042389060810b0c7418c835306a2241c43885370d8501e618c8189028e0b044388103021205bc29888f480eb03bc45188b100a616240c48293052203842b085f9000e087444781af12c609440a98303060a05b443188571206241c07a86251c75014e04280df00a60abc077405381be22c40428053014a01e42c4818900ea22ec25d834902f20aac09e836906d621c448381770d92079442b82e5020a024416041e58d9205dc45888bb069206240f2890305ce189416180918ee62b8c3bd873b01220c9c17741e5870a135c0798665037f17e414c417981be22c403a88bb0692021425d8053030e228c149829105c217ec079888f0d4a054c48288630d9605e482380a901ea079203ac0df010a029403c85890632084c09e82ab02d607b4181885700f2162418c813d010a037c0528213055605ac182890303fe228c443831d031206fc3e280e91092054c431807501ea35ca0dfc8a3031215842b782950d4a066602289050c023d0a0b5c1ab035215840acc0070529037e04280a500f216240c48363028a04f416382ab05f60be417b88a31206215c43d80df11760c7410981ab035215bc00b80150d4a03a448288490c0200cc6ae40df80f202941b18589010a051409e82fb12061b3416480df10e20aac17c88571146014c190834d02b20af20a2c3130e9103be18982310fee079c14840e18b120a4c27b829081bf0d8c0b540dd8aca13d2054c187065a18043aa905e810b021403c858901ba02a4163813d085601e4042858901ba02a4163813d014a06fc43d82d505a6014c45182e902d60c4c45d831f030e21c40bb834d18ca417c3bd8091061e218c33583470d7e209c48340a981ba021402980a500f216240c388b101be21c40bb835101520c4c109813d110e0b7c0a3877715c60aa407088a30652319439d40e185be0d440c3818905fe0c0417e8857120621ec08286cd03c2078c07080310b0a21241f388fe8153037406f88711162021402980790b12061c077800b01e6051409e80a9039e15942be857b052612d418088f51206042c3138e82828b22c40a2890702da05f6215829282db17e42fd86be828b0c7c45d887106a205dc36481451146117c0acc77b0619051645d8187050e0d04348814481df22ec4588589030e0a6414885650bf217ec35f890701de04f41a08145904e3b2206fc8b1010a01e42c480d101be0a6414885650bf217ec44e890701de047e215813c81df061c17f8301121e215c4818029003e18946ab8e83026238c206fc085014a01e42c48313206e2bdc435813d0d42150429a890720c2172c47040dd810a029403c825281a303cc0b54085814a09344b74053814a01e40c3818900a6212413488ff010a03441b4824d10e2371c0538a2711c10346029884904ca21ec1308887010a02a403c8589027a08d40c38db301a235da054c18706fe0c0c17e88571146383c07a80f910c623ac2869066810b0294029884904ca21ec03c808506ee07b4129408580a62124130888704ca21ec0cb8231014a084c45d826911fe01e42c48189027a1e3c440836906d60a4c4388afb144e241c2fd854911c21aa405388271bb9014e0528079107616240c480df11fe098c133888710f602141188197033208cc45180ed01d215242a0805302c207fc0f7885702da04f40ac887106c6218c45880f5020a3802042c0a5042601e42c4818712de06fc126822711460a4c2fa8e0f010a014c0fa8857027a03d41a18862810b03a407780850a92153c431848f01f623aa052c895014a097412d88ff01be2122052c895023e01e42c481870312037442480a910e2029412387650eae1dd40a28313063204f416f814711620bdc17c887b10ae00cc0f0414785be062416082c30216041431088f510ae0c1c4818625120e14bc31c4145912a062408f80dd109202a443880a5048e1d8c3bd83a502fa01e481785891176024443181470a26241436583270e760b7c0a2813c828f0d0c10b4145912a047c05488710312037442480a5048e1d8c3bd88bb0122218c3b28775074a05f481781471162051445d8513120a1b2c193873b05ce0b940f2c903070a215a0a3c89501ba21240548871014a06241678db48153225406e8849015208720a2c8b10312040c07982c1058a0a6417382e50c4217d4481885709ae1992054c11f00f216240c48313063240dc09e817102060b7c16485351162238416080a90eee1d9c123411f86ae0d54483886b10e1037e03c80de81bb01e4817889501ba23fc06fc4710bd903762e685cf120e238441186f481230c94186407980f2212413e88ff012222541bc85cd0b9e241c470902f0de901e60488895070209540c480df10f609cc13d888711fe051c43880a506aa091c3b481e901ba01b403a807910c61efc46840df86f2047c06f817310d21e4c48340df870e047c0a281d30122225412a81870312) (ReplayFast.packedGroup 6 0x1d405e8043030e002c0f0866b02aa0bac07c890f0af61b8c074ce0f1d8a089424280e8844b061c11240f9858e091c0c382930aca05b40e783050606383c76281e9114e216c07c88f0848f17d430741e18016087412682490b1205f409e82c700a601d405e804303ea17ec149890f0af61b8c533417d843a09340298075017a010c0f0824703ea17ec0be4247871610ac14985f902da091a0f0c42b03c1098e0c3825b0449078610e824d00a60b5437181e1062a09761a289a883c30874126805305aa1b8c03a80bd0086061c0f082970bea3b24123c247030e096e76186971d89091e0c3821b068a089648a82178d5e3b1a0f0c21d049a014c16a86e3038a092403a80bd0086003c14684f30fce086c022834503ea03840c385e71e4a078479141f5830e3b2207dc18710ce23c445380fb1c1d07a607486050bfe22920aac50112f2123a074c8b90ce223ca070c1871e5212447938f25053a1a5c47840438b12010c126824901a2051409e40d185560b1c07040438086034206fc1891db1010e07981891cc6010c76540d182aa16240c480df05220a5c3a483630ac217d4447821b05d608b4068813d0f9a0be43da80e90922079c44f886d10ea22e4478884710a60c841a686cb0dbd037e2c482ab0566037c14c85f9043600fc1b5817b831212440bd81e783ca3d0c2428e3283cb120c55c417b8312024447940df8556162406f41558b1217ec0aa84bf05320aac06fc36301bd05562fd85890e921544116815505560acc533836b0279055600385fb0b1206241498363027a0bdc0d780ef808a3b2a05ec075043a014c2c4824f017a03bc0aa817b0e92258c0f285fb02e705cc14941e5800e062427981e3035e0bdc14985f90121078e02f804507ee3cf20f0c5eb0bc220da0bdc189043a093c3f8415581de014c10e8075017a093c0c3818902aa17ec1498eb902e717ec079800704a2093c2c4874912c605ec165899682ab014c10e8075017a03cc0038251049e16240b9874912c621140bd81550333062448a8ed91daa1a5c769417b8d060fc20b9c18703120fd40218f1281df062410e824f030e066475c40bd849e16240b9819903c205ec05e85f905320bd407741e184a216242fd8551112e0a620bdc25102aa05ea0ccc5890e920aac4b1417b90e6093c2c48187031210ac4b182f505fe22d442e81051cea008c0bcc2c905fe048a0b9c24b04a2093c0b980d112dd05ce128829702da17d42b09057097e0a44127818703121f3416e837f05be0bec17c82eb02e621cc48a88c1115221fc489885d02ee0d3436583270152180436f82671e323d5c4278837111e1ed41de4173a0ae12fc0c48090817b061c0c4822481233b5c3578ed880eb08740298091018202f41b4858902e6258c295817902de01dc16482ff00ea1fd44f3812882f303cc0b7417381820da4295816f0a5603cc2158077897e01dc0a9c4ef028f140c20340d18b121d2409e82ab05920a42048c21d06d20344029852b02e6024408fc58905a600a4124829905221594487811e812308741b4825304d6086a042c6af11361c9c4394077897e13ca03ac2990bf613ca029c077043a014c04280770e9201d42c48189049e09444b182ab05960bec17b88a31206086c0488a83035e158414b888d0331024645188bb0312001c5a084bf0bea05b43528907120a209c3008f5680ef021403a8053012201da095c9270279024618c83130b120b2c04841038186276c063407786320c4c04280530b1201dc048c9630c2604f203bc31d00ee2254081835706aa0242081c07505ee21ec03b889504b20be442b817b05f6240c36682df04fe228c18e8053013a062412380a9074a241439d85130656218a03bc07505f6240c17c885709860bdc43d82df04fe228c18e8313010a084c443812b035206ac00b856f00ee054c35288ff10c6241408185850c021f62081c5b90b76241444488d081bf00fc10d408592de014c127821d00ea0b3c1638589062604f40298455049e40bc35f8907112a0b4c2ea85cd11c223fc13e89db0c0501d60298589030e22c403a808501be40bc08184550e42236403c8565043a086427a83190d1612d435f830311ea241c42b862902123a0a081c0df205e01d40c38189020617e410e8f1b0632051a081c075010a037c81782930632040c0a3c6210312061c78e86bf0da5040e0428075030e062478d85f90205037e042807500a6061c0c4824f04a2037c081c29500c23c4a06fc187031217e42fd816d1e361b4c78e408580ea037c04240ef8856258a06fc053049e25ba052c3190439021603a8053010a0bf42c4821d06321a62042c8b1112a0d3c04e8187031221ec12c82e3048e1d943ab877503c20b0403c80a505fe0212052c1030062061c0c48141010b388c098885680f300940e440759162014c04e8589030e062403a82af05560acc4b18895205e0d3c03c82470eca1d5c3ba808510f60b8c0f081e305820b0c0188581020618840a0866310ae240c08281788123037c438408580a6162415782ab12c6065c10c407984b2095c43d8197110d01d64588053013a162407780750632021403c8857014a1d94048889512c6084c181816a812316240c482470122095409e40a580f2215c4588075010a0c7445182e103121dd41618621014a0c1c0a3890302f321c431280df913a)) (q (ReplayFast.packedGroup 6 0x4f405e84b301c3151c353826303e9037e04880a90086136c818852d013217e436085f50aca16242048085131e014c0c3821d0436148408f878508a2112c259802d099218fc07d8ec503d23b22054c3190d35026602184db206214b404880df01520c0417a82ff0532026437a80a71f1e05c451184b28153024406f80a90b12010c26d90310a5a04f412486b3043a1a6413f8167013212c206fc0a90b120a5456182c705aa12d409e82490d6502a6189842b052d026626584c90b12010c26d90310a5a024414a829908560c6437a8f8f014e05c404c84b50d6615f401682490ce9029e12780a900f102660148122812325bc029c0530556024404c85f5142e0c1417d81591505026606f805301a2029c04c80910556086c583849101c1037e02980d1014e010c26d818901be08cc0de8981084d034609580d0814f0264053809100a60aac02184db031205ac2048a8b0f0a03860c481e711e2218444f860111de0c1c42980f51c21029e048804309b606240b69031081208642118511107a029c76c409180a60dfc352805305560dfc2fa86a901c2250c163815880a71624029809106260c6409e89270d52038602184db0312143c06fc40902d5024602981770e921a92029c0e100a61624440405381c2014c048853f0a7a010c26d8589031205ac386819901be19f433788be81c3010c2c4818906260c6409e892702d6014c18c8589062604f44938099045a0382029c58902ee0c4c18c805282ef08742b782b30bea16240bb817b052e1d24003813d045a06c20bdc1770b120c4c109813d04da058a0bbc31906c612ea048c04309b616240c48177045a08c409e8319014a258c126836306d605ac1cb9031131e112c0be81a502f615a42bc8091033105f6149817b8bf205ea0bbc14502ee1624493813d06321ac20bbc04303120264070816a82db010c0c4816b9db2138c76740e18086136c2c481890812263c10d8219063204f4137827102d610b42888a8b014e3d546c68f450f061dbc24086490b72220a053c1891da61dfc6bc409983123b52042ca8b0989014e09e822d0fae058a021c043063a0c4c0298845010a014c021831d014e03840be8177013205b40c484ef0a0208346c58f531e8610740f388cc82fb0214095804282ef010c189817712f6014c18e80a701c205b42fe82eb031205f446b841d1d9505f60c486971db105de04c81891af102660298043063a029c070816d010a0c4c11980170b2e02620b6c503080613c20b5c017150d058e159856f0355054e16b864a81c3014c02180a7063a03760a984f2810b02144b740a98632162417e85d90d31021605380430632014c2c48085097a05c4169824f00f223642b28219044e2b0a042c0a900860c641898589010a093c30180dd058e071c09e82791241037605480850c06141c12780a700860c7418c831300a6162403c88d904f2159409e82fd052a13bc42285010c3a018407040a9808605d40294085814e010c18e83190626014c2c48187010a084c124813d058e02a41b7802d039e07dc2f784f309de13ec28285b71d8502f616380f300520b340bc80dc8153010c053831d00a613bc2a485030896101c27940858b1202a435980848153010c18c83130b1203cc16980290246059c181816c810b02a404280a7096102a6053854f089602a410c4085814e010c18e8589030e03e40aa80bd01d21194233846310a2058c0428ec682c723f444985cd11f102160c381631b4e02147424163830e129475e40e98d66112a05ec15501f2061c3a880e9103e1b543fe8dcb0e4a369a054cab3103d029e02985290a4e1504021831d09e6101c05e80a7070e0aac0b182010152084c830881e815302f405380530a4e010c18e84f3080e0aac0b181ff070e05f409585410a7a0c4c0c480a9052a001c21687b720ce078c49f40a98a7e02f429e858900860c7402984f3091a029c29384070556058c18281ff05be04ac29585290a820c4c0c485610bea210417584a303ce220c43688f1113e23cc42388ef02ee1b2c1ac82610151029e021831d00a613cc2938407017a05f409585250a5614fc28a853d06320c4c2c48189027a095411682190fae1234137816b05660a0c833859503ce0bac0a1888310da21844788853108e22ac46e832f0d96029c1b9417d86320c4c2c4827f02c60bdc0b6c68b0fad058e2a0853d037a10b400b81a882570c641898589124e04f4163831906261624493813d03da0aac095855f0aca0a5400381ae82570c64189858903d600140958561050a1f4c0d7821303da1a62095c589062607ac0058319052a0aac09540bd80a61494294896f017a05562fc82d50af6192a05ec05312de149c2c48043063a13cc2c680530a56149407c85270fc6061c05e8dd31d06176c79840bd80a614ac29280f90a4e14a40c380bd126a03a207cc0f30eb103a646f88fd0baa224a05ec0530a4a14ac294804306320c4c2c481870426092409e82df058e02f449a847910de23f444288af0f7605dc36483590c4a3e943958301060a0c1c450887910aa0ca412f8163020a00e41d58e78817b03cc2054075807e1542021c053043a01d405e804312de087412682490b1205f409e82c7048e014c03a80bd0086061c07c82990bf217ec0b6815503ea0bac07440f9843a0934124858902fa04f4163824700a6) (q (ReplayFast.packedGroup 6 0x8c308432f8d5629a2196c43b03d50c9e2408aa284530e240c2838d030600741144325961e09c2191c4770643000c3e1426782fe060c13341dd83ba0ff218fc17f03060c7c4b28955021625aa18fc31f1582041c4dc431f821204144e4426785ae048a132c5450a9a13b403e41f78752000c3d141dd8f5a099203bc01d00b9010e0308429072e155c2a681bd043e103403b81dd00fa40c4109818502fe07dc00280130186287c0218c6283ef15142ab80111f62008422541dd80ee087c206806f03ba010e0c2818303ee099c1e48fd91072018a020c04300810c4602186f0861f010c563430d8086239a184c04316c90be602183f285df010c26842eb8086268a174c04308310b9e02185be85cb010c3cf42e38086313a170c04315f1088e021822285bf010c59d42cd80862c02162c043159d0b0e02189dc8583010c2e042bd80861b92157c0431f750aa6021897e854b010c7fa42a3808624b214ec04306210a3e0218fcc8457010c115428d80862692145c043081d0a1e0218fc4850b010c4e8427f808619b213ec04314dd09ee021894684e3010c36e426780861b62132c0430dc1098e021901484c3010c396425f80863f6a12ac04315cd091e0218fa0846b010c2ae42178086280a001c043000507ae0218fac83bb10a420185570a9a06f453a8c26811b0afc252867680ef155c2a681bd07060e3411d842903d6100c03785570a9a06f410f840d011a01dc5e48043072e00440168c631f6a27a46334077808601bc10f8545030a05fc11a86031232084c0ee8077179507760218217048e010c0ee42479636325a11acbc918de30244de85d70e6501de7d9829b00ed085e65783cd03ed07ae2ab854d037a087c11a808d179210341cb801103d640c410b802d18ce318c63f8c0903aa300210bc5450aae112a0f5d031085e0e5c03e8553071206140bf8557071a0dec4fd860300460f8c103821703d60954123811d05ba097c1e68c971896338c0ea82bf162d097e4df893318820afc65142558e6232ba123c2470e62325a123c043137e0f3466d8cdf0d1e0c7467442178086155c1c685ed0aa60f8c5ee8217048e247c5f0868f063a2fa2123cbd3179a2f142a9854507120dec16e84b70d8a2f9415f84a50eda25dc2e68adc846b155c2a681bd07060e3411d41eb83d608d41128a6318c508d664d89bf196908960ef81db191d085e5ec8b0517a507fe2bc8aa083ef010c51641f580861ba20f6c043201107ae4a68bd9079a335a0f4c4470189079e015875c83c715b42d341e18bf20a520e5c273041d071e2fa8a88838715b42e8417383da0aac0b981af0abe15840e7800b052906662b281c305290626159856f0809061e1e590b682fb15ec0e5417b839e09b40e84177899225a20b9c005000e073c2b2829480eb00a403a417184f203c20b6c56d083d0566011812882ab0074091412b89c63bca08fc3ef09f21e243e484e481f708cc10a40f9845a07ec0d640f58bea0acc35b40e98afa1262070c2f50aa2275481740d185b600a40e740a7947e076c83d8308812317d414b407595860b4c2b281ce80a715d42b440519dce138c76e40438b1201442fd831d0122010c290902f12c625bc1558173097d010e04880510086136c18e85fb0d261624029807505260d9c10d88d5043901d6028902f00a6014402184db063a17ec349858906d601d2029c05300a20ddc1c38a3480a7024402885fb0086136c18e86910b12014c1268249027a0344163824705320a4c00789c511a62232048c0510bf6010c26d831d04ba1a42029d02f00a3010c0c3805300a2021676484e31d7d0146048804309b640c4204898f015201442b28085049e148422286fb04320384301816f05a6029c56140e18b12022413a89b3027a02661638722810b010c26d9031012202a402886f50afa15ec042898f00a6112c29a80f9023d014604280910152010c26d9031017a014456280f880a3024405e809900a102f61cb85210a0e1e7204cc0910152010c26d86f52061014604880a90b12010c26d9031131e04ac0748099027a0b1c0428155017a0e5c029844b005a2144008890f039e014414a81f7111617d407040998b12024402184db2062263c09580e9010a05542048053062610ac10d80990f0a114411a842d0a1203d407d40e9849203a2095c04309b60214048903100a614cc2208155023f061c0fa8ebd1cc2085c24f88fc817b010c26d8091131e40c42c4800b023e148405e8a8b025614fc246412b9212112a08fc39700a6061c147856901bf011475d40bd8016010c26d8085012202a4204903100a6162410e821b0a4209243c284510c7e1bd407d815501ea0e5c04c853f017a19945328305039d02f62fa85e715fa0a4a04cc98f072e112c42884d3130608ec1bf86670bce1992042c0910152010c26d84092062014c2c4852d010a026400580f301be02f410e821b0f0a114431f86f501f603d426484b30bf20b5414940f5830e3b2430c818703d23b1206fc57b0afa12d205ec04309b640c404880a90132002c14486f5051e0c4c2c48085072e014c0c3856903a2073c0228249027a0c147c78e0f0cbe121440b4099812202a42c480990aca17e406f828b017a1acc0e88029096902f602184db206214b404880a90132159406f828b11b205c418985f90d8217d42c480530492) (ReplayFast.packedGroup 6 0x125c15c83c50b0e0f24024407785ae06fa037c089136501b61d0805d9f7a095202dc0ed0dd6125202bc3430e1d010e2bd8aa0806f138c1ff4035802a05b2002c0050aae15342168035000a31ac021840d00b6154c2ab806d00ee1cfc02e8c251792015c63181310a32320c10c80a10afa00dc1f58a1918f500de1cb85e6806b10a400240338b4a08d2002c005006a15142ab8407006600dc2254035806a001604e80bb18d601bc5f78c75191601ec03b85af10be00145e4805705d209f42ba8c7a80df01bc03e818502fe06045f78c75012e01ec0358213000a030c60440bb813a02ec0348c74817702746358c75191610542d784e3050d02e616a85b281430e341bd89fb04a5027e24f8340813b15142a68a3a81270c2c13f407b830a060403d4077802601dc1a7408b8b5a10e40ee407b812601de021873e80bb06040c2878a80b701dc61e403780660e341bd902f01ae40bc019838d06f6094c1ca9005063a17ec1c1854d005a01ec01b805b05aa0cba02dc07705320a4c4c6819f138900de0168395200a017418e807d00de154401b83c90aa606141c18557071a060c2b7823b07d60d3c009804300b6331466481d313fe07d43f6407ba05e0e54802805d063a01f42a880370066154c2a283830aae0e343a88449080601ec2b7823b069e0faa03dc5fb0aa615141c483830a9a19a4565890d0d561a3202ed02f063a17ec01b839500660e0c2a685750232179c355805d005a02840e7405d871a0dec129403780660e341bd803710a228d201bc037072a15d44f6854d0706022c2b086ab0ada00cc03b85530a8a0e341bd831d205e1a34259863d04a60a644e28292806f01dc2a9854507060e3401b802d10a215f42a884b305aa073c02e823b0afa00b42c1807a811701dc2a9854507b101ee1c4838d0422066c1ca8077208223b202ec389030a06041c6878b13a6084201bc08b006701ec019801b030a05fc30185530712155c1c68183006e281c104801507c2017203dc03300360e0c1c68037017201ec2fb8865013a004c11d855080f700dc05c809f00ee0e241bd8033030a05fc30182dd0bf627b40c281830ad202ec2b6807a813f00cc00d8037017206140bf860300ee0e241bd85650ae6027416e8007045101ee1c4838300f502760c2818300ba046402d4033806600de4fd8035863a0992019c09f030a05fc301807707120e0c2ab838d06f605540f58035188a00cc1078ad7079e076c83080f7141900ce03b818502fe180c01a8c45176202e40f481eb02aa027c04e83890706155c2a6838d030609c4432811d189225d41038c590d560f3462a892b12b626b44f98a0f0d3a0d442f68033141a14741348372806b02e40f48155013e06140bf860307120e3409383cd006e32ac43282071926075401a40b9872e003405c403580ee0e241c1838d06f6295c01a4037813e0554093818502fe180c03b85530a8a0e241c6820f006e12c401ac49f030a060c497803512bd00de03b85530a8a00dc01c84b1030a060c24f891c824f07a42fb81eb02aa027c0c2817f0c060e241c1854d071a0d4c1078351063e0c742a8807d024e00cc1aa82251682188c355868d0c762a8402f81a5097d0d560bf8183141100ce0c28183127a25ac0198a0a86a707ac138831f06a301dc2a28a5284e307a42fb81eb030a05fc30183890706155c2a6838d063a01f40938865023a081c35585ed0d1a18cc2d141eb8aa6155c1f141e982aa07a40c2817f0c060e241bd807705ba17ec18e807d053201bc00580c5085e07aa133c5fb04530c7414c41e980ee28720aac09f00ee312c0c2817f0c0632bc18e902f00fa08f4037812703ea1d3c0dc89e103b607546718cd710ca325a05cc545030a05fc2ab81e8813f099c2a2854d09da0c7403b8bc513f62f4c24f818502fe180c5e6806f09b6087411e81eb085e031400586ef00ee2f1415c82bf037e2f9203bc27101e605fc0c1807705ae05545e4407780ee0c7403e809f0172049e2a2854d072e13b205cc3d701e640bc1c6837b0022008c129409f86a209c403b80b9063a1fd415c80f3097e0a6c2a8902f043e068c11e809f179502e609383c907ae007411489390aa101de1a98127079202e403b827117910d4e2a985451442125c643817f030603cc09182b906a605fc0c180f302460ae41a88271024e0f240c281bb1fd23e4c0e9823d00c626121a9c74d032a131c645427187ae319c0938553030a15340c18271006e00e46128c6b091a120c48d42718062049c13889bd18d509c609383c901e605fc0c1802b0c2a04940918c87092e0ae40dd874f0e9a1f040ca863108f2136c03e831d0d5e322a045c31d0115099e18e807c824f049c63780f302fe060c0158125092e3094635848311f5049e09383a301e60f5c2a98545030a05fc0c08183095e288c09282b9004600746338bc91812321c24e8a9d0a721e8c0ea901f18c63e4c3c58805143e2442093c0f302fe060c16b8155024e2f220c7c1d50325049e079812706a21e6c7ec8fa504ce008c00284c10536063c50f8270831f06140c0878b0e7e318c10f818e86a30f5c633412782fe0b5c0c18a43024d0d3e0c281810026024a112c34f044a32d21a7c1d503b6326a1a6c1f50e9d063e0ea818e86933fc412f434783ea29621a1cfa5042d0d06190847880ef06140c180768663))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c6bb80690826157c0678032850b35dc5768ec3083a17f459c855f00660a1484c87b1043e1e9c18f8d3b1d7e008405d80df043110d66e184351df50cee19d8704867b0cf415b8387047501f621f807c874b10241d2821c88eb009c1e04471804e031a234cf9513c10f8623483e088cf02a403d44658ad2118e022835288bf179410e445d91b6140c06a4459a016226219ac299066a0a52228c2bf15922ac431843b583b6163a17ac48b05f60d3c1e2414f88160ed421e41138912044c0a741078cca041c264812884a303cc1a9405f893a1fa201fc03f059604f201fc0450ac20a5c14c82f50496094401f805e889b012c251444980d635ba072c07b0232006c0728102886f0924189807a81ef1abc07b417782ee190a1fbc5c90b1d0f6e2d78260878f16ac6c843c3808a158c1bcc015188d0d1e2d48821082620aa190c0ed06321482181c49d090a0c82137c1fb0469098e80f81b884130ae45c98192837f1d0c3a78a4a830b004c308412184de0a52064c3450bc902c61bc8120815f086403780c8815b082414a40ab815606fc08884df0e3a02bc13140ab81561e8c1d680b1015a0d1a055d01f135e02ac7c9417b8abe0b54016817b008a15840c2890f052901f6222807c84f3018475d40ef839e07440e9823d01dd048613c8102822f0c0c4a240f78b4a0482077c29d106208aa05fc06b017d017e108821a808b011422880ef0786017c08b829d1dc1017e228805f089a0114217843901ee3b721e1c23d014103be0228ecb00be113412180ef08a2011432f8ee11dc615ac1e1845b07323b7421780f681df10dc022848501de3b8402f844d0486114402285610abe002c2d28b27051a098405b8497203e0f1c7f4842f0572177435686290c963b9206fc42f0891017e28380451d96011402f8edb01be0fdc1ed845908b716a4223445987b6037c1fb83c308b210dc2d482610e8a01142428ba1051a075424b861b1a7d11661e1856b008a3b8a1edc0451dc1037e0228ee1008a017c76d80df008a197c1fb85a9048e02dc1f680450abe002c21b82c1090a01441468497078e10bc81983da87ef11441fb80451db91146022805f1db511360228db6889308f414e4447886209821d7c1f505c1045e022807f01be0f0c2b58437008a017c2af800b1db63b8477183af0b4a121469f82e702623b94520811681bf0f0c2b680de886f011470943c3808a3b7a07bc55f00160f0c2af800b078e40c407b8406885340c43f184bd0a410fae2098821073a11ec1e483ea884f185c30e84cf15f90dee15c81e084df0dec14c412d80561d84096426b84d609bc543442383e2161a06bc29701ae078220fc5050d5510662b5845883cf03cc0f341538bf2054a0bcc0f302f1082617e8208866717c419940e9802a03a20eec00f03b903e600a80f8881f005424c440b8ad6230a132c2f704c90e9619d83a480ef03cc03b44038aee1b5a1ffc021094d0ff624f82c287eb008400a861087e7018476543f184de1fba1f7c6910a521a321dec35d007d0826139905a840f081c1de8208868710ec2d5834307590fae21e85df123d0f9e1ca81fe85630ab4158807a87c7004c30641fba1321f04384404f87960b340278234824f01ec09381fb03510f663cc87450f223e540dd819306d30ae41b443d7879627fa1dfc02d0afa07321dec1d503be38d2103cd29040e347a1abc6c906ae146c3b843a58d0e21121c6c3cb0cf50e2e0eb85c482eb05d43224389887608fa1c1c1c715fa06221bfc6470c860d842cc437b82f60744487821086e700cc21d899a833716bc0cd436f81e617e409484370c8d0db62ba85e686d30a6c4c841eb879607aa1b3ca151dc905ce163817286b30aac01f435580d607d20a3c52b06aa13bc27980c1028d0d562958af686a717ec19741e78af212b416b8647086e079a1a8c5ab04690d3e269866486830e5402940d786b606c40d782f701ad0cce2b9864086430c8423a432f863a07a614b81e905310c7e21c85ad082a42120f4c2f5043a07a410d43078afa161a179c563043608640d887b704da08420cec3cf033a231a174c2e907962a92174c9a71dd50b7639e8590851f16a420982cc80b3409c84c805907510a1e1488097043509f61698720844b0db4112427185ee01ea0a7c4ff0666053a12ec25d0d4909a62408475077e0e7a132c35b01ad001600281c6846f01a40f64229863601ea113c06b051d089629b816e80df11ac037410789ae0c1c3324105844a04144af810b12b10416082810713ed08964d88953021226aa108c33506ba01ea0b8c46702e1083e342825e8413388c0ed8e2a840f075c69041eb86860ea204ac0951ed61214721411f8a2e113408f414185fe05020f4c363007d036e29380da83bb017c2b441bf9f262804088419f8b563182090c5e10242085a0cdc4e3051d061614c829516220cd403d40f583b62392002c00501e9060e00286fc81c300140704181800a13da0bfc00509cd05b6002858c82ab00144b34151800a260a09ec0050bb1049e0028236823300144b140f7800a0bca076c0050d31035e002868a8177001440440a1800a1aca01fc005007d02760028594812f0014113407d800a054203dc005027901262be88190fda193c02485c715d6162c0e983c90b0e214415c84970dcd0126327802d0afa20643f6862b0c5a) (ReplayFast.packedGroup 6 0x29e002857b01a239a432b856b0b3e0f2407e8aac807300140e9803880eb00142bd807380c200b4038c5f905aa048202ac1f91a860f341308b8f0e8a11ec0c9829b081500e616a8306806b3afc77d8ef7006a3be402a81d300710156240800505ce1824734829b00e900d677d80350073001415182350f9e409c01c8ee9093a01541eb83731a863bd40d08dba807308d4002857d1c2e120c07a4035806a350c6398c770072097c11a8ff1032a409c0388ee9093a01cc77a84d507960b3423e80b5023e11e2039c49d0bfa00142c085b3057214ec23c86310c5e11f423f86b505e21952038c0351a8600e477e85f300c200141ca857d01be3bd40a68568806b074c2fe800503be3bd458e8577006a08d477e90270be601545f68ee880ab127449b4039800a1abc12f8247032a02dc01c8ef500aa3ba407e84d480ab074c1df8307047a0ae43514039800a16cc15c82ef092e127430d8ee8806b001412380b7006a125c250849d1cd23ba4660851f20ed00d61a89027000a0bbc49b82b9060e3ba2006c3b704c20ae43a2813913210016767800d00723b7470b848300aa005403080051df212440388ee9006a01cc734801d05ae22b4008403580e23ba40308015000a3be42fc84830572078414c829b055600d477a8b09071a061c7348799092e007435c8128806b00d410183bd023622440da887680e3018400a80051df215e401081fb050a08d202acedd1d7e01547748071045501ce2408951093e02ac11f87bb1b7610bc38d8f950036056c08840718bfa385c241807105720b5c7348b09093e3bd458e85730cae0c443dd88ca80e3385c24185f10bfa01840f082990536266477a8b1d0ae6195c3238643092e0d8415882050ab6167a02acedd00e2015477c4071804215e470b81fb0e8620443c682a1010e2af477a861b092e20bc2de8ef680ab00841ca8edd00c2015415c82d11c2e120c0388ef50dee17a43a7909903ea0e8403980a680e30ffc2bc86570ad60f7c20c859f040a0ac202ac5f900420e5403081e10536385c24180df1dea075c04380550e861c5c08083a700e2029e00880131afd00e677d800d1dba00e477c80a7021e3bd40898a3d1dd1044e76e801500c20e54599410f9df2120477d81e31c2e0a6c155810f1dd2127450a8303061e20bc3dc87130fa2040455e80710b6216ac089410f8c36272c0e140a79d7e3b741158039801a3b7403080391d7e005400240399dba3b3c01c8ef503ae029c14283b6814f018415c89910536021c7ec828504a900e677d8edd0ad617d470b848306823ba4142830e801b00e476e8d431d9e17e40538ef90902043c75f800d05720b5c3058e691dea29142b68438801b350c240800d1dea0f540ed87f9026a1e4484c87d507ee08d2006cd43021e3afc24085f90ae606ec7748a45079a26547348497023600341b741bb9c2e01840f0829b090217e46a181e71cd20ce438a87170e261e5440887b904d2181c38483bb1315043e240810f057207540dd8b170e9e3e5484c8217076a0e82087c1d5090217e403081e10536063c19387430e823ba43e087e10af2181c3268b690c8d029e01c8d431dba0184767810f0566060c0e384c1057239a470b8483014e1de477a8ee909d61062087c5fd0c42350c7678ebf03b20ae416b8e69021e3bd41ea860b0bd20fa41c5839308fa0ca41768651048a0a9a087c1d905ae39a46a185f901fa1de408741d99d9e350c75f85f900c2078414d8e170906261c20d8ee901be3bd201ccd431d9e00e477d410f81be3ba207fc49d079a265407ec4831c2d03d639c828d0056128473440399dba043c75f82571df2120407a8ef50ada0a7c774826f00720d042fd87e48073095c77c848101ea3bd414f8ee90aea043c75f856d18e6085c11a8f9510261c5c84c87c11f2606ec1cf83a104b2074c0ec803907920f4c1e8859f1c2e193416080fd13de03fc31684f906560d5a137c5751dba0afc734802b04f617ec3f2826e84af043c75f8061038e0ae470b84830c163bd412b82c91cd2128422c8ad084af01841598091038e0d6c12b8163066e08b403d425783fa051403d4133883a01b2087c1d504ae39a425082bf159211443838b170e9e3e54194871f0f82085c4f58899021e2b4441484790a4604cc23f82a70cf21daa12bc1d507c63be424385fb053e3ba412b81bb1f2a1f9410b429f879a202a12bc4870bf63bf42b28c7318ee1f9424081d5046a095437c8b8f0f823f641e483d307a227a40c7849304ae0a7c24b847309ba138415d448783aa12040308ef70c120a6c14a82b9162e06ec3a78f95213219fc10b443986823ba21f1c061050a0da60ea821704aa3e547ec81bb06d2063a08dc56d02350ed62da8ef686233e9418843ab846a085c81383119f2a0eac50981ba850b169477b41358ff22a4c09a414d844605346bf427b8ada0d02115cef91c2e121c15086091ded07362b785d281bf15ac1a04001872a000459940cf95da037c75f80cf1d7a17f459c83cb1d86016401940df9d8617f459c8aed019e0a3c75e40cf9d8617f459c8aed008a157c0678db3050a09ec75f814d0546178469d87cf07aa0ed41158eb903a600b40b680df039909ee0678db31d862bb4035843904f5033e76185fd16722bb42af82211d7e033c69d83d50621033e7618aed0abe088475f8027008a)) (q (ReplayFast.packedGroup 6 0x1402a84fd017e36da070c4831b29015602a8001000a13f407086bd01d503860358dbf058a365202ac39500c2038402a411f85aa099a08dcee11b6e04562d4806b055d0406209824f080610cc3988d4a801b273470f4001801a001400081011d950426219819a82033b64769854309063842000c00d1d72042476580050002040476640019d96001476985a9000104260068ecb1da20014084810b9daa05dc769410980c215ac0ad40d19dd63c140ab8e6a81270ae41db40879656388203acdc502363532018c5f906fe0a62006c17b012613cc0188005001a3aec0288ee71dbe16bc0eb82551fb201d409c84c080eb16bc12f8ff1042e3e542fc8e650dee2cac15c81090216125c3258647044a0e144ab400d806217e40bd8093000a003403a81530b5e138c068808700ee053c18586ad041d034600284e30b5e17e41ca8061000a00e411a87b10e520b946a48115055d01d60028ec9010a05fc762400d82f6018401885f9012600140c3811f0b5e138c01c8255042e097c11a8fd91f2a3fc449880750982078482b82b905960b44006835501a2075c6de831301c901d614d8074823f3c140eb8061023e00320bdc093006200140bd80511dce16bc0c781b5836a3b8a0c7c18f1dcd06d61608e1282f7024c0188005036a054c00284e30b5e08d43e0893102f506d60da818f8b5e08d412387c120520bac595847b092e10f419986950d5a1a0205cc5f9017105ee1728e1c82a7044c78740e983ae03a208dc72f1b1104566c2872f0f5502e603b82d706fd024e01880b9022a024c08d85f71db607740a98ede82370e5482080450235024e2fb80931db6077419740938bee0e540498340822b045401880b9000a05ec22d818e82f73bfc4a589c2823717dc197408780c2097c12a8ff11fb2046c0eb8087076e0a6c1bd411b9e023bac4a88e6a822b00c405c8005022a001408d817702f504564f6856b0cae04540c7c1291c3505ee1628e1c8173001475d817b1d823b0c20985a902ee3b1405c82cd1d7902e61ca80b882f7001476185a9048e08d43ed90990b5205dc1f58ec482ef16a4240805d80ba20820a9c17b04cd053e26082d702ee054a08ac115043e086411e837d029e3e540dc81d3109a167c23685ec829f16a43c887f307d5045620985a9029e11ec1a38a970d2a0a6c08a415b82b6099a088c2df0e9502d62fd84648127044402a403984c21d140ea8209007100c600280b500623b947738ebb1d9616bc0498edf04be3fc40c785af04aa3f641ca81d707b6407c5648e651dc2028c6bd8a55149634fa049cee709c63b942d7825507b6097c7ec901f1fe2024c69f81d9031f063c76d409383aa00e40c98ac905720a6c03f8093052100c600280cf016a00140188ed902d616bc12f8ff112623842018c0b5000a00c40da81a189c616bc12f8ff112620d7a0c7c49d165504a6241810e8063068405a84f3000a06ec09485af09c6097c7f8893104aa3ef47ec806100623474010818f07920e742098e1a831f070c1e240318062075401c8369031e082c15c829b05220c2c10786250c5228c43308a248253001478286bd1e16095420982231f7a1e9c09441bb8376001427185af04be3fc449881d91a3a0f6c80f85af04aa3f6452541d98c36070e24b8b2a837700140dacf0b058a38820d0c0b5030f00140428ec90b5e097c7f889311c1d05fe2d782e4800309547de8223152235e40008d3c82533c2c6a680011b11047e2d48f0a81a31bdc6a240018026000205ac00501a20ae4094811f1dbe3aec76581d70169047e08f80d082f70ae42fd831d052e0a6c1c5415b900203820a6cdb91a821cbc6be412981a20ae4002811f1dca3b2c77085a9025215840884129842e204c2fd83411db6127457483aa823f0184070c5fb01c1046e78381138902043a077c0ef0009044602280e1863a038414b410f85f20af40f683f90aa904061478ed281ff3bb41628e1481fb127418640f5800a3aec077cec3058a383a074c3d9149d034602a800f04cd033e78482c51c3d02d605a8ee08173033c83240b58b520eda055cdbd1b021cbc6a240a783ae0eda03ac0871c3101561338045200900e60ea83b6800b0a1400240358246201c09440059dba001401c857b006a015477c848104be095411a8ff11f7a01d477489511cd203440f781f11a861fe477a4075800a00b42bd81fa80ab00d401c80551dd201d477a80050af615bc2078d43079a01841fe82c304c239a424b870101a200a416d812903a629da03ac0050af615bc2078d43079a07c407e80d1155a39a202ac005007215ec016823501fa1ce201ccefb00723be4240825f1fe2015429d8ee880ab00e477c82551f7a12040308035000a0e5402a8ef50ff20de46a14055805a15f421182f510fa0f2432940399df600d401c8ee9093a01541618ef480ab001440a80ff1a8500e601a856f000a03a46a180391dea0f5412a8fbd01fa0e7a01cc005006a00b40bf80171c2e35fc24181331ded00d675f80051dba00d42bd80391df2120403a8ee909aa3bd402a8e6901a207e46a183cd171d015603a8ee9090200143bc80b91a8500e676e8ef7007202ac77480551dea26d412a40558072001402a80a68157115c055404382f6010a055cef5000a00b477b857b05aa03ba01cc0050af6074c0688e6900723ba405383fd1de9) (ReplayFast.packedGroup 6 0x15c03b8e60808f40c402384db05ca2c8423c409986a607aa023d03106a6011c0b480dc810302a40f98025089e093c21482190df6040c21f8275010203c404c807a83f308d4240898905c904ce2408132824b2b846bb40c5881240c44c788250895020e350857705b203b46604047872e3edc011840713ce031423581250106011c25141f581ba40c20f9c0a9017a093c16985650432059c04b8294837712940dd41eb83d63b1a0f8c3750702094c37d41ef8a4e1b1c27741ed909619120f5c153026e08d2019cec702a600cc76141e78562264205cc49d098d01de2b980b9098201dc32d86570d11077e21d8ade809f077c1b8804e83bf013c0ef85a51e2d077e00d813683b725b403641d9846a1f0424f8a7100ad06fe16581be83970b2c0f0404f800a3b0475e804f1d7504a60948e3c811701ac04541c38b563d82077c0ef055d06fe156829483770afc1774171802e1f72065c5ad10b1030e0658171018506e6782829d1e1506860d0828b1ece0a747b641a19ed20a747b740bb814202ec11e842f0515066e2d28f0a81d716ac075418f869e166a0c6c2bf033d061e0d781cb036105fe2d485af1edd05f63c0823482af1f94157405d8b5201720a5c24902ad02c613680b082930e0413540d78bf2035a09fc24d086d04c6237844c81b7149406d40d38786034a038c57b00e1046e0348448801300241794111808a28ba02ac57b00a9033e0c580ce807704c401d40fd80d20eba07ac49d093e3a6a071c483054903661a689e0819f006c07f40c9883e1a32046c31d097d01fe20a8483046d006e0bf80c900fe023412880bf1cca3b8400d80f51a7d006e368811b072e006c071872f01fa03642178377027e1c3c081839b0f4608f40e98262811b032403f811b011a3b6c0678d3f01ea3b82046c0c900fe046c088817c80ff052c0c3843b048602fc77083991dbe0d4c03f8149011a3b920a5c14b02f9061e05f8db6829702fc03a814b0aea3b7a0bfc0bf1d7505f605f8eda82f70f344644177846a054e3e09027093a29ca0a8c5750441046e08d8407206213a40a8411b888a01f40a88aae8113022408d41498ae601d207ec39702921cba064c5fb00ea03f4064414d89061092095c3cd00b206fa088c2210aea044208dc3f104310446067844311b606cc0888a75040d044620680270a7e0184306808308e22b4c11e84a907820f241c7839d05722aec3c840cf888614fc05583dd019d0436001810c81fb159418e855108be10ac1a2831501ef18ec14940f58b4a293206cc0e502322cf2067c0d912b9032618e8551205e032434f40ab8042061203ac463200d01ce07f808f000200142d68073086601d4055828102a607ac08840ab9db215ec07e8f1080eb01cc00285ad01fe023c000856701ea111c782807500c23b7a03ac5ad042e09540848f951fb201ac0348a4b015501ce00280ff011e000403a80cf0c4203dc779812b0afe09fc154830b0a4201ca07bc0050b5a000403a80cf014603fc2be8ed902d60b8c13f8417061609547ec856519c2086a051cebd0afa3ae203ac00501fe023c00080f700ea15e409580a300c23b6a051c5ad04aa3f6410b8f9505c21ec41548567149605343948eda80eb06cc2bf80751e22138c05180611dc9028e1548dc3004e16b412a8fd9042e3e5417087b10ace292c0088d4b0026361c3948ee480eb16b408d81d7042e3e5456480750127018403f407583ae16b410b8f9516c609547ec85670aca00e4049830b00ea138c13f407580ea028c785409383ae1594049829882373c1470c82eb09063b7a07bc0ff011e0004042811b1d9209fc18585a11d923b0407b8ec282af15940e2824d05620a4a0a9ced10af63c0a067c0cf1de215f476b41399dd615e4781411b9d7a15e476341159db615f476541119d9615ec77240ff80020014088811b022a03fc2b285ad063a1544817821f02720714149814f8536249209cc5ad1d9a0b7c20b411b822200042be83f301fd0446088814b022b09e407f4111822203fc04780051dd62c542d682de822300142d68111022a20cc10b4115800215e404780051e0616b407f8b1509420afc18e825f0aca3fc43be4111800215e40028ec70b5a03fc11c902f047a11a410b40ff81fe0002067c57b0af23b32047c001000a15dc2b98575011e3b5c07e8ecc811f00042b98005011e04440678ee4822303f42ba85731de23bcc0d08eda811f15d42b98005011e04542d6811101fd04562b98575011e03f400240ff8aca0cba047c565000a3bc42d682171f2a0cbc2f1808e807b0f3439a803d0f3503be0348d7a81a300c41808319010f10dc076817c80e736e41408dc480bf10dc1434055805203cc038400180be0154000800508aa046a02fc055000201cc077805f000a0e8c03085f905aa01c40f08299066a007c014803105360c643268301086e01ec0be81d303e6064c17482dd01a101ce002805f01fe0004039805480bf018402a811f000101560008055010e3b940028ee10b5208d4813805f1b6e040646c824f124214841328218810f001408a8001010e3c4427185af02723c2414781011e0504e60028dc3086a089a043c6bd093a08d418787c10906021a08ac001000a03f4784828f1e06063408a8dc2817f01841a9405581ea015405f8eda81ff3bcc24d82ea817f03fc00240558002))) (q (q (ReplayFast.packedGroup 6 0x1ec050831912c2199a01fc081000a00b4159856f02e203ba01dc187060a1c6201ac26d04a500b601d802d010e00fc02b80450ac6157c0ae82210086013a016c03b008e005407c80990ba601bc1cb80a902c2051411e807b02320c6430f8823043600d403083f500b2136c016808300e2036404f83b880df02b4023809901f2051403d81190149011e01d8087007e011c02bc04f0762120c03c850a809f095411a8fbd0f820fec70e8e1b026635c2023c03f0076013c02380438802010c0bd87bc808f095411a8fbd0f820fec021ce211a3a011c70a403f8076021c3f28235055e00fc55580b3000900fe01f82ae807700ec00a80430ac601147d880bf008a00541198ab5111e01bc54382190556039c10840438076026405481450ba6046405f4035843602a40a28119002a0e5c0b085f903d20a4c005819709720e440a1402d805a010c01a403f80d2001201dc087017e02ec01d80450ac2051405e8057023200fc155829480af011410c80a9034a072a01dc03b010e02ec0648007028a17e40f48085055e015c065823d0232084c37c82ab0dd9032e00382190152068c0e540a9828a02a410c403b810e02ec01d80f3066202fa051c0a31a4500ee04380bb0076032605e80bf80ae021415740bd809e021411a87c11c263b8c1b38eda807705140428217055e1bfc02b803b047a046437c82ab082100ee02b814504320874116831900f60aac0d780d703a6002c08180cd1c2634fc01d8e64810f005c11981450ba60114088821900de052404340bb810201440da40ad80be055a054c22d014a01ea051cd651abe28546b340a18a8e133c354820c81330aac3da40978ada0aac10081ae812b08b40fe8162810f0aac03d40838b4a16ac759408182fe070a03ac22d035a09b410a406f82e208cc55a85610ada06a41a58219052a0bdc093890a80bf046c0024059a06210244c781bd0a7a112a02bc06f1b6d01362fb831b0d7601260648692808708d481381d91ce2077c6d240359b72399c0c68ef0805b3bcc73980571e1500962f881be801b0094006402983b60a9200ec01d0c210036006802a803f1504216400d80e601340068043003e020c6e18a3901c20c3a00fc04d001a020c021800d009a00b4033802900c200d424e8f111b0e011c00f8d4a806b10ec1d6834320221e6c26d8fbd081210345278058805b003421d8043009a00a4030832d03ee12741e580eb1d6e152c01a4029893e0dcc1a18f0a801b010c006806105aa17e414c81e10af60344030811e801b01340168043001a010c73382d30052018405480350aca07a414a80810432025c0e4403585a600a40e88035039d00b6021804d001a01240308099005900d60548287010e00d2016c02d0afa018402f81fb0e8601d413e82d3006a0c1c08b81d303260a6c09f829080eb0d4475b405f805a15f475a827d05a6017c01a861104920c1c08b89488093010c03080990086013400680750902012484c87c110fa0e841e4840d10a2125c53e8b5c810f045c09f404986a2012402cce7300be3c12006c0591de200b42be8061012a3c442fa8f0d03f620440068f0880b3021c20080591c29021e0308087013317d404ac57d005a048416380a1027e07a2043c4a1005a15f403a81fb06120d440cd4075805a15f405d8f0e809b02fc021c0731b6e010c026807501070b542fc857b0152077401881e105320c0404340758af601d2026c043010601342bb839700be179c4fc83891cc901360428177009902162d58ee68107010c2fd831d00ea09442a8821d01ea087c0e2878705261d143f5408185a600a4079813f05fe00d203cc00300e328e4033807080bf02a42bb80f300520b4c04186a100be073a021cedb00e601e4021802d0afa3b9c05d8ee480f303fc03c857700e901e603c81b30ae20454803407980ea0c740a5902e80e316941e3406f80ce35ea02bc5a503b101260248234804b13f40398055008a00940798057049e02f4054821d0432040c2b286fb05120a0c10f827500f601e4391807103a601bc20483a509b6185c0c887431fb21f0412a84770b4a0252038c30505f601e202ac24f004a015408085650aee148410c86fb0632040c13a807b058e1c8c05681c880ab093c169816711b2066417e8320809b3c0c7728e1f09061352025c18f0b3900ae039802b006601d400d80a2805701cc02580570056008409b82af024a09e40c2402b826e012c15781250056012c02b83951d9236cc75d8d3b1c1e090c24181351d8215d42f384911d8a0b94184825b04ba136c11a819f14ea020424b8a8d02aa07ec15c83b308823b1c553865907221362015c02b07da01ca015c04b00ae00ac065808500a900ae015802d1d7100ae015804d1d91010e1ca8042809b383c75c8ebb1cc202840b68061090608f421780711d8e2b4451b867280573ae401580f30c2215f4050816d05a600d42208307009a03cc01580a105a600d457b81170259012e02b8073004e013c22180d513ce11d406e852b13ea012c13c861081031564145405989060b9a00fc01f0309015e0198ebc80ab38a40718f20809f009c22180d501b60372023c3cd00b20d42019cebb00c201cc023803308760d4c09b8353009e015c730404f87da0e8c02a8077009d011e6d983a307da02040278353072e3aec04c811d026e08d43e08047085e) (ReplayFast.packedGroup 6 0x1340628461003e263a01cc00300de14f454781ec8033000c0038fb90046010409d8018802b001405a8ff1012a3ef405883fb1cc90046001842b06261bec008801480630ae404f4027800601bc04b40178006001c0d982b7067a0e1c385401185720282002c003000a0162004c059000500160028e190006001c01580cf001202ec04a80b5013202dc7ec81951f4a3e545258011002e00c470f8d1d1b2a1abc0138901048610bc05940318006033c04c8f95012a3f645258011002e3e9405a819502a23474013ce1f1c2a127405c83ad057210bc81889e701ba14ac0244017802e054470f8dfd0376385200bce1f1b2a06346fe40118006033c7104009800a386400185f9008a0c4c18c8397000e00ac067811d00ee026401c8f95001a0adc03282b91fd236540a880e500123492006c5730596196c01840098162346a002c03b0007010c001800d0006009c0028507010e017a002c003124e001406980550466005c60c8171001201e4008833f038201ec18c80fa80ab000c013805500bd00160b980038116000c013800500e6073415987110106042476c408b9daa009c00281131d9501ce01380728007009c0398ecd0316000a040c7ef0431002e00580808107002c046403f801600fa03fc00b02b10156005805480f3002c3d2406d8016079a012c00b004901ae00580e88063002c0184069801602aa033c00b018500e6005803880cb002c0f040618016264202ec00b11c5014e00586108003002c000404980161332023c00b0139010600581228023002c008402d80160a52013c079012a3ef476580850f820fec708401d815e101a00ac00b0521000e0058ecb072a000c01380150056057445b801d0092001200ec00b004e0e5445b815d00c2002c0138395116e35e420a806904360864185824b005a04a40338041082a120c0648ed100da007476a402d872a138c01688350f5e3b547f88065013624c406a4015800600ac0058027072a057445b80150092011c002404981060122023c00b0c1a069c1ca815d0082120c1ca82c51ab603240298f50802b15941108005002a120c020c08b1c6d005602e8ed2800700ac0018231046601ac13d8015000a042c00583950566026c0468046802b002c020839506a600540ff810d008e3b52035c0410bf617d476a81e5064604340b540619a1a01fc6904003805636d4030808f000a01ac00187b3000a0c7c6bc408f8432086c01a81630082043476a4061810e00aa022c00b03d1003e06081472061002e049800b000e01142fa8061001e00ac0678ee51dce128415f8073014e131c76f881901be054c76d400f80c2001c007802b008a0474028c01b1dbd01160308ee30016001c0308045011e035c24280cb0c4217e401580bf015202f406782a100a21d1424f81930fce075c09c40d780c2384a047c0611c2601840058007008a1214065812f011d032e05e84a11dc9002e00583f28077006c01d400b8016003449381730302051403d8319059e093431b8293032e0852062c42d0099025e06281ef003f101c06e8503003d005600a80070ade032a00ac56d012e001c79e8085204e3cfc05a8ff10ade3b5402280b11d0e00546ac83cf075210bc81884db14d638ca04bc087000e157c11080968117104c06b808b1b69035e1ca800700c2009c45b80fd1ae503564a08e3a81a33e9404c40cb81963b52036c48100d9033603d822f00e1006e00d84468197006c0fc40c9803605f2053c01b014d030e00d83688073006c01c406d803601b205fc01b058102f600d828c8177006c59340b58036097a059c01b0bb9004e009821904360d2c0a483130482094a058c01b03b102b600d81768153006c13040018e5e158c2e98000814b0864050c23d013f006c5024001872e159c00040998036085a04bc0410085025600d82548123006c0a784c0810b006c11a4029890600a2041c01b069100a600d8028810301ec37981e68087006c157403586ba00d200dc0790036010a03cc00d124e05140b98466803701e4003801b0b56066a03cc5ad000901d622e844301aa279c27784750a5604c44fa4071843204f410d406f800e006a033c31704510166003807280af3e247ba883f021e05347c0404f881222f4203404d8e061022024c1510886236c06a884309b62eac23a40438b4a3b4a020cdb500ce35e201fc99103c2041a01dc007005500de0208dbc805b16bc01b401d8ade0ad410081aa802b005400e4007805a0c740a2803b0ade0acc04884bb205e001c1b1807504e2188a01dc02d0bf6051418e8049007e00ec362888d07dd00ee016803b0086158c05a40438bf615a4007815a807f0dac817403b863a17ec0a28551205e0124026835901ed00b60d9802d0bea15bc01f87e7028a0acc2b785f50076013c00386230362164c38c403b856617d4021803b000e071c04880470c6a062419d8a1680770acc2b785f50c4600ec0d8403f805a0acc01f81e3012a15bc0b88183009e001c0a28623012e074c03d831909760ae41b28363064a030c02f404f812a0acc2b785f5038e024418c831300f61bcc32e833b031100fe01682b30ade05c40c1803f00c2071c04882b906320c4c02384c1004a01ec116816303a602c402f8324808f0acc04881c70ade17d4213833b0d52151c1c14043856617d42b7801501f202640d882310e32)) (q (ReplayFast.packedGroup 5 0x10bc02d8017001e15c41f380108027000c037801f206100460dc828b03423c242e18f0c801f008430d83df0b46018c245803f0709003680f8745000e087c11d82770f1a06440af838704e6075c14d800d1fd20ae4016806100ca15942b0804b1e0100366de836d1b81002e002800301521d1480f8a4b005234fa000c0011dda000c003802b0002001404a87a11f7a3fc41fd8eda80030044001800700660e8c03781b3001a00040f8800b0bea011418c80150032013c29e853f0e8e1234007801b002608bc03682b100f60bec30c401b815a352a007c0670005002e008800d000a000c0038033074606cc04a80991fb23e54525800b0026087c3c680ad1e19002e05a8ff1012a3ef40074001801a0044001800700660e8c00280010016025405a80991fb23ef47f88f951496003e1fd80a280170044001806f0bea011418c8313004e0e1c156806d05f6003c2b5800b06761012007c0110bea01140138319070e01b415c80010006001c019809f047a086410f85e9162e07546a2400d8022006c1d1800300de06cc00a800d009e022400e400d8bf201140018007006601bc000802705960194006829b06020bfc011802500fe05e42178497001e0eb410c81650f35009e18983190199003624885f9008a0c4c0018007074601bc03282b702820034180803907ca0094217807d09b2125c06883ac804b000c037903113ce05d200ec00300de00542fc80450626001c1d1804f003214fc00e802700ca0adc012800d07c1009e2fc804506260c6400182b9059601ec11780a4804b0e5c001800703660adc17e838705fe0204031802f00b9007629f84c105ae01dc2558969008e21ac322401b8bf2011418983190022000c1cb81b3023a009403d822f00e2004c1d1800300de004400a804f081a001c019801b00d604ac6a2401b80a2000a00cc00300de112c0fa40158a9210840264011800a00440568095016a3ef47f883fb1dc9004600180110746009c2fa804506260c640038033072e04740128071043e024408c80ed0076000c00385470a7a00cc1d1800502de03945478143003a10bc00a803d033a3b7a00ac003002a2c5c15c8105003634d200ac1d71a8900460028003000e00cc1d18027002200ec29e85470a92005410c821d08a6087c19e823b15660c641c3827300321304032816f01ca0ae400e8b17085e075404a80991fb23e943c683ad093e34e200cc219043e0014001800700660e8c3328095013202a47ec8fa5086227a43c680190046031c21783a90792168c02b8f64803303946a440158022000c0378397047a046400780310032005201cc065060200e201dc00300de) (q (ReplayFast.packedGroup 2 0x1a400181b300de0084029807503e200141cb80a9001a086410d823d00220c6400740118152407c3a280850bea037c00882b9005a0a6c0c981d7006e3602008cfe9036e075c6de400f800606cc000800b00d201bc010805300ea00141cb81f1000e02a4006821904a60e1c01d854915f6086c01a823d0026) (ReplayFast.packedGroup 0 0x90006001c01580010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32401 : (runProg 6 (evenMask 217) (s32401,get4 s32401 0) p32401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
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
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h41 h50 h51 h55 h57 h69 h74 h77 h85 h89 h98 h105 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s32401 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1030,Z5369,Z1030,Z1030⟩,⟨(R Z1897 u33 33),Z6096,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2959,(R Z7175 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z285,Z4333,Z285,Z285⟩,⟨(R u89 Z1283 89),Z5561,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u41 Z2144 41),(R (R (R Z6332 u13 13) u77 77) u118 118),(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨(R Z3126 u57 57),Z7317,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4696,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5742,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2375 112),(R Z6680 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3359,(R (R Z7476 u13 13) u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5056,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5847,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2628,(R (R Z6940 u13 13) u77 77),Z2628,Z2628⟩,⟨Z3614,Z7805,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1113,Z5400,Z1113,Z1113⟩,⟨Z1954,Z6164,Z1954,Z1954⟩,⟨Z2999,(R (R (R Z7201 u13 13) u74 74) u77 77),Z2999,Z2999⟩⟩,⟨⟨Z303,Z4445,Z303,Z303⟩,⟨Z1327,Z5586,Z1327,Z1327⟩,⟨(R u41 Z2205 41),Z6392,(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3182,Z7371,Z3182,Z3182⟩⟩,⟨⟨Z551,Z4759,Z551,Z551⟩,⟨(R u32 Z1520 32),Z5774,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2410 48),(R Z6751 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3430,(R Z7523 u98 98),Z3430,Z3430⟩⟩,⟨⟨Z925,Z5183,Z925,Z925⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5866,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2679,(R (R Z7048 u74 74) u118 118),Z2679,Z2679⟩,Z3649⟩⟩,⟨⟨⟨Z174,Z3989,Z174,Z174⟩,⟨(R u55 Z1166 55),Z5436,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z2014,Z6238,Z2014,Z2014⟩,⟨Z3046,(R (R Z7251 u74 74) u98 98),Z3046,Z3046⟩⟩,⟨⟨Z346,Z4549,Z346,Z346⟩,⟨(R Z1381 u25 25),Z5666,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2260 48),(R Z6536 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3260,(R (R Z7405 u13 13) u77 77),Z3260,Z3260⟩⟩,⟨⟨(R Z612 u74 74),Z4874,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1558 96),Z5801,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2474 112),(R (R Z6784 u13 13) u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3493,(R (R Z7592 u98 98) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z968,Z5263,Z968,Z968⟩,⟨Z1813,Z5960,Z1813,Z1813⟩,⟨(R Z2756 u50 50),(R (R Z7079 u13 13) u77 77),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3704⟩⟩,⟨⟨⟨Z191,Z4161,Z191,Z191⟩,⟨(R u32 Z1215 32),Z5508,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z6292,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3099,(R (R Z7293 u13 13) u77 77),Z3099,Z3099⟩⟩,⟨⟨Z379,Z4629,Z379,Z379⟩,⟨(R u32 Z1414 32),Z5702,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u41 Z2307 41),Z6592,(R u41 Z2307 41),(R u41 Z2307 41)⟩,⟨Z3321,(R (R (R (R Z7448 u13 13) u77 77) u98 98) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R Z746 u13 13),Z4970,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1602 96),Z5825,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2508 113),(R Z6840 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,(R Z7747 u98 98),Z3536,Z3536⟩⟩,⟨⟨Z1010,Z5330,Z1010,Z1010⟩,⟨(R Z1865 u98 98),Z6018,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u55 Z2841 55),(R (R Z7132 u98 98) u118 118),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,Z5375,Z1037,Z1037⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z6110 u13 13) u77 77),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7183 u74 74) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z289,Z4353,Z289,Z289⟩,⟨(R u89 Z1292 89),Z5565,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2162,(R (R Z6344 u13 13) u77 77),Z2162,Z2162⟩,⟨Z3147,Z7323,Z3147,Z3147⟩⟩,⟨⟨Z522,Z4708,Z522,Z522⟩,⟨Z1463,Z5747,Z1463,Z1463⟩,⟨(R u112 Z2385 112),Z6708,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,(R (R (R Z7481 u13 13) u77 77) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5069,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1653 96),Z5852,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2648,(R (R Z6945 u13 13) u77 77),Z2648,Z2648⟩,⟨Z3618,Z7840,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1120 u21 21),Z5405,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R Z1974 u118 118),(R (R Z6194 u74 74) u98 98),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3018,(R Z7207 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z310,Z4465,Z310,Z310⟩,⟨Z1333,Z5624,Z1333,Z1333⟩,⟨Z2224,Z6400,Z2224,Z2224⟩,⟨(R Z3208 u118 118),(R Z7383 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z562,Z4785,Z562,Z562⟩,⟨(R u32 Z1530 32),Z5778,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2430 112),(R Z6758 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3439,(R Z7530 u98 98),Z3439,Z3439⟩⟩,⟨⟨(R Z930 u81 81),Z5194,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5870,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2687 49),(R Z7058 u98 98),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3661⟩⟩,⟨⟨⟨Z179,Z4029,Z179,Z179⟩,⟨(R u85 Z1175 85),Z5478,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2027 u119 119),(R Z6254 u98 98),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3050,(R Z7259 u74 74),Z3050,Z3050⟩⟩,⟨⟨(R Z350 u69 69),Z4577,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1389 89),Z5679,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2274 112),(R (R Z6550 u98 98) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7410 u13 13) u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z671,Z4900,Z671,Z671⟩,⟨(R u32 Z1573 32),Z5809,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2478 112),(R (R Z6790 u13 13) u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3500,Z7603,Z3500,Z3500⟩⟩,⟨⟨(R Z983 u81 81),Z5271,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1818,(R (R Z5970 u13 13) u77 77),Z1818,Z1818⟩,⟨(R u55 Z2791 55),(R Z7085 u98 98),(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4197,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1221 32),Z5543,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R (R Z6300 u13 13) u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3104,(R (R Z7299 u13 13) u77 77),Z3104,Z3104⟩⟩,⟨⟨Z400,Z4649,Z400,Z400⟩,⟨(R u32 Z1424 32),Z5713,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2335,Z6598,Z2335,Z2335⟩,⟨Z3325,(R (R Z7453 u13 13) u77 77),Z3325,Z3325⟩⟩,⟨⟨Z768,Z5003,Z768,Z768⟩,⟨(R u96 Z1606 96),Z5829,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6848,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3542,(R Z7758 u98 98),Z3542,Z3542⟩⟩,⟨⟨Z1015,Z5335,Z1015,Z1015⟩,⟨Z1869,Z6026,Z1869,Z1869⟩,⟨(R (R Z2887 u118 118) u119 119),Z7142,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3848,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1041,Z5381,Z1041,Z1041⟩,⟨Z1927,Z6120,Z1927,Z1927⟩,⟨Z2991,(R (R (R Z7189 u13 13) u74 74) u77 77),Z2991,Z2991⟩⟩,⟨⟨(R Z294 u69 69),Z4396,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5573,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u105 105),Z6352,(R (R (R Z2186 u74 74) u98 98) u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105)⟩,⟨(R Z3156 u117 117),Z7330,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4720,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1490 u13 13) u21 21),Z5757,(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨(R u112 Z2389 112),Z6734,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,(R (R Z7488 u13 13) u77 77),Z3399,Z3399⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5105,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1657 96),Z5856,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7030 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u85 Z1126 85),Z5409,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u55 Z1980 55),(R Z6212 u74 74),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7213 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z320,Z4493,Z320,Z320⟩,⟨(R u89 Z1340 89),Z5642,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2237 u105 105),Z6416,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u55 Z3225 55),(R Z7390 u118 118),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z567,Z4819,Z567,Z567⟩,⟨(R u32 Z1534 32),Z5787,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2434 112),(R Z6769 u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3456,Z7537,Z3456,Z3456⟩⟩,⟨⟨(R Z934 u81 81),Z5202,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1797,Z5891,Z1797,Z1797⟩,⟨Z2742,Z7065,Z2742,Z2742⟩,Z3668⟩⟩,⟨⟨⟨Z183,Z4088,Z183,Z183⟩,⟨(R u85 Z1188 85),Z5487,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2038 48),Z6270,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3075,(R Z7264 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z356,Z4601,Z356,Z356⟩,⟨(R u89 Z1399 89),Z5686,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2281 112),(R Z6564 u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7417 u13 13) u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z697,Z4912,Z697,Z697⟩,⟨(R u32 Z1578 32),Z5813,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2482 112),(R Z6796 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3506,(R Z7618 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R Z988 u81 81),Z5299,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1831,(R Z5992 u98 98),Z1831,Z1831⟩,⟨(R u55 Z2802 55),Z7092,(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3759⟩⟩,⟨⟨⟨Z256,Z4233,Z256,Z256⟩,⟨(R u96 Z1236 96),Z5551,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),(R (R Z6316 u13 13) u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3109,(R (R Z7305 u13 13) u77 77),Z3109,Z3109⟩⟩,⟨⟨Z405,Z4665,Z405,Z405⟩,⟨(R u32 Z1431 32),Z5724,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2345 u77 77),(R Z6612 u118 118),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3331,(R (R Z7459 u13 13) u77 77),Z3331,Z3331⟩⟩,⟨⟨(R Z774 u77 77),Z5028,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1631 32),Z5833,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R Z2574 u98 98) u118 118),(R (R (R Z6902 u13 13) u74 74) u77 77),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3572,(R Z7771 u118 118),Z3572,Z3572⟩⟩,⟨⟨Z1019,Z5339,Z1019,Z1019⟩,⟨Z1879,(R (R Z6044 u13 13) u77 77),Z1879,Z1879⟩,⟨(R u113 Z2921 113),Z7149,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3856,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5391,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1936,Z6140,Z1936,Z1936⟩,⟨Z2995,(R (R (R Z7196 u13 13) u74 74) u77 77),Z2995,Z2995⟩⟩,⟨⟨(R Z298 u69 69),Z4409,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5581,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u41 Z2193 41),Z6372,(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨Z3166,(R Z7359 u98 98),Z3166,Z3166⟩⟩,⟨⟨Z544,Z4741,Z544,Z544⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5765,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2405 48),Z6746,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3420,Z7498,Z3420,Z3420⟩⟩,⟨⟨Z921,Z5163,Z921,Z921⟩,⟨Z1723,Z5861,Z1723,Z1723⟩,⟨Z2675,(R (R Z7043 u74 74) u98 98),Z2675,Z2675⟩,Z3641⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,⟨Z1138,Z5413,Z1138,Z1138⟩,⟨(R u55 Z1993 55),(R Z6228 u74 74),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z3041,(R Z7224 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z333,Z4525,Z333,Z333⟩,⟨Z1360,Z5649,Z1360,Z1360⟩,⟨(R Z2241 u105 105),(R Z6432 u118 118),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3234,(R (R Z7398 u13 13) u77 77),Z3234,Z3234⟩⟩,⟨⟨Z591,Z4848,Z591,Z591⟩,⟨(R u96 Z1548 96),Z5793,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2457 48),Z6776,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3467,(R Z7558 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5248,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1808,Z5942,Z1808,Z1808⟩,⟨Z2749,(R (R Z7073 u13 13) u77 77),Z2749,Z2749⟩,Z3697⟩⟩,⟨⟨⟨Z187,Z4105,Z187,Z187⟩,⟨(R u32 Z1206 32),Z5499,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),Z6282,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3086,(R (R Z7278 u74 74) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z374,Z4617,Z374,Z374⟩,⟨Z1403,Z5694,Z1403,Z1403⟩,⟨Z2292,Z6580,Z2292,Z2292⟩,⟨Z3317,(R (R Z7422 u13 13) u77 77),Z3317,Z3317⟩⟩,⟨⟨(R Z723 u74 74),Z4940,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1582 32),Z5819,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2487 112),(R Z6808 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3512,(R Z7733 u98 98),Z3512,Z3512⟩⟩,⟨⟨Z997,Z5306,Z997,Z997⟩,⟨Z1843,Z6006,Z1843,Z1843⟩,⟨(R u55 (R Z2809 u51 51) 55),(R Z7102 u118 118),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,Z3763⟩⟩,⟨⟨⟨Z263,Z4289,Z263,Z263⟩,⟨(R u96 Z1244 96),Z5557,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R Z6320 u13 13) u77 77),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3119,Z7311,Z3119,Z3119⟩⟩,⟨⟨Z475,Z4677,Z475,Z475⟩,⟨(R u96 Z1445 96),Z5731,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2350 48),(R Z6656 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,(R (R Z7465 u13 13) u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5046,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5842,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2615 113),(R (R Z6933 u13 13) u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3589,(R Z7788 u118 118),Z3589,Z3589⟩⟩,⟨⟨Z1025,Z5359,Z1025,Z1025⟩,⟨Z1891,Z6072,Z1891,Z1891⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7165 u118 118),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3824,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1031,Z5370,Z1031,Z1031⟩,⟨Z1899,(R Z6102 u74 74),Z1899,Z1899⟩,⟨Z2962,(R (R Z7178 u74 74) u98 98),Z2962,Z2962⟩⟩,⟨⟨Z286,Z4341,Z286,Z286⟩,⟨(R u89 Z1286 89),Z5562,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u41 Z2145 41),(R (R Z6338 u13 13) u77 77),(R u41 Z2145 41),(R u41 Z2145 41)⟩,⟨(R Z3130 u57 57),Z7318,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z512,Z4697,Z512,Z512⟩,⟨(R u96 Z1456 96),Z5743,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2376 112),(R Z6684 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,(R (R Z7477 u13 13) u77 77),Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5062,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5848,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2645,(R (R (R Z6941 u13 13) u77 77) u118 118),Z2645,Z2645⟩,⟨Z3615,(R Z7809 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z5402,Z1114,Z1114⟩,⟨Z1959,Z6168,Z1959,Z1959⟩,⟨Z3005,(R Z7202 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z304,Z4449,Z304,Z304⟩,⟨(R Z1328 u25 25),Z5591,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2208,Z6394,Z2208,Z2208⟩,⟨Z3184,(R Z7372 u118 118),Z3184,Z3184⟩⟩,⟨⟨Z559,Z4776,Z559,Z559⟩,⟨(R u32 Z1521 32),Z5775,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2411 48),(R (R Z6754 u74 74) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3433,(R Z7525 u98 98),Z3433,Z3433⟩⟩,⟨⟨Z926,Z5186,Z926,Z926⟩,⟨Z1765,Z5867,Z1765,Z1765⟩,⟨Z2680,(R Z7050 u74 74),Z2680,Z2680⟩,Z3651⟩⟩,⟨⟨⟨Z175,Z3993,Z175,Z175⟩,⟨(R u55 Z1167 55),Z5453,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2016,Z6240,Z2016,Z2016⟩,⟨Z3047,(R (R (R Z7252 u74 74) u98 98) u118 118),Z3047,Z3047⟩⟩,⟨⟨(R Z347 u69 69),Z4561,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1382 u25 25),Z5668,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2261 48),(R Z6540 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3261 u119 119),(R (R (R Z7406 u13 13) u77 77) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z614 u74 74),Z4875,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1559 96),Z5803,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2475 112),(R (R Z6785 u13 13) u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3495,(R Z7594 u98 98),Z3495,Z3495⟩⟩,⟨⟨Z971,Z5264,Z971,Z971⟩,⟨Z1814,(R Z5962 u74 74),Z1814,Z1814⟩,⟨(R Z2757 u50 50),(R (R Z7080 u13 13) u77 77),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3706⟩⟩,⟨⟨⟨Z192,Z4169,Z192,Z192⟩,⟨(R u32 Z1216 32),Z5513,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R (R Z6294 u13 13) u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3100,(R (R Z7294 u13 13) u77 77),Z3100,Z3100⟩⟩,⟨⟨Z380,Z4632,Z380,Z380⟩,⟨(R u32 Z1418 32),Z5704,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u41 Z2312 41),Z6594,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3322,(R (R (R Z7450 u13 13) u77 77) u98 98),Z3322,Z3322⟩⟩,⟨⟨(R Z747 u13 13),Z4972,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1603 96),Z5826,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2509 113),(R (R Z6843 u98 98) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3538,(R (R Z7754 u98 98) u118 118),Z3538,Z3538⟩⟩,⟨⟨Z1011,Z5332,Z1011,Z1011⟩,⟨(R Z1866 u98 98),Z6020,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u55 Z2843 55),(R Z7134 u98 98),(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,Z5376,Z1038,Z1038⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z6112 u13 13) u77 77),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2985,(R Z7185 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z290,Z4361,Z290,Z290⟩,⟨(R u89 Z1293 89),Z5568,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R Z2183 u98 98) u105 105),(R (R Z6346 u13 13) u77 77),(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,⟨(R Z3152 u117 117),Z7324,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z531,Z4709,Z531,Z531⟩,⟨Z1466,Z5749,Z1466,Z1466⟩,⟨(R u112 Z2386 112),Z6712,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R (R (R Z7482 u13 13) u77 77) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z883,Z5071,Z883,Z883⟩,⟨(R u96 Z1654 96),Z5853,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6968,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3619,Z7842,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1121,Z5406,Z1121,Z1121⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R Z6196 u74 74) u98 98),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7209 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z314,Z4485,Z314,Z314⟩,⟨(R u89 Z1335 89),Z5634,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2234,(R Z6410 u98 98),Z2234,Z2234⟩,⟨(R Z3210 u118 118),Z7385,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z563,Z4789,Z563,Z563⟩,⟨(R u32 Z1531 32),Z5779,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2431 112),(R Z6763 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,Z7533,Z3452,Z3452⟩⟩,⟨⟨(R Z931 u81 81),Z5196,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5871,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7060,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3663⟩⟩,⟨⟨⟨Z180,Z4033,Z180,Z180⟩,⟨(R u85 Z1177 85),Z5479,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2028 u119 119),Z6258,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3051,(R (R Z7260 u74 74) u118 118),Z3051,Z3051⟩⟩,⟨⟨(R Z352 u69 69),Z4581,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 Z1390 89),Z5681,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2275 112),(R (R Z6552 u98 98) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7413 u13 13) u77 77) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z689,Z4902,Z689,Z689⟩,⟨(R u32 Z1574 32),Z5810,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2479 112),(R (R Z6791 u13 13) u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3501,Z7604,Z3501,Z3501⟩⟩,⟨⟨(R Z984 u81 81),Z5274,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1821,Z5974,Z1821,Z1821⟩,⟨(R u55 Z2795 55),Z7086,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4221,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1229 96),Z5547,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),(R (R (R Z6310 u13 13) u77 77) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3105,(R (R Z7301 u13 13) u77 77),Z3105,Z3105⟩⟩,⟨⟨Z401,Z4653,Z401,Z401⟩,⟨(R u32 Z1425 32),Z5714,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2342 u105 105),Z6599,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3326,(R (R Z7455 u13 13) u77 77),Z3326,Z3326⟩⟩,⟨⟨(R Z771 u77 77),Z5015,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1607 96),Z5830,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2550 113),Z6855,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3563,(R (R Z7760 u98 98) u118 118),Z3563,Z3563⟩⟩,⟨⟨Z1016,Z5336,Z1016,Z1016⟩,⟨(R Z1870 u98 98),(R Z6034 u74 74),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2888 u118 118) u119 119),Z7144,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3852,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1070 85),Z5386,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1930,(R Z6130 u98 98),Z1930,Z1930⟩,⟨Z2992,(R (R (R (R Z7192 u13 13) u74 74) u77 77) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R Z295 u69 69),Z4397,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5574,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u105 105),(R Z6362 u98 98),(R (R (R Z2187 u74 74) u98 98) u105 105),(R (R (R Z2187 u74 74) u98 98) u105 105)⟩,⟨(R Z3157 u117 117),Z7331,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z539,Z4725,Z539,Z539⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5759,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2390 112),Z6740,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,(R Z7491 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5128,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1658 96),Z5857,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2663,(R Z7037 u74 74),Z2663,Z2663⟩,Z3635⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,⟨(R u85 Z1127 85),Z5410,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u55 Z1989 55),(R (R Z6216 u74 74) u118 118),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z3032,(R (R Z7217 u74 74) u98 98),Z3032,Z3032⟩⟩,⟨⟨(R Z323 u3 3),Z4501,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 Z1342 89),Z5643,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2238 u105 105),Z6420,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R u55 Z3226 55),(R Z7391 u118 118),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z573,Z4839,Z573,Z573⟩,⟨(R u32 Z1535 32),Z5788,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2435 112),Z6771,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3460,(R Z7541 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z936,Z5228,Z936,Z936⟩,⟨Z1798,(R (R Z5895 u13 13) u77 77),Z1798,Z1798⟩,⟨Z2743,(R (R Z7068 u13 13) u77 77),Z2743,Z2743⟩,Z3670⟩⟩,⟨⟨⟨Z184,Z4093,Z184,Z184⟩,⟨(R Z1199 u119 119),Z5489,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2039 48),Z6272,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3077,(R Z7266 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z357,Z4605,Z357,Z357⟩,⟨(R u89 Z1400 89),Z5687,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2285 112),(R Z6568 u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7418 u13 13) u77 77) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4921,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1579 32),Z5814,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2483 112),Z6798,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3508,(R Z7624 u118 118),Z3508,Z3508⟩⟩,⟨⟨Z989,Z5302,Z989,Z989⟩,⟨Z1833,Z5994,Z1833,Z1833⟩,⟨(R u55 Z2803 55),Z7093,(R u55 Z2803 55),(R u55 Z2803 55)⟩,Z3760⟩⟩,⟨⟨⟨Z257,Z4249,Z257,Z257⟩,⟨(R u96 Z1238 96),Z5554,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),(R (R Z6317 u13 13) u77 77),(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨Z3113,(R (R Z7306 u13 13) u77 77),Z3113,Z3113⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4669,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1432 32),Z5726,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2346 u77 77) u105 105),Z6620,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3333,(R (R Z7460 u13 13) u77 77),Z3333,Z3333⟩⟩,⟨⟨Z775,Z5036,Z775,Z775⟩,⟨(R u32 Z1642 32),Z5834,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2603 113),(R Z6904 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3574,Z7773,Z3574,Z3574⟩⟩,⟨⟨Z1022,Z5353,Z1022,Z1022⟩,⟨Z1880,(R Z6062 u98 98),Z1880,Z1880⟩,⟨(R u113 Z2924 113),Z7150,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5393,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1941,Z6148,Z1941,Z1941⟩,⟨Z2996,(R (R (R (R Z7197 u13 13) u74 74) u77 77) u118 118),Z2996,Z2996⟩⟩,⟨⟨Z299,Z4417,Z299,Z299⟩,⟨Z1307,Z5582,Z1307,Z1307⟩,⟨(R u41 Z2202 41),Z6378,(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3167,(R Z7360 u98 98),Z3167,Z3167⟩⟩,⟨⟨Z545,Z4744,Z545,Z545⟩,⟨(R u85 Z1507 85),Z5767,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2407 48),(R Z6748 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3424,Z7499,Z3424,Z3424⟩⟩,⟨⟨Z922,Z5164,Z922,Z922⟩,⟨(R (R Z1734 u2 2) u33 33),Z5863,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2676,(R Z7044 u74 74),Z2676,Z2676⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3954,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1147 u118 118),Z5414,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u55 Z1996 55),(R Z6232 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3043,(R Z7225 u74 74),Z3043,Z3043⟩⟩,⟨⟨Z336,Z4533,Z336,Z336⟩,⟨Z1369,Z5652,Z1369,Z1369⟩,⟨(R u48 Z2248 48),Z6440,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3250,(R (R (R Z7401 u13 13) u77 77) u98 98),Z3250,Z3250⟩⟩,⟨⟨Z599,Z4861,Z599,Z599⟩,⟨(R u96 Z1549 96),Z5794,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2471 48),(R (R Z6779 u13 13) u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3488,(R Z7560 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5252,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1809,Z5954,Z1809,Z1809⟩,⟨Z2750,(R (R Z7074 u13 13) u77 77),Z2750,Z2750⟩,Z3699⟩⟩,⟨⟨⟨Z188,Z4113,Z188,Z188⟩,⟨(R u32 Z1209 32),Z5501,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),Z6284,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3087,(R Z7280 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z375,Z4620,Z375,Z375⟩,⟨Z1406,Z5695,Z1406,Z1406⟩,⟨Z2295,(R Z6582 u118 118),Z2295,Z2295⟩,⟨Z3318,(R (R (R Z7444 u13 13) u77 77) u98 98),Z3318,Z3318⟩⟩,⟨⟨Z724,Z4942,Z724,Z724⟩,⟨(R u96 Z1599 96),Z5820,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2501 49),(R Z6813 u118 118),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3527,(R Z7742 u98 98),Z3527,Z3527⟩⟩,⟨⟨Z999,Z5308,Z999,Z999⟩,⟨Z1852,Z6008,Z1852,Z1852⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7104,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3764⟩⟩,⟨⟨⟨Z267,Z4293,Z267,Z267⟩,⟨(R u96 Z1245 96),Z5558,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,(R (R Z6326 u13 13) u77 77),Z2136,Z2136⟩,⟨Z3120,Z7312,Z3120,Z3120⟩⟩,⟨⟨Z478,Z4681,Z478,Z478⟩,⟨(R u96 Z1446 96),Z5738,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2360 48),Z6664,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3341,(R (R Z7466 u13 13) u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5047,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5843,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2616 113),(R (R (R Z6936 u13 13) u77 77) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3591,(R Z7790 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z1027,Z5360,Z1027,Z1027⟩,⟨(R Z1892 u33 33),Z6080,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7166 u118 118),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1034,Z5372,Z1034,Z1034⟩,⟨(R Z1919 u69 69),Z6106,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2965,(R Z7180 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z287,Z4345,Z287,Z287⟩,⟨(R u89 Z1287 89),Z5563,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u41 Z2146 41),(R (R Z6340 u13 13) u77 77),(R u41 Z2146 41),(R u41 Z2146 41)⟩,⟨(R Z3131 u57 57),Z7319,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z518,Z4701,Z518,Z518⟩,⟨(R u96 Z1457 96),Z5745,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2377 112),(R Z6688 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3378,(R (R Z7478 u13 13) u77 77),Z3378,Z3378⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5063,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5849,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2646,(R (R Z6943 u13 13) u77 77),Z2646,Z2646⟩,⟨Z3616,(R Z7811 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1116 u21 21),Z5403,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R (R Z6174 u13 13) u74 74) u77 77),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z3006,(R (R Z7205 u74 74) u98 98),Z3006,Z3006⟩⟩,⟨⟨Z308,Z4457,Z308,Z308⟩,⟨(R Z1329 u25 25),Z5597,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2209,Z6396,Z2209,Z2209⟩,⟨(R Z3206 u118 118),Z7374,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z560,Z4778,Z560,Z560⟩,⟨(R u32 Z1522 32),Z5776,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2428 112),(R Z6755 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3434,(R (R Z7526 u98 98) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z927,Z5189,Z927,Z927⟩,⟨Z1770,Z5868,Z1770,Z1770⟩,⟨(R u55 (R u49 Z2682 49) 55),(R (R Z7053 u13 13) u77 77),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3656⟩⟩,⟨⟨⟨Z177,Z4017,Z177,Z177⟩,⟨(R u55 Z1168 55),Z5473,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2018,Z6242,Z2018,Z2018⟩,⟨Z3048,(R (R Z7256 u74 74) u98 98),Z3048,Z3048⟩⟩,⟨⟨(R Z348 u69 69),Z4569,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1386 u25 25),Z5669,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R u112 Z2269 112),(R Z6546 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3262 u119 119),(R (R Z7408 u13 13) u77 77),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z616,Z4888,Z616,Z616⟩,⟨(R u96 Z1560 96),Z5805,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2476 112),(R (R Z6787 u13 13) u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3496,(R Z7596 u98 98),Z3496,Z3496⟩⟩,⟨⟨Z980,Z5266,Z980,Z980⟩,⟨Z1815,Z5966,Z1815,Z1815⟩,⟨(R Z2759 u50 50),(R (R Z7081 u13 13) u77 77),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3708⟩⟩,⟨⟨⟨Z193,Z4173,Z193,Z193⟩,⟨(R u32 Z1218 32),Z5526,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R (R Z6295 u13 13) u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3101,(R (R (R Z7297 u13 13) u77 77) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z385,Z4633,Z385,Z385⟩,⟨(R u32 Z1419 32),Z5706,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2319 u13 13),Z6596,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3323,(R (R (R Z7451 u13 13) u77 77) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R Z748 u13 13),Z4992,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1604 96),Z5827,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2512 113),(R Z6845 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3539,(R Z7756 u98 98),Z3539,Z3539⟩⟩,⟨⟨Z1012,Z5333,Z1012,Z1012⟩,⟨(R Z1867 u98 98),Z6022,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u55 Z2844 55),Z7137,(R u55 Z2844 55),(R u55 Z2844 55)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1039,Z5378,Z1039,Z1039⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨Z2986,(R Z7187 u74 74),Z2986,Z2986⟩⟩,⟨⟨Z292,Z4385,Z292,Z292⟩,⟨(R u89 Z1296 89),Z5570,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R Z6348 u13 13) u77 77),(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,⟨(R Z3153 u117 117),Z7326,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4713,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R (R Z1487 u13 13) u21 21) u25 25),Z5751,(R (R (R Z1487 u13 13) u21 21) u25 25),(R (R (R Z1487 u13 13) u21 21) u25 25)⟩,⟨(R u112 Z2387 112),Z6718,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,(R (R Z7486 u13 13) u77 77),Z3395,Z3395⟩⟩,⟨⟨Z894,Z5078,Z894,Z894⟩,⟨(R u96 Z1655 96),Z5854,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6970,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3869,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1122 85),Z5407,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6204 u74 74),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7210 u74 74) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z315,Z4488,Z315,Z315⟩,⟨(R u89 Z1337 89),Z5636,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2235,(R Z6412 u98 98),Z2235,Z2235⟩,⟨Z3211,Z7386,Z3211,Z3211⟩⟩,⟨⟨Z564,Z4792,Z564,Z564⟩,⟨(R u32 Z1532 32),Z5784,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2432 112),(R (R Z6764 u13 13) u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,(R Z7534 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R Z932 u81 81),Z5198,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5872,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7062,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3665⟩⟩,⟨⟨⟨Z181,Z4041,Z181,Z181⟩,⟨(R u85 Z1185 85),Z5480,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2032 48),Z6260,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3052,(R Z7262 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z353,Z4593,Z353,Z353⟩,⟨Z1394,Z5683,Z1394,Z1394⟩,⟨(R u112 Z2279 112),(R Z6558 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7414 u13 13) u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z694 u13 13),Z4903,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1575 32),Z5811,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2480 112),(R (R Z6792 u13 13) u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3503,Z7606,Z3503,Z3503⟩⟩,⟨⟨(R Z985 u81 81),Z5283,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,⟨(R u55 Z2796 55),Z7087,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3756⟩⟩,⟨⟨⟨Z247,Z4225,Z247,Z247⟩,⟨(R u96 Z1232 96),Z5548,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),(R (R (R Z6312 u13 13) u77 77) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3107,(R (R (R Z7302 u13 13) u77 77) u118 118),Z3107,Z3107⟩⟩,⟨⟨Z403,Z4657,Z403,Z403⟩,⟨(R u32 Z1426 32),Z5720,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2343 u77 77) u105 105),Z6600,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3327,(R (R (R Z7456 u13 13) u77 77) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R Z772 u77 77),Z5024,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1608 96),Z5831,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2552 113),Z6857,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3564,(R (R Z7761 u98 98) u118 118),Z3564,Z3564⟩⟩,⟨⟨Z1017,Z5337,Z1017,Z1017⟩,⟨Z1871,Z6040,Z1871,Z1871⟩,⟨(R (R Z2890 u118 118) u119 119),Z7146,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5388,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1931,(R Z6132 u98 98),Z1931,Z1931⟩,⟨Z2993,(R (R (R Z7193 u13 13) u74 74) u77 77),Z2993,Z2993⟩⟩,⟨⟨(R Z296 u69 69),Z4401,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5576,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6364 u98 98),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3158,(R Z7356 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z541,Z4729,Z541,Z541⟩,⟨(R u89 Z1499 89),Z5760,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2401,(R Z6743 u118 118),Z2401,Z2401⟩,⟨Z3417,Z7492,Z3417,Z3417⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5137,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5859,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,(R (R (R Z7038 u13 13) u74 74) u77 77),Z2664,Z2664⟩,Z3637⟩⟩,⟨⟨⟨Z159,Z3878,Z159,Z159⟩,⟨(R u85 Z1129 85),Z5411,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1990,(R Z6222 u74 74),Z1990,Z1990⟩,⟨Z3034,(R Z7221 u74 74),Z3034,Z3034⟩⟩,⟨⟨Z331,Z4509,Z331,Z331⟩,⟨Z1348,Z5646,Z1348,Z1348⟩,⟨(R Z2239 u105 105),Z6426,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u55 Z3228 55),Z7395,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z588,Z4843,Z588,Z588⟩,⟨(R u96 Z1546 96),Z5789,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2436 112),Z6773,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3462,Z7545,Z3462,Z3462⟩⟩,⟨⟨Z941,Z5231,Z941,Z941⟩,⟨Z1799,Z5922,Z1799,Z1799⟩,⟨Z2744,(R (R Z7069 u13 13) u77 77),Z2744,Z2744⟩,Z3672⟩⟩,⟨⟨⟨Z185,Z4097,Z185,Z185⟩,⟨Z1201,Z5490,Z1201,Z1201⟩,⟨(R u48 Z2041 48),(R Z6274 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3078,(R (R Z7267 u74 74) u118 118),Z3078,Z3078⟩⟩,⟨⟨Z359,Z4609,Z359,Z359⟩,⟨(R u89 Z1401 89),Z5692,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2286 112),Z6572,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7420 u13 13) u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4927,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1580 32),Z5815,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2484 112),(R Z6801 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3509,(R Z7626 u118 118),Z3509,Z3509⟩⟩,⟨⟨Z992,Z5303,Z992,Z992⟩,⟨Z1834,Z5996,Z1834,Z1834⟩,⟨(R u55 Z2807 55),Z7094,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3761⟩⟩,⟨⟨⟨Z261,Z4285,Z261,Z261⟩,⟨(R u96 Z1241 96),Z5555,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R Z6318 u13 13) u77 77),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨Z3114,Z7307,Z3114,Z3114⟩⟩,⟨⟨Z471,Z4673,Z471,Z471⟩,⟨(R u96 Z1440 96),Z5727,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2347 u77 77) u105 105),Z6624,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3335,(R (R Z7462 u13 13) u77 77),Z3335,Z3335⟩⟩,⟨⟨Z777,Z5041,Z777,Z777⟩,⟨(R u96 Z1643 96),Z5836,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2604 113),(R Z6914 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3575,Z7784,Z3575,Z3575⟩⟩,⟨⟨Z1023,Z5355,Z1023,Z1023⟩,⟨Z1881,(R Z6064 u98 98),Z1881,Z1881⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7158 u118 118),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5394,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1943,(R Z6150 u118 118),Z1943,Z1943⟩,⟨Z2997,(R (R (R Z7199 u13 13) u74 74) u77 77),Z2997,Z2997⟩⟩,⟨⟨Z300,Z4429,Z300,Z300⟩,⟨Z1323,Z5583,Z1323,Z1323⟩,⟨(R u41 Z2203 41),Z6380,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3176,Z7362,Z3176,Z3176⟩⟩,⟨⟨Z547,Z4745,Z547,Z547⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5770,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u48 Z2408 48),(R (R (R Z6749 u13 13) u74 74) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3427,Z7500,Z3427,Z3427⟩⟩,⟨⟨Z923,Z5171,Z923,Z923⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5864,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2677,(R Z7045 u74 74),Z2677,Z2677⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3973,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1148,Z5416,Z1148,Z1148⟩,⟨Z2004,(R (R Z6234 u13 13) u77 77),Z2004,Z2004⟩,⟨Z3044,(R Z7226 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z343,Z4537,Z343,Z343⟩,⟨Z1378,Z5658,Z1378,Z1378⟩,⟨(R u48 Z2254 48),Z6444,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3258 u119 119),(R (R Z7402 u13 13) u77 77),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z600,Z4862,Z600,Z600⟩,⟨(R u96 Z1556 96),Z5797,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2472 112),(R (R Z6780 u13 13) u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3489,(R Z7588 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5255,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1810,Z5956,Z1810,Z1810⟩,⟨Z2754,(R (R Z7076 u13 13) u77 77),Z2754,Z2754⟩,Z3701⟩⟩,⟨⟨⟨Z189,Z4117,Z189,Z189⟩,⟨(R u32 Z1210 32),Z5503,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),Z6286,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3093,(R (R Z7284 u74 74) u118 118),Z3093,Z3093⟩⟩,⟨⟨Z377,Z4621,Z377,Z377⟩,⟨Z1411,Z5697,Z1411,Z1411⟩,⟨(R u41 Z2301 41),(R Z6584 u118 118),(R u41 Z2301 41),(R u41 Z2301 41)⟩,⟨Z3319,(R (R (R Z7445 u13 13) u77 77) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z743,Z4945,Z743,Z743⟩,⟨(R u96 Z1600 96),Z5823,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6815,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3528,(R (R Z7743 u98 98) u118 118),Z3528,Z3528⟩⟩,⟨⟨Z1002,Z5309,Z1002,Z1002⟩,⟨Z1853,(R Z6010 u118 118),Z1853,Z1853⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7106,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3765⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4301,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1247 96),Z5559,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u41 Z2138 41),(R (R Z6328 u13 13) u77 77),(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨Z3121,Z7314,Z3121,Z3121⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4689,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5739,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2362 48),Z6668,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3351,(R (R Z7467 u13 13) u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5053,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5845,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2617 113),(R (R Z6937 u13 13) u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3595,Z7796,Z3595,Z3595⟩⟩,⟨⟨Z1028,Z5362,Z1028,Z1028⟩,⟨(R Z1894 u33 33),(R Z6084 u118 118),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2946,(R (R (R Z7173 u13 13) u74 74) u77 77),Z2946,Z2946⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,Z5374,Z1036,Z1036⟩,⟨(R (R Z1920 u69 69) u117 117),Z6108,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7182 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z288,Z4349,Z288,Z288⟩,⟨(R u89 Z1290 89),Z5564,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2156,(R (R Z6342 u13 13) u77 77),Z2156,Z2156⟩,⟨Z3141,(R Z7322 u98 98),Z3141,Z3141⟩⟩,⟨⟨Z519,Z4705,Z519,Z519⟩,⟨(R u96 Z1458 96),Z5746,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2378 112),Z6704,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3384,(R (R (R Z7480 u13 13) u77 77) u118 118),Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5068,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1652 96),Z5851,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2647,(R (R Z6944 u13 13) u77 77),Z2647,Z2647⟩,⟨Z3617,(R Z7834 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1119 u21 21),Z5404,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6178 u74 74),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z3009,(R Z7206 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z309,Z4461,Z309,Z309⟩,⟨(R Z1330 u25 25),Z5621,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2223,Z6398,Z2223,Z2223⟩,⟨Z3207,Z7376,Z3207,Z3207⟩⟩,⟨⟨Z561,Z4780,Z561,Z561⟩,⟨(R u32 Z1523 32),Z5777,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2429 112),(R Z6756 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,(R Z7528 u98 98),Z3437,Z3437⟩⟩,⟨⟨Z928,Z5192,Z928,Z928⟩,⟨(R (R Z1787 u3 3) u33 33),Z5869,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u49 Z2686 49),Z7054,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3660⟩⟩,⟨⟨⟨Z178,Z4021,Z178,Z178⟩,⟨(R Z1169 u21 21),Z5476,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2024 u119 119),Z6244,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3049,(R Z7257 u74 74),Z3049,Z3049⟩⟩,⟨⟨(R Z349 u69 69),Z4572,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u89 Z1388 89),Z5671,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2273 112),(R Z6548 u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3264,(R (R Z7409 u13 13) u77 77),Z3264,Z3264⟩⟩,⟨⟨(R Z617 u74 74),Z4897,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1561 96),Z5807,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z6788 u13 13) u77 77) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3498,Z7597,Z3498,Z3498⟩⟩,⟨⟨Z982,Z5267,Z982,Z982⟩,⟨Z1817,Z5968,Z1817,Z1817⟩,⟨(R u55 Z2789 55),Z7082,(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4181,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1219 32),Z5529,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R (R Z6298 u13 13) u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3103,(R (R Z7298 u13 13) u77 77),Z3103,Z3103⟩⟩,⟨⟨Z391,Z4645,Z391,Z391⟩,⟨(R u32 Z1420 32),Z5707,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2329,Z6597,Z2329,Z2329⟩,⟨Z3324,(R (R (R Z7452 u13 13) u77 77) u98 98),Z3324,Z3324⟩⟩,⟨⟨Z749,Z5001,Z749,Z749⟩,⟨(R u96 Z1605 96),Z5828,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2513 113),(R Z6846 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,(R Z7757 u98 98),Z3540,Z3540⟩⟩,⟨⟨Z1014,Z5334,Z1014,Z1014⟩,⟨(R Z1868 u98 98),Z6024,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2866,(R Z7140 u118 118),Z2866,Z2866⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1040,Z5380,Z1040,Z1040⟩,⟨Z1925,Z6119,Z1925,Z1925⟩,⟨Z2990,(R (R (R Z7188 u13 13) u74 74) u77 77),Z2990,Z2990⟩⟩,⟨⟨Z293,Z4389,Z293,Z293⟩,⟨(R u89 Z1299 89),Z5571,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R (R Z2185 u74 74) u105 105),Z6350,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨(R Z3155 u117 117),(R Z7327 u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4717,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5752,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2388 112),(R Z6731 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,(R (R Z7487 u13 13) u77 77),Z3397,Z3397⟩⟩,⟨⟨(R Z905 u50 50),Z5081,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1656 96),Z5855,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7001,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3632⟩⟩,⟨⟨⟨Z139,Z3870,Z139,Z139⟩,⟨(R u85 Z1124 85),Z5408,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1977,(R Z6210 u74 74),Z1977,Z1977⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7212 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z316,Z4489,Z316,Z316⟩,⟨(R u89 Z1338 89),Z5637,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2236 u105 105),Z6414,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u55 Z3222 55),(R Z7389 u118 118),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z565,Z4793,Z565,Z565⟩,⟨(R u32 Z1533 32),Z5785,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2433 112),Z6765,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3455,Z7536,Z3455,Z3455⟩⟩,⟨⟨(R Z933 u81 81),Z5201,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1796,Z5874,Z1796,Z1796⟩,⟨(R u49 Z2698 49),(R Z7063 u118 118),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3666⟩⟩,⟨⟨⟨Z182,Z4045,Z182,Z182⟩,⟨(R u85 Z1186 85),Z5482,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2035 48),Z6264,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3054,(R Z7263 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z354,Z4597,Z354,Z354⟩,⟨(R u89 Z1397 89),Z5684,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2280 112),(R Z6560 u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7415 u13 13) u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z695 u13 13),Z4911,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1577 32),Z5812,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2481 112),Z6793,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3505,(R Z7607 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R Z986 u81 81),Z5292,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1828,(R Z5990 u98 98),Z1828,Z1828⟩,⟨(R u55 Z2797 55),(R Z7090 u118 118),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3758⟩⟩,⟨⟨⟨Z249,Z4229,Z249,Z249⟩,⟨(R u96 Z1235 96),Z5550,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),(R (R Z6314 u13 13) u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3108,(R (R Z7304 u13 13) u77 77),Z3108,Z3108⟩⟩,⟨⟨Z404,Z4661,Z404,Z404⟩,⟨(R u32 Z1430 32),Z5723,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2344 u77 77) u105 105),Z6608,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3328,(R (R Z7458 u13 13) u77 77),Z3328,Z3328⟩⟩,⟨⟨(R Z773 u77 77),Z5027,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1629 32),Z5832,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2557 113),(R (R Z6886 u13 13) u77 77),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R (R Z7762 u98 98) u118 118),Z3566,Z3566⟩⟩,⟨⟨Z1018,Z5338,Z1018,Z1018⟩,⟨Z1873,(R (R Z6042 u13 13) u77 77),Z1873,Z1873⟩,⟨(R Z2892 u118 118),(R Z7147 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3855,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5389,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1934,Z6136,Z1934,Z1934⟩,⟨Z2994,(R (R (R Z7194 u13 13) u74 74) u77 77),Z2994,Z2994⟩⟩,⟨⟨(R Z297 u69 69),Z4405,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5580,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,⟨Z3163,(R (R Z7357 u98 98) u118 118),Z3163,Z3163⟩⟩,⟨⟨Z542,Z4732,Z542,Z542⟩,⟨(R u85 Z1501 85),Z5764,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2403 48),Z6745,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3418,(R Z7496 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z920,Z5151,Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5860,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2670,(R Z7039 u74 74),Z2670,Z2670⟩,Z3639⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,⟨Z1133,Z5412,Z1133,Z1133⟩,⟨(R u55 Z1991 55),(R Z6224 u74 74),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z3035,(R (R Z7222 u74 74) u118 118),Z3035,Z3035⟩⟩,⟨⟨Z332,Z4512,Z332,Z332⟩,⟨(R Z1359 u74 74),Z5648,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2240,Z6428,Z2240,Z2240⟩,⟨(R u55 Z3229 55),Z7397,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z590,Z4846,Z590,Z590⟩,⟨(R u96 Z1547 96),Z5792,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2437 112),(R Z6774 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3465,(R Z7552 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R Z958 u51 51),Z5240,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1800,Z5930,Z1800,Z1800⟩,⟨Z2748,(R (R (R Z7072 u13 13) u77 77) u98 98),Z2748,Z2748⟩,Z3694⟩⟩,⟨⟨⟨Z186,Z4101,Z186,Z186⟩,⟨(R u32 Z1203 32),Z5493,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),(R Z6276 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3080,(R Z7269 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z366,Z4613,Z366,Z366⟩,⟨(R u89 Z1402 89),Z5693,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2287 112),Z6578,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7421 u13 13) u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z721 u77 77),Z4932,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1581 32),Z5816,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2485 112),Z6804,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3510,Z7631,Z3510,Z3510⟩⟩,⟨⟨Z993,Z5305,Z993,Z993⟩,⟨Z1839,Z6000,Z1839,Z1839⟩,⟨(R u55 (R Z2808 u51 51) 55),Z7099,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3762⟩⟩,⟨⟨⟨Z262,Z4288,Z262,Z262⟩,⟨(R u96 Z1242 96),Z5556,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R Z6319 u13 13) u77 77),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨Z3115,(R Z7310 u98 98),Z3115,Z3115⟩⟩,⟨⟨Z472,Z4676,Z472,Z472⟩,⟨(R u96 Z1444 96),Z5730,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2348,Z6628,Z2348,Z2348⟩,⟨Z3337,(R (R (R Z7463 u13 13) u77 77) u118 118),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5043,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5839,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2605 113),(R (R Z6932 u13 13) u77 77),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3577,Z7786,Z3577,Z3577⟩⟩,⟨⟨Z1024,Z5357,Z1024,Z1024⟩,⟨Z1886,Z6066,Z1886,Z1886⟩,⟨(R u113 Z2930 113),(R Z7164 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5399,Z1095,Z1095⟩,⟨Z1948,Z6160,Z1948,Z1948⟩,⟨Z2998,(R (R (R Z7200 u13 13) u74 74) u77 77),Z2998,Z2998⟩⟩,⟨⟨Z302,Z4441,Z302,Z302⟩,⟨Z1325,Z5585,Z1325,Z1325⟩,⟨(R u41 Z2204 41),(R Z6384 u118 118),(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨Z3181,Z7369,Z3181,Z3181⟩⟩,⟨⟨Z548,Z4758,Z548,Z548⟩,⟨Z1519,Z5771,Z1519,Z1519⟩,⟨(R u48 Z2409 48),(R Z6750 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3428,(R Z7522 u98 98),Z3428,Z3428⟩⟩,⟨⟨Z924,Z5174,Z924,Z924⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5865,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2678,(R Z7047 u74 74),Z2678,Z2678⟩,Z3647⟩⟩,⟨⟨⟨Z173,Z3981,Z173,Z173⟩,⟨(R u55 Z1155 55),Z5417,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2007,(R (R Z6236 u13 13) u77 77),Z2007,Z2007⟩,⟨Z3045,(R (R Z7249 u74 74) u98 98),Z3045,Z3045⟩⟩,⟨⟨Z345,Z4545,Z345,Z345⟩,⟨Z1380,Z5661,Z1380,Z1380⟩,⟨(R u48 Z2259 48),Z6448,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3259 u119 119),(R (R Z7403 u13 13) u77 77),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z611,Z4865,Z611,Z611⟩,⟨(R u96 Z1557 96),Z5798,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z6783 u13 13) u77 77) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3491,(R Z7591 u98 98),Z3491,Z3491⟩⟩,⟨⟨Z967,Z5257,Z967,Z967⟩,⟨Z1812,Z5958,Z1812,Z1812⟩,⟨(R Z2755 u50 50),(R (R (R Z7077 u13 13) u77 77) u118 118),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3703⟩⟩,⟨⟨⟨Z190,Z4124,Z190,Z190⟩,⟨(R u32 Z1212 32),Z5505,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2053,Z6288,Z2053,Z2053⟩,⟨Z3094,(R (R Z7286 u74 74) u118 118),Z3094,Z3094⟩⟩,⟨⟨Z378,Z4625,Z378,Z378⟩,⟨Z1413,Z5700,Z1413,Z1413⟩,⟨Z2303,Z6590,Z2303,Z2303⟩,⟨Z3320,(R (R (R Z7447 u13 13) u77 77) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R Z745 u13 13),Z4946,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1601 96),Z5824,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2506 113),(R Z6839 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3533,(R Z7745 u98 98),Z3533,Z3533⟩⟩,⟨⟨Z1005,Z5312,Z1005,Z1005⟩,⟨Z1854,(R Z6012 u118 118),Z1854,Z1854⟩,⟨Z2840,(R Z7128 u98 98),Z2840,Z2840⟩,Z3767⟩⟩,⟨⟨⟨Z284,Z4309,Z284,Z284⟩,⟨(R u89 Z1281 89),Z5560,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u41 Z2141 41),(R (R (R Z6330 u13 13) u77 77) u118 118),(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨Z3125,(R Z7315 u118 118),Z3125,Z3125⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4693,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5741,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2364 48),Z6672,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,(R (R (R Z7474 u13 13) u77 77) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5055,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5846,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2626 u119 119),(R (R Z6938 u13 13) u77 77),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3613,(R Z7803 u118 118),Z3613,Z3613⟩⟩,⟨⟨Z1029,Z5363,Z1029,Z1029⟩,⟨(R Z1896 u33 33),Z6092,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2958,(R Z7174 u74 74),Z2958,Z2958⟩,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32401 ok32401)
