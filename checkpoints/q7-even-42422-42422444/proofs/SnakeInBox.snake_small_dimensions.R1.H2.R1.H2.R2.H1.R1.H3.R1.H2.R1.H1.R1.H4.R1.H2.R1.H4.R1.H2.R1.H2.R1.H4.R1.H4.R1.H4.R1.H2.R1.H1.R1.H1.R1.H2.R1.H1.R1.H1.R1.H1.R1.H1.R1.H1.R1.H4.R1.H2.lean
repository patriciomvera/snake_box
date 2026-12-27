import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s28223 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 783718705078321192) (lf 90117) (lf 90117)) (node (lf 16174686377) (lf 7748263089678137262088) (lf 16174686377) (lf 16174686377)) (node (lf 1108003719927611542) (lf 1071972167417741350) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178765)) (node (node (lf 95668115996810) (lf 954862087988478004) (lf 95668115996810) (lf 95668115996810)) (node (lf 67624193450035) (lf 693631310979350540) (lf 67624193450035) (lf 67624193450035)) (node (lf 1621361843598065704) (lf 1126029657402867762) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3440961)) (node (node (lf 102814874558603) (lf 1117005968225271886) (lf 102814874558603) (lf 102814874558603)) (node (lf 1614019) (lf 137449020801046) (lf 1614019) (lf 1614019)) (lf 16846315731) (lf 3285391)) (node (node (lf 57727112241189) (lf 9150296715071022415900) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114897932) (lf 8560235090792355086362) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9372081034555501134042) (lf 774708756306296856))) (node (node (node (lf 40134926082057) (lf 981877088682983464) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363716799950966136882) (lf 693629112761401352) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 67626072694811) (lf 16778215474) (lf 67626072694811) (lf 67626072694811)) (lf 3522841)) (node (node (lf 12147990681) (lf 954863187500105782) (lf 12147990681) (lf 12147990681)) (node (lf 4094074909) (lf 9395650572) (lf 4094074909) (lf 4094074909)) (lf 62129722466349) (lf 3342663)) (node (node (lf 12684861595) (lf 1117010366271782998) (lf 12684861595) (lf 12684861595)) (node (lf 116561924366530) (lf 8781596017478249103382) (lf 116561924366530) (lf 116561924366530)) (lf 1135043461982863572) (lf 3424633)) (node (node (lf 128104984289417) (lf 9371783759039157452854) (lf 128104984289417) (lf 128104984289417)) (node (lf 7583965263) (lf 115459727441956) (lf 7583965263) (lf 7583965263)) (lf 139105000128748) (lf 734173611149213724))) (node (node (node (lf 1812045835) (lf 954857689941966892) (lf 1812045835) (lf 1812045835)) (node (lf 34638307581975) (lf 9127116808) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241755165) (lf 127557442535506) (lf 6241755165) (lf 6241755165)) (lf 3227941)) (node (node (lf 1252047979033067543) (lf 981891933633462330) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341815) (lf 693636809342795798) (lf 4228341815) (lf 4228341815)) (lf 1135039063399170220) (lf 3293523)) (node (node (lf 1564831) (lf 1144050655733727352) (lf 1564831) (lf 1564831)) (node (lf 44535120453641) (lf 945840589646381082) (lf 44535120453641) (lf 44535120453641)) (lf 136905775308983) (lf 3408255)) (node (node (lf 130303739076749) (lf 1125984577896005658) (lf 130303739076749) (lf 130303739076749)) (node (lf 1089988771796639938) (lf 8781541981979301953572) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 140204578824383) (lf 963877533110681628))) (node (node (node (lf 112710479093899) (lf 927837191689322542) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639541) (lf 134149546344456) (lf 8120639541) (lf 8120639541)) (node (lf 12987084339227268874272) (lf 135255903092846) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3457327)) (node (node (lf 10268893321) (lf 1135017070347386952) (lf 10268893321) (lf 10268893321)) (node (lf 17114325175) (lf 891795194289373206) (lf 17114325175) (lf 17114325175)) (lf 111225898279995991998988336) (lf 3514795)) (node (node (lf 10773132748219717271556) (lf 8043483061248158040088) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107537419) (lf 891797393312727066) (lf 6107537419) (lf 6107537419)) (lf 1121531563521933496) (lf 900827137522073616)) (node (node (lf 3288719401) (lf 14093918290) (lf 3288719401) (lf 3288719401)) (node (lf 47834326425623) (lf 16375513126) (lf 47834326425623) (lf 47834326425623)) (lf 3260675) (lf 900827138461597726)))) (node (node (node (node (lf 1597579) (lf 878301994170105896) (lf 1597579) (lf 1597579)) (node (lf 1378131176279400482) (lf 82472499068936) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5973401625) (lf 1099009158747635750) (lf 5973401625) (lf 5973401625)) (lf 3440913)) (node (node (lf 113261375897738) (lf 981891933230809140) (lf 113261375897738) (lf 113261375897738)) (node (lf 138001394393243) (lf 8707556834106585333772) (lf 138001394393243) (lf 138001394393243)) (node (lf 136904835670185) (lf 9224317900536851087428) (lf 136904835670185) (lf 136904835670185)) (lf 3547567)) (node (node (lf 120407194820747) (lf 963886879429279828) (lf 120407194820747) (lf 120407194820747)) (node (lf 46734412161093) (lf 1071939182068645910) (lf 46734412161093) (lf 46734412161093)) (lf 68727597867061) (lf 3482023)) (node (node (lf 57728185999399) (lf 9298113862040845713436) (lf 57728185999399) (lf 57728185999399)) (node (lf 15839371404) (lf 9003056027753991962650) (lf 15839371404) (lf 15839371404)) (lf 9298289549712696230074) (lf 837759151089598488))) (node (node (node (lf 9740205152083657170948) (lf 1134999476013858856) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12685058213) (lf 8559982879317617229832) (lf 12685058213) (lf 12685058213)) (node (lf 14698569883) (lf 129755526299716) (lf 14698569883) (lf 14698569883)) (lf 3375389)) (node (node (lf 12080873624) (lf 981891933365026870) (lf 12080873624) (lf 12080873624)) (node (lf 12685107381) (lf 127552744914956) (lf 12685107381) (lf 12685107381)) (lf 1639371844329504812) (lf 3244363)) (node (node (lf 1302559) (lf 1144031966183538774) (lf 1302559) (lf 1302559)) (node (lf 179226167279687) (lf 9076897045045469675542) (lf 179226167279687) (lf 179226167279687)) (lf 1135043461982617780) (lf 3219847)) (node (node (lf 1044931881915941000) (lf 74769341095944) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436448785) (lf 135250937036836) (lf 5436448785) (lf 5436448785)) (lf 139104597409980) (lf 878297595318222876))) (node (node (node (lf 10403029131) (lf 981891932693938220) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669463) (lf 945830694041731080) (lf 135802102669463) (lf 135802102669463)) (node (lf 2089179) (lf 135254024044626) (lf 2089179) (lf 2089179)) (lf 3162407)) (node (node (lf 118209782161559) (lf 1144016570873266234) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309039) (lf 8781343815899115896854) (lf 4228309039) (lf 4228309039)) (lf 62129856700463) (lf 3359063)) (node (node (lf 270353) (lf 5829855753602429288464) (lf 270353) (lf 270353)) (node (lf 99135754527527676485877768) (lf 1125984577425555482) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1144050111280234678) (lf 3539327)) (node (node (lf 1062946280693858444) (lf 90163309215777) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972369477) (lf 9224317882944665042980) (lf 48933972369477) (lf 48933972369477)) (lf 17114783935) (lf 1116982328255512604))) (node (node (node (lf 112711552868493) (lf 981891932828155950) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 891787497708077064) (lf 12416639129) (lf 12416639129)) (node (lf 1925283) (lf 137455463252086) (lf 1925283) (lf 1925283)) (lf 3277107)) (node (node (lf 32437673631771) (lf 963882481382768716) (lf 32437673631771) (lf 32437673631771)) (node (lf 516145) (lf 1098960780235423766) (lf 516145) (lf 516145)) (lf 132507192107185) (lf 3228003)) (node (node (lf 94569275629730) (lf 6641539518842936737816) (lf 94569275629730) (lf 94569275629730)) (node (lf 181425459003402) (lf 1071941381091901466) (lf 181425459003402) (lf 181425459003402)) (lf 2056315) (lf 963859940119330832)) (node (node (lf 7583703085) (lf 16375513121) (lf 7583703085) (lf 7583703085)) (node (lf 12618104419557713788950) (lf 108856349179942) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3350935) (lf 954852741804097566)))) (node (node (node (node (lf 4630585349) (lf 900827139132686376) (lf 4630585349) (lf 4630585349)) (node (lf 31339638579237) (lf 7748308125674411048968) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973286937) (lf 13153894450) (lf 5973286937) (lf 5973286937)) (lf 3211543)) (node (node (lf 10035389090458612408332) (lf 1144021519816441908) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 137451571470490) (lf 7231862344203410636812) (lf 137451571470490) (lf 137451571470490)) (node (lf 136355079848104) (lf 9076843028238220197958) (lf 136355079848104) (lf 136355079848104)) (lf 3260741)) (node (node (lf 981886983818403978) (lf 1080980469741125716) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1459212463857270853) (lf 8707745990788493377558) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1675407239156768820) (lf 3277173)) (node (node (lf 89464347826477860678582308) (lf 7896107270340352737310) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465223) (lf 9224470999834437779482) (lf 5436465223) (lf 5436465223)) (lf 114852675792889672658419804) (lf 927831143637172248))) (node (node (node (lf 110512261177481) (lf 810742501865848876) (lf 110512261177481) (lf 110512261177481)) (node (lf 1499191) (lf 9224065665972369047560) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 137452107808836) (lf 6241869909) (lf 6241869909)) (lf 3359007)) (node (node (lf 1237015) (lf 1144014371850010678) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 135249326424076) (lf 12685058221) (lf 12685058221)) (lf 139104396091597) (lf 3391821)) (node (node (lf 1288063580436160534) (lf 1117012567442522202) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 117661167575234) (lf 7231862351899992031258) (lf 117661167575234) (lf 117661167575234)) (lf 66528440148023) (lf 3342715)) (node (node (lf 59926403915789) (lf 10066599958) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 945846087204618276) (lf 1728595) (lf 1728595)) (lf 115457138711704186634747966) (lf 900809546141335580))) (node (node (node (lf 24740152582149) (lf 1144008874291871788) (lf 24740152582149) (lf 24740152582149)) (node (lf 135252279746710) (lf 1107960283042988040) (lf 135252279746710) (lf 135252279746710)) (node (lf 1761439) (lf 134155988795496) (lf 1761439) (lf 1761439)) (lf 3326247)) (node (node (lf 117659959230615) (lf 954873083104755784) (lf 117659959230615) (lf 117659959230615)) (node (lf 8523341871) (lf 738672804811276310) (lf 8523341871) (lf 8523341871)) (lf 132507191861423) (lf 3440987)) (node (node (lf 417827) (lf 9150269686876188377104) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 115459056353306) (lf 128106595131529) (lf 128106595131529)) (lf 113643749955258445950812216) (lf 878287698908119056)) (node (node (lf 61026184060967) (lf 127550328455201) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308438262711230532) (lf 9224480012531250675748) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1056889) (lf 774708756708950046))) (node (node (node (lf 918828891648401546) (lf 1144009973803499566) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16711622837) (lf 8781695088973470040072) (lf 16711622837) (lf 16711622837)) (node (lf 1908841) (lf 1107993268392067122) (lf 1908841) (lf 1908841)) (lf 3424565)) (node (node (lf 50031738740763) (lf 1080976071694614604) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 107762206408726) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 132507124990128) (lf 3178857)) (node (node (lf 10846928735012546469922) (lf 9297870665461944008728) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7315529805) (lf 7748515301152875118618) (lf 7315529805) (lf 7315529805)) (lf 69827243499579) (lf 1135014318145765392)) (node (node (lf 11879702701) (lf 891820483057057825) (lf 11879702701) (lf 11879702701)) (node (lf 14430134423) (lf 137447141163046) (lf 14430134423) (lf 14430134423)) (lf 3514795) (lf 981874339568369694)))) (node (node (node (node (lf 1122313) (lf 927848736896958504) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 9076473698983914684424) (lf 64324987412517) (lf 64324987412517)) (node (lf 8255152219) (lf 15838576690) (lf 8255152219) (lf 8255152219)) (lf 3408153)) (node (node (lf 11879456909) (lf 918834390481076278) (lf 11879456909) (lf 11879456909)) (node (lf 4094124077) (lf 882782497342275596) (lf 4094124077) (lf 4094124077)) (lf 137454927315179) (lf 3211591)) (node (node (lf 10478164998020239958042) (lf 981902377450422358) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117111747322053) (lf 8781541974282720559126) (lf 117111747322053) (lf 117111747322053)) (lf 139104933028053) (lf 3252619)) (node (node (lf 128104984289445) (lf 8043735271623384268840) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040714439) (lf 1071946878649942052) (lf 16040714439) (lf 16040714439)) (lf 139105067245805) (lf 1080953530968047640))) (node (node (node (lf 109962438246537) (lf 900827139401121836) (lf 109962438246537) (lf 109962438246537)) (node (lf 34638307680295) (lf 7231862342004387381256) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241820749) (lf 130855172161606) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 47832447049751) (lf 927843788759089210) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 8781713105571002810380) (lf 16980091053) (lf 16980091053)) (lf 1135039063399416012) (lf 3162451)) (node (node (lf 1302683) (lf 1117024659922944112) (lf 1302683) (lf 1302683)) (node (lf 48933166964805) (lf 9002749782979330211866) (lf 48933166964805) (lf 48933166964805)) (lf 1684412239320891446) (lf 3473789)) (node (node (lf 130304007577765) (lf 84665751052314) (lf 130304007577765) (lf 130304007577765)) (node (lf 185823505580115) (lf 1107975676205875236) (lf 185823505580115) (lf 185823505580115)) (lf 140204578889967) (lf 927831143905607708))) (node (node (node (lf 81000834017453136196747268) (lf 837765199141748782) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3825655849) (lf 115457848393736) (lf 3825655849) (lf 3825655849)) (node (lf 1144034166482518174) (lf 134156257230956) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3375405)) (node (node (lf 10330428900450345598984) (lf 981894680869027912) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819325087) (lf 8781388851895389683734) (lf 12819325087) (lf 12819325087)) (lf 1144045712696787118) (lf 3408225)) (node (node (lf 24741763391493) (lf 5829873772398985314328) (lf 24741763391493) (lf 24741763391493)) (node (lf 127556839325832) (lf 134150754304026) (lf 127556839325832) (lf 127556839325832)) (lf 136905775554745) (lf 810737552788455440)) (node (node (lf 16040583343) (lf 13154394180) (lf 16040583343) (lf 16040583343)) (node (lf 16443416773) (lf 14093533222) (lf 16443416773) (lf 16443416773)) (lf 3195139) (lf 819744752982736926))) (node (node (node (lf 11745353873) (lf 900827139937992756) (lf 11745353873) (lf 11745353873)) (node (lf 1531963) (lf 675616912469835788) (lf 1531963) (lf 1531963)) (node (lf 66527500509225) (lf 1126008766681628722) (lf 66527500509225) (lf 66527500509225)) (lf 3506491)) (node (node (lf 10404369013426501148682) (lf 963883580894396494) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548473) (lf 129752439291926) (lf 1548473) (lf 1548473)) (lf 16846332147) (lf 3178861)) (node (node (lf 1384489) (lf 9150548914451132366872) (lf 1384489) (lf 1384489)) (node (lf 7315496973) (lf 7748524308352129875994) (lf 7315496973) (lf 7315496973)) (lf 140204713140467) (lf 734173610880778264)) (node (node (lf 11879686313) (lf 5534653800828964536328) (lf 11879686313) (lf 11879686313)) (node (lf 16577650887) (lf 1107993268392067110) (lf 16577650887) (lf 16577650887)) (lf 3227913) (lf 1134996726899245086))))) (node (node (node (node (node (lf 286725) (lf 810740302842593320) (lf 286725) (lf 286725)) (node (lf 16174686353) (lf 5682272789415183171592) (lf 16174686353) (lf 16174686353)) (node (lf 5973401685) (lf 1108000964973576230) (lf 5973401685) (lf 5973401685)) (lf 3244301)) (node (node (lf 113260302041226) (lf 954870335466537012) (lf 113260302041226) (lf 113260302041226)) (node (lf 67623924949019) (lf 84671790792716) (lf 67623924949019) (lf 67623924949019)) (node (lf 136905372803273) (lf 1108019656671526962) (lf 136905372803273) (lf 136905372803273)) (lf 3473729)) (node (node (lf 120407060603019) (lf 1135020366734786638) (lf 120407060603019) (lf 120407060603019)) (node (lf 1630403) (lf 882787994900512790) (lf 1630403) (lf 1630403)) (lf 1126035163149394130) (lf 3375473)) (node (node (lf 26940786663433) (lf 9297870667660967264284) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 8707809043382299934746) (lf 130305886822541) (lf 130305886822541)) (lf 9372081034555501134010) (lf 783715955561054232))) (node (node (node (lf 9740061028098951421956) (lf 981891932425502760) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11363716799950966136868) (lf 7231817306008113594376) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8255135771) (lf 108864805060676) (lf 8255135771) (lf 8255135771)) (lf 3244315)) (node (node (lf 14295474329) (lf 963870386754863158) (lf 14295474329) (lf 14295474329)) (node (lf 8389107765) (lf 107761535320076) (lf 8389107765) (lf 8389107765)) (lf 68726792233005) (lf 3539273)) (node (node (lf 103914386186381) (lf 1135024764781297750) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 9076743922658138800150) (lf 1630279) (lf 1630279)) (lf 1135043461982863540) (lf 3449251)) (node (node (lf 128105521160329) (lf 7896107283534492270646) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465169) (lf 127554355527716) (lf 5436465169) (lf 5436465169)) (lf 1139548161054703804) (lf 878288799225069596))) (node (node (node (lf 106507) (lf 954870334929666092) (lf 106507) (lf 106507)) (node (lf 65425170161703) (lf 74770146443272) (lf 65425170161703) (lf 65425170161703)) (node (lf 8389369885) (lf 129756465823826) (lf 8389369885) (lf 8389369885)) (lf 3260709)) (node (node (lf 1252047979033116695) (lf 1080966176089964602) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341807) (lf 7231817313704694988822) (lf 4228341807) (lf 4228341807)) (lf 1957999) (lf 3342675)) (node (node (lf 270367) (lf 1144052854756982908) (lf 270367) (lf 270367)) (node (lf 57730333745223) (lf 1044919782924927002) (lf 57730333745223) (lf 57730333745223)) (lf 1144050661371822294) (lf 3441023)) (node (node (lf 130304812884109) (lf 90162503909409) (lf 130304812884109) (lf 130304812884109)) (node (lf 1089990970819895490) (lf 9076689887159191650340) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 17114816703) (lf 981874339434151964))) (node (node (node (lf 112711552835723) (lf 954858789453594670) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639513) (lf 135249057988616) (lf 8120639513) (lf 8120639513)) (node (lf 2900002) (lf 137454926381166) (lf 2900002) (lf 2900002)) (lf 3162419)) (node (node (lf 12416393353) (lf 1144024267454660680) (lf 12416393353) (lf 12416393353)) (node (lf 12819226783) (lf 945838390623125526) (lf 12819226783) (lf 12819226783)) (lf 111225898279995991730552880) (lf 3539297)) (node (node (lf 10773132750418740527108) (lf 9297861658262689251352) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6107553803) (lf 945840589646479386) (lf 6107553803) (lf 6107553803)) (lf 136905708437688) (lf 918841536031588368)) (node (node (lf 7583703087) (lf 15570108449) (lf 7583703087) (lf 7583703087)) (node (lf 65426781003799) (lf 16509747238) (lf 65426781003799) (lf 65426781003799)) (lf 3293443) (lf 918823944785068062)))) (node (node (node (node (lf 13020446858) (lf 837761900606865448) (lf 13020446858) (lf 13020446858)) (node (lf 1378133375302656034) (lf 675614714251886600) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5973385289) (lf 1126030756914511910) (lf 5973385289) (lf 5973385289)) (lf 3457297)) (node (node (lf 1187857) (lf 1080962877555081268) (lf 1187857) (lf 1187857)) (node (lf 138001528610971) (lf 9224065668171392303116) (lf 138001528610971) (lf 138001528610971)) (node (lf 136355549880520) (lf 8707908145663846449220) (lf 136355549880520) (lf 136355549880520)) (lf 3178821)) (node (node (lf 837756402579759242) (lf 963886881576763476) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 42336097181701) (lf 1107967979624480790) (lf 42336097181701) (lf 42336097181701)) (lf 66528305913909) (lf 3506545)) (node (node (lf 57727112241161) (lf 6715425577628246376478) (lf 57727112241161) (lf 57727112241161)) (node (lf 129756131000460) (lf 9224416956638909235226) (lf 129756131000460) (lf 129756131000460)) (lf 9372076526007534436538) (lf 878304192119652376))) (node (node (node (lf 9740205152083657228297) (lf 1144006675268616232) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 16443220149) (lf 8707556831907562078216) (lf 16443220149) (lf 16443220149)) (node (lf 16846119067) (lf 130855037943876) (lf 16846119067) (lf 16846119067)) (lf 3391773)) (node (node (lf 14228357272) (lf 1080963977066709046) (lf 14228357272) (lf 14228357272)) (node (lf 12685107373) (lf 129751768203276) (lf 12685107373) (lf 12685107373)) (lf 1639378441399271468) (lf 3260747)) (node (node (lf 1288047087694594070) (lf 1080983768276009050) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 179226167328839) (lf 9224480004834669281302) (lf 179226167328839) (lf 179226167328839)) (lf 2023543) (lf 3244411)) (node (node (lf 1044936279962452104) (lf 9127075848) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7583965257) (lf 137449960325156) (lf 7583965257) (lf 7583965257)) (lf 2089087) (lf 819744752848519196))) (node (node (node (lf 1269899) (lf 1080958479508570156) (lf 1269899) (lf 1269899)) (node (lf 135802505322647) (lf 1044909887320277000) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794207) (lf 137453047332946) (lf 1794207) (lf 1794207)) (lf 3211559)) (node (node (lf 118209782210711) (lf 918844286085726280) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 9002704744784033169430) (lf 4228309023) (lf 4228309023)) (lf 69826438094895) (lf 3424599)) (node (node (lf 1335331) (lf 6641512492847125954576) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 10335174682) (lf 128106595147973) (lf 128106595147973)) (lf 2039929) (lf 734170311808974864)) (node (node (lf 1062952877965025420) (lf 90168610930724) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 64327403610195) (lf 9076843009546522525732) (lf 64327403610195) (lf 64327403610195)) (lf 1148555360443678910) (lf 1134996726765027356))) (node (node (node (lf 112711552966797) (lf 1080959579020197934) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 1044909887320375304) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 891820483057057842) (lf 1990851) (lf 1990851)) (lf 3309875)) (node (node (lf 50029859676187) (lf 963882483530252364) (lf 50029859676187) (lf 50029859676187)) (node (lf 516129) (lf 1107967979624382486) (lf 516129) (lf 516129)) (lf 132507192074417) (lf 3260771)) (node (node (lf 98967322140834) (lf 6862900447727854010392) (lf 98967322140834) (lf 98967322140834)) (node (lf 181425459019786) (lf 1098962979258777626) (lf 181425459019786) (lf 181425459019786)) (lf 69827377979483) (lf 963877532305375248)) (node (node (lf 3288670225) (lf 16375619700) (lf 3288670225) (lf 3288670225)) (node (lf 12618104419557713690646) (lf 115454224252966) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3416479) (lf 954870333990141982)))) (node (node (node (node (lf 2483134469) (lf 918826693899681832) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864371) (lf 8559964864919107715080) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120901657) (lf 13288128562) (lf 8120901657) (lf 8120901657)) (lf 3277079)) (node (node (lf 10035389090458612408328) (lf 837769597188259894) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 137451705688218) (lf 8707601870102859120652) (lf 137451705688218) (lf 137451705688218)) (node (lf 16040960235) (lf 9224416980828165046342) (lf 16040960235) (lf 16040960235)) (lf 3293509)) (node (node (lf 981886983952621706) (lf 1135023665269669972) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1459208065542299652) (lf 7748524306153106620438) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1675405039931916340) (lf 3309941)) (node (node (lf 89464347826477860678582280) (lf 8043618178033072422952) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7449731143) (lf 11006165028) (lf 7449731143) (lf 7449731143)) (lf 114852675792889672658288700) (lf 963859940656201752))) (node (node (node (lf 110512261243017) (lf 819749701120606252) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339772796967) (lf 738665108229881864) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869901) (lf 115462009143366) (lf 6241869901) (lf 6241869901)) (lf 3408159)) (node (node (lf 30238650343447) (lf 900822190994817082) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058205) (lf 137448349712396) (lf 12685058205) (lf 12685058205)) (lf 139104396091565) (lf 3457357)) (node (node (lf 10671579287) (lf 1135026963804553306) (lf 10671579287) (lf 10671579287)) (node (lf 117661570228418) (lf 7305649328194964455450) (lf 117661570228418) (lf 117661570228418)) (lf 69826975031351) (lf 3391869)) (node (node (lf 11068532865974057410572) (lf 1107967980363235350) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 50033618231379) (lf 1044925280483164196) (lf 50033618231379) (lf 50033618231379)) (lf 14093889002893577470014) (lf 900827138327379996))) (node (node (node (lf 42334217707533) (lf 1144021519279570988) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252682399894) (lf 9127215112) (lf 135252682399894) (lf 135252682399894)) (node (lf 2089167) (lf 135255500439656) (lf 2089167) (lf 2089167)) (lf 3424553)) (node (node (lf 963870386419859607) (lf 954873085252239432) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341855) (lf 90170020102166) (lf 8523341855) (lf 8523341855)) (lf 1144046262788374734) (lf 3539291)) (node (node (lf 1351843) (lf 5829873768000938803216) (lf 1351843) (lf 1351843)) (node (lf 127556839325892) (lf 127553684439066) (lf 127556839325892) (lf 127556839325892)) (lf 113643749955258445145505848) (lf 734173610343907344)) (node (node (lf 61027123585063) (lf 409633) (lf 61027123585063) (lf 61027123585063)) (node (lf 134704470319301) (lf 409638) (lf 134704470319301) (lf 134704470319301)) (lf 1056881) (lf 783715955963707422))) (node (node (node (lf 918828892453707914) (lf 819754099167117364) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416524441) (lf 9003056017858387312648) (lf 12416524441) (lf 12416524441)) (node (lf 66528037642313) (lf 945864778902454322) (lf 66528037642313) (lf 66528037642313)) (lf 3359031)) (node (node (lf 10404224882845128286218) (lf 1135019267223158860) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564861) (lf 108861718052886) (lf 1564861) (lf 1564861)) (lf 132507124957360) (lf 3211625)) (node (node (lf 1324083581899038754) (lf 6715425574329711493144) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 6241755205) (lf 8560172040397571784730) (lf 6241755205) (lf 6241755205)) (lf 1702429936701104218) (lf 1144003925214478352)) (node (node (lf 11879702697) (lf 891820487016497220) (lf 11879702697) (lf 11879702697)) (node (lf 135804116164807) (lf 945863679390810150) (lf 135804116164807) (lf 135804116164807)) (lf 3547567) (lf 981891931754414110)))) (node (node (node (node (lf 22541666230281) (lf 954855490918711336) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325524299813) (lf 9224047651573859532808) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241869851) (lf 15972810802) (lf 6241869851) (lf 6241869851)) (lf 3424537)) (node (node (lf 11879456905) (lf 918841538581725238) (lf 11879456905) (lf 11879456905)) (node (lf 4094124061) (lf 945832893064986636) (lf 4094124061) (lf 4094124061)) (lf 1941613) (lf 3227975)) (node (node (lf 85837127663781805736280076) (lf 981902379597906006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 954875284611965122) (lf 9076689879462610255894) (lf 954875284611965122) (lf 954875284611965122)) (lf 139104933028021) (lf 3277175)) (node (node (lf 101716168319113) (lf 9150566937645734903848) (lf 101716168319113) (lf 101716168319113)) (node (lf 1958095) (lf 11006263332) (lf 1958095) (lf 1958095)) (lf 139105067245757) (lf 1116982327987077144))) (node (node (node (lf 109962438312073) (lf 918828892922937388) (lf 109962438312073) (lf 109962438312073)) (node (lf 30239992635415) (lf 7305649318299359805448) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369941) (lf 134153707094086) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 1252030385236410391) (lf 954865386523361338) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091037) (lf 6051225692985136201750) (lf 16980091037) (lf 16980091037)) (lf 1135039063399415980) (lf 3195219)) (node (node (lf 12819095707) (lf 1135039058432458864) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 9224110711864247484442) (lf 57729259987013) (lf 57729259987013)) (lf 1684415537855774774) (lf 3506557)) (node (node (lf 130304007577741) (lf 84671052791834) (lf 130304007577741) (lf 130304007577741)) (node (lf 185823505596499) (lf 7305793448880598712356) (lf 185823505596499) (lf 185823505596499)) (lf 17114816759) (lf 927848736091652124))) (node (node (node (lf 81000834017453136398098436) (lf 900815593925050414) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3825655833) (lf 127552476479496) (lf 3825655833) (lf 3825655833)) (node (lf 761945) (lf 135255768875116) (lf 761945) (lf 761945)) (lf 3391789)) (node (node (lf 10330573028833030774806) (lf 1080973872671359048) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 17114325179) (lf 9076536757075279380502) (lf 17114325179) (lf 17114325179)) (lf 1974385) (lf 3440993)) (node (node (lf 29139809902597) (lf 6862891440528599253016) (lf 29139809902597) (lf 29139809902597)) (node (lf 127556839309448) (lf 135250265948186) (lf 127556839309448) (lf 127556839309448)) (lf 136905775456441) (lf 819744752043212816)) (node (node (lf 130854635831471) (lf 13288128545) (lf 130854635831471) (lf 130854635831471)) (node (lf 134154714497220) (lf 15570108454) (lf 134154714497220) (lf 134154714497220)) (lf 3219847) (lf 837759151492251678))) (node (node (node (lf 13892837521) (lf 918833290969448500) (lf 13892837521) (lf 13892837521)) (node (lf 33539064487963) (lf 82472767504396) (lf 33539064487963) (lf 33539064487963)) (node (lf 1621361844068098120) (lf 1062964968028782642) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3350935)) (node (node (lf 87421711769739) (lf 963883583041880142) (lf 87421711769739) (lf 87421711769739)) (node (lf 1548465) (lf 130851950936086) (lf 1548465) (lf 1548465)) (lf 16443662547) (lf 3244397)) (node (node (lf 26940786663461) (lf 9150566928849641881624) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 8560181047596826542106) (lf 44535388872717) (lf 44535388872717)) (lf 140204713140459) (lf 878288798956634136)) (node (node (lf 11879686289) (lf 630578717172793352) (lf 11879686289) (lf 11879686289)) (node (lf 14430036119) (lf 945864778902454310) (lf 14430036119) (lf 14430036119)) (lf 3260681) (lf 1135014319085289502))))) (node (node (node (node (node (lf 141839281766404) (lf 878300894658461736) (lf 141839281766404) (lf 141839281766404)) (node (lf 32439284441139) (lf 6051207670890045292552) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401673) (lf 1126015363751493670) (lf 5973401673) (lf 5973401673)) (lf 3293453)) (node (node (lf 113261375783050) (lf 963869287243235380) (lf 113261375783050) (lf 113261375783050)) (node (lf 94905178124558541550665754) (lf 693631311784656908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136905372803241) (lf 1126035154961088562) (lf 136905372803241) (lf 136905372803241)) (lf 3506497)) (node (node (lf 120409073885339) (lf 1135020368882270286) (lf 120409073885339) (lf 120409073885339)) (node (lf 1728707) (lf 891795194289471510) (lf 1728707) (lf 1728707)) (lf 2007157) (lf 3441009)) (node (node (lf 57727649128487) (lf 7822338307344378200092) (lf 57727649128487) (lf 57727649128487)) (node (lf 15839371460) (lf 9002956948562189631514) (lf 15839371460) (lf 15839371460)) (lf 9372081034555501002938) (lf 810737553325326360))) (node (node (node (lf 9740205143287027277828) (lf 1080956280485314600) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12416622757) (lf 7305604282303086018568) (lf 12416622757) (lf 12416622757)) (node (lf 12765696388745191374874) (lf 115461874925636) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3277083)) (node (node (lf 14295670937) (lf 963877534855512118) (lf 14295670937) (lf 14295670937)) (node (lf 8389107757) (lf 108861046964236) (lf 8389107757) (lf 8389107757)) (lf 1639378441600868428) (lf 3162443)) (node (node (lf 12684861581) (lf 1135024766928781398) (lf 12684861581) (lf 12684861581)) (node (lf 47834058006599) (lf 9224434968838395494422) (lf 47834058006599) (lf 47834058006599)) (lf 1117027414004367540) (lf 3506553)) (node (node (lf 828759099802157192) (lf 9298113888429124780108) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436448841) (lf 130852890460196) (lf 5436448841) (lf 5436448841)) (lf 139105000128700) (lf 774708756574732316))) (node (node (node (lf 221195) (lf 963864889196724268) (lf 221195) (lf 221195)) (node (lf 65424633159703) (lf 882780298319020040) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794263) (lf 130855977467986) (lf 1794263) (lf 1794263)) (lf 3309861)) (node (node (lf 100615985504407) (lf 1116994973108994106) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341791) (lf 7305604289999667413014) (lf 4228341791) (lf 4228341791)) (lf 69826572574799) (lf 3391829)) (node (node (lf 270365) (lf 1144052856904466556) (lf 270365) (lf 270365)) (node (lf 57729259986953) (lf 1071941381091803162) (lf 57729259986953) (lf 57729259986953)) (lf 1144050661371822262) (lf 3473791)) (node (node (lf 846773498580074636) (lf 11006148641) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1089990970954113218) (lf 9224263839749136498724) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 17114783983) (lf 981891931620196380))) (node (node (node (lf 95118293082253) (lf 963865988708352046) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639157) (lf 137448081276936) (lf 12416639157) (lf 12416639157)) (node (lf 1990891) (lf 135256305746036) (lf 1990891) (lf 1990891)) (lf 3195187)) (node (node (lf 101165338640520) (lf 1144024269602144328) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325167) (lf 1044917583901671446) (lf 17114325167) (lf 17114325167)) (lf 111225898279994892218925104) (lf 3162467)) (node (node (lf 99517413531813) (lf 6198817661073102192664) (lf 99517413531813) (lf 99517413531813)) (node (lf 181425459019852) (lf 1044919782925025306) (lf 181425459019852) (lf 181425459019852)) (lf 136905708339384) (lf 927848735286345744)) (node (node (lf 3288703017) (lf 15838576673) (lf 3288703017) (lf 3288703017)) (node (lf 65426780905495) (lf 16778215462) (lf 65426780905495) (lf 65426780905495)) (lf 3318163) (lf 918841536971112478)))) (node (node (node (node (lf 872488965) (lf 878304193193394216) (lf 872488965) (lf 872488965)) (node (lf 1378133375436873762) (lf 7231799291609604079624) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 8120901717) (lf 1108019656671526950) (lf 8120901717) (lf 8120901717)) (lf 3490065)) (node (node (lf 10035244966473436856328) (lf 1116991674574110772) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 104466222637210) (lf 738667307253137420) (lf 104466222637210) (lf 104466222637210)) (node (lf 136355549880488) (lf 9076743949046417866822) (lf 136355549880488) (lf 136355549880488)) (lf 3195205)) (node (node (lf 981871590655615114) (lf 981901277938794580) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 46734143692805) (lf 1125982378402398230) (lf 46734143692805) (lf 46734143692805)) (lf 68727329169461) (lf 3539313)) (node (node (lf 57727112224777) (lf 7896017198347805163550) (lf 57727112224777) (lf 57727112224777)) (node (lf 129756131000460) (lf 9224434971037418749978) (lf 129756131000460) (lf 129756131000460)) (lf 2072701) (lf 900809545872900120))) (node (node (node (lf 92919001391241) (lf 1144021519011135528) (lf 92919001391241) (lf 92919001391241)) (node (lf 16443154597) (lf 8781343808202534502408) (lf 16443154597) (lf 16443154597)) (node (lf 138003407855771) (lf 134153572876356) (lf 138003407855771) (lf 138003407855771)) (lf 3440925)) (node (node (lf 14228553880) (lf 1116992774085738550) (lf 14228553880) (lf 14228553880)) (node (lf 12685107357) (lf 130851279847436) (lf 12685107357) (lf 12685107357)) (lf 139104396091627) (lf 3293515)) (node (node (lf 10551816850933027127318) (lf 1080983770423492698) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 963883583378350274) (lf 90170288537626) (lf 963883583378350274) (lf 963883583378350274)) (lf 69827109511255) (lf 3277179)) (node (node (lf 1044936280432255112) (lf 1044909887320236040) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 5436416017) (lf 882795691481907236) (lf 5436416017) (lf 5436416017)) (lf 69827243729007) (lf 878301993364799516))) (node (node (node (lf 1155085) (lf 1116987276527599660) (lf 1155085) (lf 1155085)) (node (lf 104465954168982) (lf 1071931485487153160) (lf 104465954168982) (lf 104465954168982)) (node (lf 1761487) (lf 129757942218856) (lf 1761487) (lf 1761487)) (lf 3260711)) (node (node (lf 100066162573463) (lf 918844288233209928) (lf 100066162573463) (lf 100066162573463)) (node (lf 8523341879) (lf 9076491721079005593622) (lf 8523341879) (lf 8523341879)) (lf 1648379043718479918) (lf 3473751)) (node (node (lf 303139) (lf 7822104113566684741648) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 107762474844186) (lf 110514274869385) (lf 110514274869385)) (lf 66528440393833) (lf 878285499884830736)) (node (node (lf 1062952877763625100) (lf 311329) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 51132995625029) (lf 9224416962136467374116) (lf 51132995625029) (lf 51132995625029)) (lf 1056895) (lf 1144003926019784732))) (node (node (node (lf 774704907479523466) (lf 1116988376039227438) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416622761) (lf 1107960283043086344) (lf 12416622761) (lf 12416622761)) (node (lf 1990819) (lf 945863679390810162) (lf 1990819) (lf 1990819)) (lf 3326259)) (node (node (lf 50031738724379) (lf 981896879892283468) (lf 50031738724379) (lf 50031738724379)) (node (lf 466993) (lf 1125982378402299926) (lf 466993) (lf 466993)) (lf 132507057856689) (lf 3309923)) (node (node (lf 98967590576290) (lf 8043492068447412797464) (lf 98967590576290) (lf 98967590576290)) (node (lf 1679437) (lf 1125984577425653786) (lf 1679437) (lf 1679437)) (lf 69827377979451) (lf 981874338628845584)) (node (node (lf 7583703081) (lf 16509747233) (lf 7583703081) (lf 7583703081)) (node (lf 14430134471) (lf 127550328553510) (lf 14430134471) (lf 14430134471)) (lf 3449251) (lf 963859941058854942)))) (node (node (node (node (lf 4630618117) (lf 918841537642201128) (lf 4630618117) (lf 4630618117)) (node (lf 33538661834789) (lf 8781325793804024987656) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 14093533234) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 82209907429036952849055752) (lf 900819991971561526) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548349) (lf 9395552268) (lf 1548349) (lf 1548349)) (node (lf 16846266603) (lf 9224471024023693590598) (lf 16846266603) (lf 16846266603)) (lf 3342661)) (node (node (lf 1286173) (lf 1135023667417153620) (lf 1286173) (lf 1286173)) (node (lf 1459212463588810756) (lf 8560181045397803286550) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1675407238955171892) (lf 3342709)) (node (node (lf 89464347826477860678565896) (lf 7822338313941447966760) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1504262754050629702) (lf 90163309232164) (lf 1504262754050629702) (lf 1504262754050629702)) (lf 114852675792889672121417788) (lf 981874339165716504))) (node (node (node (lf 92369178460297) (lf 837764099630121004) (lf 92369178460297) (lf 92369178460297)) (node (lf 31339772698647) (lf 90169080578056) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369947) (lf 127556637229126) (lf 8389369947) (lf 8389369947)) (lf 3440927)) (node (node (lf 47830836387863) (lf 900827140340645946) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091061) (lf 882782497342373900) (lf 16980091061) (lf 16980091061)) (lf 132507057627309) (lf 3359055)) (node (node (lf 10671579287) (lf 1144034163059310682) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 7748371185964799000602) (lf 1646665) (lf 1646665)) (lf 1684415537923154006) (lf 3416479)) (node (node (lf 90673421238059478307602444) (lf 10335035418) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1522266157846528083) (lf 1062939679261081636) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 14093889002893577404478) (lf 918823944650850332))) (node (node (node (lf 42334217805837) (lf 810743601377476654) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515577) (lf 107761266884616) (lf 1515577) (lf 1515577)) (node (lf 1695903) (lf 137454523727976) (lf 1695903) (lf 1695903)) (lf 3457321)) (node (node (lf 117659959279767) (lf 963880282359513160) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819325111) (lf 738672805616582678) (lf 12819325111) (lf 12819325111)) (lf 1144046262788374702) (lf 3318163)) (node (node (lf 1351717) (lf 7379400270195359711248) (lf 1351717) (lf 1351717)) (node (lf 110514207752328) (lf 129752707727386) (lf 110514207752328) (lf 110514207752328)) (lf 113643749955257345633878072) (lf 878288798419763216)) (node (node (lf 1360147564766560303) (lf 1056818) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 14295916741) (lf 13153894438) (lf 14295916741) (lf 14295916741)) (lf 3162371) (lf 810737553727979550))) (node (node (node (lf 10671497355) (lf 837768497676632116) (lf 10671497355) (lf 10671497355)) (node (lf 16711622825) (lf 9076842994153359736840) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642281) (lf 1044943972181000242) (lf 66528037642281) (lf 66528037642281)) (lf 3359035)) (node (node (lf 10404368998033204142090) (lf 1135019269370642508) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564857) (lf 115458787917846) (lf 1564857) (lf 1564857)) (lf 132506990739632) (lf 3309929)) (node (node (lf 1324087979945549858) (lf 7896017195049270280216) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 7315497029) (lf 9002893898167406329882) (lf 7315497029) (lf 7315497029)) (lf 1702428837122097210) (lf 734172511369134104)) (node (node (lf 11879702673) (lf 1062957271447273505) (lf 11879702673) (lf 11879702673)) (node (lf 118211661586583) (lf 1044942872669356070) (lf 118211661586583) (lf 118211661586583)) (lf 3178761) (lf 1080953531370700830)))) (node (node (node (node (lf 40133852274697) (lf 954870334661230632) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363464596172608782372) (lf 6051225685288554807304) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8255135827) (lf 16375513138) (lf 8255135827) (lf 8255135827)) (lf 3473689)) (node (node (lf 97316510998665) (lf 927841589735833654) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107771) (lf 1071933684510408716) (lf 8389107771) (lf 8389107771)) (lf 68727060930637) (lf 3260743)) (node (node (lf 10478164998020239958028) (lf 1080981569252753494) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 112163609419970) (lf 9224263832052555104278) (lf 112163609419970) (lf 112163609419970)) (lf 136905641074869) (lf 3342711)) (node (node (lf 128105521160357) (lf 7896026217641687826484) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465229) (lf 107763145932836) (lf 5436465229) (lf 5436465229)) (lf 139105067180221) (lf 1134996726496591896))) (node (node (node (lf 900812294652559497) (lf 918841537910636588) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65424633258023) (lf 8560027915313891016712) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820701) (lf 135253218738246) (lf 6241820701) (lf 6241820701)) (lf 3178789)) (node (node (lf 1252047977422454807) (lf 963872585778118714) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 9298010295745849426076) (lf 693636808537489430) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1080994218401956012) (lf 3227987)) (node (node (lf 12819095703) (lf 1135039060579942512) (lf 12819095703) (lf 12819095703)) (node (lf 40136939708425) (lf 10335076378) (lf 40136939708425) (lf 40136939708425)) (lf 140204444672215) (lf 3359103)) (node (node (lf 103915460010125) (lf 1071941381091762202) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410953392339) (lf 8560172045895129923620) (lf 120410953392339) (lf 120410953392339)) (lf 140204578889919) (lf 954852741669879836))) (node (node (node (lf 86321394720907) (lf 900827139535339566) (lf 86321394720907) (lf 86321394720907)) (node (lf 8120639543) (lf 129751499767816) (lf 8120639543) (lf 8120639543)) (node (lf 761889) (lf 137454792163436) (lf 761889) (lf 761889)) (lf 3440941)) (node (node (lf 84628054252200188107210760) (lf 1117002669690388552) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 10066640918) (lf 12819292335) (lf 12819292335)) (lf 62129856946281) (lf 3473761)) (node (node (lf 29140078338053) (lf 7379400274593406222360) (lf 29140078338053) (lf 29140078338053)) (node (lf 6107553869) (lf 137449289236506) (lf 6107553869) (lf 6107553869)) (lf 136905641238713) (lf 837759150552727568)) (node (node (lf 1450033) (lf 13288611910) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 15838576678) (lf 1761367) (lf 1761367)) (lf 3227907) (lf 878304192522305566))) (node (node (node (lf 13892968593) (lf 918841538447507508) (lf 13892968593) (lf 13892968593)) (node (lf 67624059232307) (lf 7231799293808627335180) (lf 67624059232307) (lf 67624059232307)) (node (lf 1621361844068098088) (lf 1108000964973576242) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3375425)) (node (node (lf 102815008792731) (lf 981897979403911246) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515697) (lf 134150485868566) (lf 1515697) (lf 1515697)) (lf 16846348531) (lf 3342701)) (node (node (lf 31338833174565) (lf 6641539521041959993372) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625468997) (lf 9002902905366661087258) (lf 59929625468997) (lf 59929625468997)) (lf 139105067163867) (lf 756694357796782104)) (node (node (lf 16174686381) (lf 76974940848136) (lf 16174686381) (lf 16174686381)) (node (lf 16577650839) (lf 1107994367903711270) (lf 16577650839) (lf 16577650839)) (lf 3293449) (lf 1144003926154002462))))) (node (node (node (node (node (lf 1335435) (lf 819747502097350696) (lf 1335435) (lf 1335435)) (node (lf 11289668611578937106466) (lf 675614713446580232) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 8120901719) (lf 1071984262045827110) (lf 8120901719) (lf 8120901719)) (lf 3375377)) (node (node (lf 113261375897744) (lf 981883685752750132) (lf 113261375897744) (lf 113261375897744)) (node (lf 11585104751533025091610) (lf 8559982881516640485388) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 132506789159081) (lf 8707755023276515573828) (lf 132506789159081) (lf 132506789159081)) (lf 3522881)) (node (node (lf 102815008776331) (lf 1144027565989544014) (lf 102815008776331) (lf 102815008776331)) (node (lf 1613893) (lf 945838390623223830) (lf 1613893) (lf 1613893)) (lf 68727597867093) (lf 3457393)) (node (node (lf 31338833174537) (lf 9298077833243826683932) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758922892) (lf 8707908122574102265882) (lf 13758922892) (lf 13758922892)) (lf 9372081034554964132026) (lf 819744752580083736))) (node (node (node (lf 9740205152083120300036) (lf 1116985077504344104) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16443187381) (lf 7748326140072920563720) (lf 16443187381) (lf 16443187381)) (node (lf 16846119123) (lf 127556503011396) (lf 16846119123) (lf 16846119123)) (lf 3293467)) (node (node (lf 14295670941) (lf 981884785264377910) (lf 14295670941) (lf 14295670941)) (node (lf 8389107741) (lf 115458116829196) (lf 8389107741) (lf 8389107741)) (lf 1639378441600868396) (lf 3195211)) (node (node (lf 103364630364300) (lf 1144031964036055126) (lf 103364630364300) (lf 103364630364300)) (node (lf 179225630408775) (lf 9076870023447705403414) (lf 179225630408775) (lf 179225630408775)) (lf 1135041812513849524) (lf 3187075)) (node (node (lf 1044936280432255140) (lf 738665108095639560) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7583965261) (lf 134151425392676) (lf 7583965261) (lf 7583965261)) (lf 139105000063164) (lf 783715955829489692))) (node (node (node (lf 1155211) (lf 981879287706239020) (lf 1155211) (lf 1155211)) (node (lf 93696104730989123407855638) (lf 891787497707978760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794255) (lf 134154512400466) (lf 1794255) (lf 1794255)) (lf 3326245)) (node (node (lf 118208171548823) (lf 1135009371618508858) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341883) (lf 8559982887014198624278) (lf 8523341883) (lf 8523341883)) (lf 69826572574767) (lf 3424597)) (node (node (lf 270361) (lf 5756068777307456864272) (lf 270361) (lf 270361)) (node (lf 57729259970569) (lf 1107970178647638042) (lf 57729259970569) (lf 57729259970569)) (lf 1117028513516011702) (lf 3506559)) (node (node (lf 1062952877965025444) (lf 11006910500) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1744981) (lf 8560235096289913225252) (lf 1744981) (lf 1744981)) (lf 140204310388927) (lf 1080971123422527516))) (node (node (node (lf 112710479126669) (lf 981880387217866798) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639145) (lf 882780298319118344) (lf 12416639145) (lf 12416639145)) (node (lf 1925315) (lf 137455329034356) (lf 1925315) (lf 1925315)) (lf 3227955)) (node (node (lf 1269787) (lf 954875282128011340) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 1071939182068547606) (lf 17114325151) (lf 17114325151)) (lf 132507192107241) (lf 3195235)) (node (node (lf 810742502202319010) (lf 6346391613663047041048) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 181424653697034) (lf 1062934181702942746) (lf 181424653697034) (lf 181424653697034)) (lf 136905574121656) (lf 954852740864573456)) (node (node (lf 3288702993) (lf 15972810785) (lf 3288702993) (lf 3288702993)) (node (lf 12618104419557713788998) (lf 107756703334438) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3326211) (lf 927831144039825438)))) (node (node (node (node (lf 2483101701) (lf 900812295390167080) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 7305586267904576503816) (lf 1482805) (lf 1482805)) (node (lf 8120901705) (lf 1126035154961088550) (lf 8120901705) (lf 8120901705)) (lf 3162391)) (node (node (lf 10035389081661512712200) (lf 1144013272338382900) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 137451705696443) (lf 90169349013516) (lf 137451705696443) (lf 137451705696443)) (node (lf 131957033337000) (lf 9224317901636362715206) (lf 131957033337000) (lf 131957033337000)) (lf 3227973)) (node (node (lf 981886983952629915) (lf 981901280086278228) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 46734412128261) (lf 7305793441184017317910) (lf 46734412128261) (lf 46734412128261)) (lf 1675407239156768852) (lf 3178869)) (node (node (lf 57727649128457) (lf 7379517371482252951582) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 9224443978236673507354) (lf 1695823) (lf 1695823)) (lf 68727732084845) (lf 918823944382414872))) (node (node (node (lf 110511187435657) (lf 783720904101576748) (lf 110511187435657) (lf 110511187435657)) (node (lf 1098981675520925860) (lf 9002704737087451774984) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 137453652033690) (lf 135253084520516) (lf 137453652033690) (lf 137453652033690)) (lf 3490077)) (node (node (lf 14228553884) (lf 1135007172595253302) (lf 14228553884) (lf 14228553884)) (node (lf 16980091067) (lf 134149814779916) (lf 16980091067) (lf 16980091067)) (lf 139104127639757) (lf 3342667)) (node (node (lf 1288063580436160538) (lf 1117012565295038554) (lf 1288063580436160538) (lf 1288063580436160538)) (node (lf 113263121064130) (lf 738675004639838234) (lf 113263121064130) (lf 113263121064130)) (lf 69827109511223) (lf 3309947)) (node (node (lf 1417261) (lf 9395511308) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 891802890870865956) (lf 7583965201) (lf 7583965201)) (lf 14093889002893577470062) (lf 837759151358033948))) (node (node (node (lf 24740152582155) (lf 1135001675037114412) (lf 24740152582155) (lf 24740152582155)) (node (lf 135252682408119) (lf 1098953083654029320) (lf 135252682408119) (lf 135252682408119)) (node (lf 2089175) (lf 130857453863016) (lf 2089175) (lf 2089175)) (lf 3309863)) (node (node (lf 117658348617879) (lf 927851485340483656) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228243487) (lf 9224065673668950442006) (lf 4228243487) (lf 4228243487)) (lf 140203907735727) (lf 3391835)) (node (node (lf 319523) (lf 8043465042451602014224) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 108861986488346) (lf 128106595147913) (lf 128106595147913)) (lf 113643749955258445950943288) (lf 734172510832263184)) (node (node (lf 1433647) (lf 1056806) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 9076870031144286797860) (lf 64327135158341) (lf 64327135158341)) (lf 1056893) (lf 756694358199435294))) (node (node (node (lf 918820095555379338) (lf 1135002774548742190) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416622745) (lf 8560172030501967134728) (lf 12416622745) (lf 12416622745)) (node (lf 133056612024482) (lf 1044942872669356082) (lf 133056612024482) (lf 133056612024482)) (lf 3391797)) (node (node (lf 32437673615371) (lf 981896882039767116) (lf 32437673615371) (lf 32437673615371)) (node (lf 401441) (lf 10066739222) (lf 401441) (lf 401441)) (lf 132507124990184) (lf 3342691)) (node (node (lf 30239724216359) (lf 9150296712871999160344) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436448837) (lf 7305793443383040573466) (lf 5436448837) (lf 5436448837)) (lf 68727731871803) (lf 981891930814890000)) (node (node (lf 7583703057) (lf 16778215457) (lf 7583703057) (lf 7583703057)) (node (lf 16577650899) (lf 130849266090022) (lf 16577650899) (lf 16577650899)) (lf 3482023) (lf 963877533244899358)))) (node (node (node (node (lf 4630814725) (lf 927833893154439208) (lf 4630814725) (lf 4630814725)) (node (lf 64325524299827) (lf 9002686722688942260232) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241869907) (lf 15570108466) (lf 6241869907) (lf 6241869907)) (lf 3375385)) (node (node (lf 9731940489) (lf 900827140072210486) (lf 9731940489) (lf 9731940489)) (node (lf 4094124085) (lf 76969169698828) (lf 4094124085) (lf 4094124085)) (node (lf 16846282987) (lf 9076861061328427384936) (lf 16846282987) (lf 16846282987)) (lf 3162439)) (node (node (lf 10478020867438799962124) (lf 1144030864524427348) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1459212463857246212) (lf 8707754997987748134934) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 139104933028083) (lf 3211639)) (node (node (lf 97318121808009) (lf 8043699242826365239336) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695943) (lf 882795691481808932) (lf 1695943) (lf 1695943)) (lf 114852675792886373586534460) (lf 981891931351760920))) (node (node (node (lf 109961364504713) (lf 900814494413422636) (lf 109961364504713) (lf 109961364504713)) (node (lf 65424767508519) (lf 738665109035188232) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241869853) (lf 129755660517446) (lf 6241869853) (lf 6241869853)) (lf 3473695)) (node (node (lf 47832447000599) (lf 918836589504331834) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 8707908114877520871436) (lf 12684992669) (lf 12684992669)) (lf 139104127393965) (lf 3457359)) (node (node (lf 12819095707) (lf 1144034165206794330) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 8560027925209495666714) (lf 44535120453701) (lf 44535120453701)) (lf 1684415537923153974) (lf 3441021)) (node (node (lf 97318390243469) (lf 10335821850) (lf 97318390243469) (lf 97318390243469)) (node (lf 185823237144659) (lf 1071946878650040356) (lf 185823237144659) (lf 185823237144659)) (lf 14093889002893308969022) (lf 918841536836894748))) (node (node (node (lf 81000833945388945089052676) (lf 819750800632234030) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825655861) (lf 108860778528776) (lf 3825655861) (lf 3825655861)) (node (lf 2089119) (lf 130857722298476) (lf 2089119) (lf 2089119)) (lf 3522857)) (node (node (lf 1253401) (lf 963880284506996808) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 7305649325995941199894) (lf 12819325103) (lf 12819325103)) (lf 1080995317913600174) (lf 3375457)) (node (node (lf 29140078370853) (lf 7600761199080276983824) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044945627757707400) (lf 130852219371546) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905775554793) (lf 756694357259911184)) (node (node (lf 16040468655) (lf 13153894433) (lf 16040468655) (lf 16040468655)) (node (lf 16443416787) (lf 13288128550) (lf 16443416787) (lf 16443416787)) (lf 3187075) (lf 878300893987373086))) (node (node (node (lf 13892722827) (lf 900818892459933748) (lf 13892722827) (lf 13892722827)) (node (lf 16711622809) (lf 5682272791614206427148) (lf 16711622809) (lf 16711622809)) (node (lf 62129453998121) (lf 1107994367903711282) (lf 62129453998121) (lf 62129453998121)) (lf 3391803)) (node (node (lf 10404369013426366930954) (lf 1144026466477916236) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564849) (lf 127553416003606) (lf 1564849) (lf 1564849)) (lf 16577896691) (lf 3342697)) (node (node (lf 1324087980348203042) (lf 9150404799263056248856) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5167947789) (lf 9224254827052323602458) (lf 5167947789) (lf 5167947789)) (lf 1702429936633724986) (lf 878287699444989976)) (node (node (lf 16174686383) (lf 1107993268392067105) (lf 16174686383) (lf 16174686383)) (node (lf 135804116164759) (lf 1071964470836232230) (lf 135804116164759) (lf 135804116164759)) (lf 3211529) (lf 1116982328389730334)))) (node (node (node (node (lf 40134926016521) (lf 963862690173468712) (lf 40134926016521) (lf 40134926016521)) (node (lf 93091568025198314593337380) (lf 84671522357256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586587) (lf 16509747250) (lf 6107586587) (lf 6107586587)) (lf 3490073)) (node (node (lf 96766755176584) (lf 927848737836482614) (lf 96766755176584) (lf 96766755176584)) (node (lf 4094074925) (lf 1107962482066243596) (lf 4094074925) (lf 4094074925)) (lf 68727060930605) (lf 3293511)) (node (node (lf 10537361549) (lf 1080981571400237142) (lf 10537361549) (lf 10537361549)) (node (lf 116561655931074) (lf 8707809041183276679190) (lf 116561655931074) (lf 116561655931074)) (lf 139104664330421) (lf 3408249)) (node (node (lf 128104447385737) (lf 7896107282434980642868) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465225) (lf 108862657576996) (lf 5436465225) (lf 5436465225)) (lf 139104664527037) (lf 1144003925751349272))) (node (node (node (lf 1138699) (lf 927836092177694764) (lf 1138699) (lf 1138699)) (node (lf 65424633258007) (lf 9076536749378697986056) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369933) (lf 137452242026566) (lf 8389369933) (lf 8389369933)) (lf 3195173)) (node (node (lf 10256777044239291973655) (lf 981886984287633466) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1564735) (lf 84672461881366) (lf 1564735) (lf 1564735)) (lf 1135037413930401964) (lf 3277139)) (node (node (lf 1302679) (lf 1144046257687216240) (lf 1302679) (lf 1302679)) (node (lf 57729796874311) (lf 891797393312628762) (lf 57729796874311) (lf 57729796874311)) (lf 140204444672183) (lf 3383707)) (node (node (lf 130304812884133) (lf 1125984577425514522) (lf 130304812884133) (lf 130304812884133)) (node (lf 981902380739748034) (lf 8560181053094384680996) (lf 981902380739748034) (lf 981902380739748034)) (lf 17114816751) (lf 963859940924637212))) (node (node (node (lf 95118293049483) (lf 918841538044854318) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825639465) (lf 130851011411976) (lf 3825639465) (lf 3825639465)) (node (lf 663585) (lf 134156391448686) (lf 663585) (lf 663585)) (lf 3457325)) (node (node (lf 10330573028833030774792) (lf 1135017068199903304) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292319) (lf 82466727837718) (lf 12819292319) (lf 12819292319)) (lf 62129722695729) (lf 3490145)) (node (node (lf 10773096719422698307588) (lf 7600761203478323494936) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5302231051) (lf 882790193923768346) (lf 5302231051) (lf 5302231051)) (lf 136905708437736) (lf 900809545336029200)) (node (node (lf 3288719405) (lf 14093533217) (lf 3288719405) (lf 3288719405)) (node (lf 65426781003847) (lf 15972810790) (lf 65426781003847) (lf 65426781003847)) (lf 3252619) (lf 900809546275553310))) (node (node (node (lf 13892968607) (lf 927840490224205876) (lf 13892968607) (lf 13892968607)) (node (lf 34638576115739) (lf 8707538819708075819020) (lf 34638576115739) (lf 34638576115739)) (node (lf 1621357445551554600) (lf 1126015363751493682) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3408193)) (node (node (lf 120407194837147) (lf 1080977171206242382) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466222612656) (lf 135249997512726) (lf 104466222612656) (lf 104466222612656)) (lf 16577880275) (lf 3244399)) (node (node (lf 22542605918217) (lf 6862900449926877265948) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 9224263834251578359834) (lf 59928551661581) (lf 59928551661581)) (lf 139105067032763) (lf 878294296514854936)) (node (node (lf 11879653521) (lf 630578717978099720) (lf 11879653521) (lf 11879653521)) (node (lf 135804116066455) (lf 1044950569250865190) (lf 135804116066455) (lf 135804116066455)) (lf 3326217) (lf 774711505823563816))))))
set_option maxRecDepth 524288 in
private def p28223 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34761368d1c863b0c0418e43c1860a0f021dfc305077d32662e98c9886370c0418d433186060cc2197c303065d0f0e18283c2878b0c141e2416982a605a20b3c15302cd05b60a9816c8dc70c046bc46df856e1b7a329c7230ca51a1e17884610dc61a1a6e2c11f022119f633e82f09b8704cc0414dc187320cca6dfc047012e01c26dec1331ad9334e0a78cd28ddf012c3774db587be36d26ddc0451b730dd465a4db7829e1a8a66cc15119b136d620e8cec9b67329433246cd8a9a14e235bc6b70e121b32671c32b0e5b14e434e871b8e021c6a37fc14d19c51a6e380872c841b054410646998e521a6419345ed829a17b2266c32b099a1bfc34d4db199ea32726d7ccf119391bfe38c86fe997b054465e4cf3829e33ca0bbc1770bc700142f1864e9afb05446be4dad88c600142f186ec9b5704cc06a4da98656001434c87290bb1369e018808299f7192c0ba46ef82660222344c6ef08c518860a78cfa8693037c1a486890c41369607180ac9b470aec2d344e38ba6138a6d0c51f0b49117622e80b51b3604b431886169b3f124c26c4d9d86120e941c0460b88c2182c09846d381e215bc1028b6c8c7704b421286d30c750c8625b83209b37102405a80da9b33173c21d850d0b2d365e27d830507ae0f0a6cac09b032e00e2351c65102e91a2634486a29b270c64056460d8e161b843064d9183de0ebc0484d6f888635bc6c685969b1f110c15385970232363639d862f8dc218ba6c5c4f708dd17ce2f9863a823b051408e4d8984c2051420980da8cab1c2432a4d8783d635da30dc7230c351a0634082f09ac335841784d77828e35da39fc61b0e461822339c73f0ce518ae0a280eb0c56046a6c2c2630aa2037c392861f8dc2187a6c1c1530015360624984d29adf0a9c08e460b8c621b5a2f7c5ef0c151b4e2f986d28e071c0c318c73f0c611b1e6b786c69aff199438bc7290e2d35f61418cbc8bc317840024209829e08226bdc0e101a11c7e180871e82d7054c0b5471f87b20c82337c509054608842aa866f0e6a1c7a6bcc351063917b618b8d7102c102560a481ef075e025420982630bd9329e65384628dcb1b942314ca388c6328c1b347078bde1c1a32bc5f30cad35de04a85ed8c1217b430d80de80c7018c0054d7599621a5a6b9c1ef075e1392399c7350e6535c632286938daa1a4a6b7c7230e6d1a2e231868b0e4e1b926b6c04b02251afe00286bf0e0217826b5c0271ad319242fac7270be933ce32581768ca3194467983289acf012c00541038206049a6b2c4850acd358e20385d104ba0b2429882f10aa6358636c868086670c0c19941018202002a6aec4611aba16ca6afc4610b6e357639e86d69ab70b5c17f45eb8bd619bc1114d59855a355e16a82fe9aab0d6c1ec80ac9aa713e42374d2183e234826a8c31906a9353e024800a9a9b0aa417f4d4b86320e1a33fc67f05e13526114819905fd351e0de82fe9a8b0aa4147431f86020c7a69dcd3b05e1350e07d800a9a83054c0d24d3f86020c8266ac04900d91c8627e85428dc717cc371461199aa184236cc5ed0e4118ae230862b0e6a1b6232dc7350cb50876160821c8dbf01ac09346c58e6a1b122f8c5f10dbe118269ec2570a660bc42db8d3b8cfa1cf639f873c9a671ca43084bc9883e2f2210ec29704ae08141788d33043934e639a866e9a6f088c69ac2f11a6719bc39a867e9a630f4436285eb1a5f1b642304d2d850625aa311c7190c4534ae1418c109a53125425f4d278912159a692c9710a1225ba691c4950979348615882fe8ce31c8c3384d1f89fa11ba68ec1651a370ac41174d19856207e417f4d1786320d6a68ac49508dd344e16a828c9a230c0c0054d0f81ca02a2686c27301c9342e180800a9a130c042374d078d521af2680c2a71a0119d639f86749a0b125c2374d038b721522196c303065916de2e685b69a03173c22182f1023a19fc67fc7350c551cae2e984e305e21c1c38486828d931c6439546c18e7e1b2235ac73f0d69179636085150bca1c4a37cc7270df133f6116816c99f7192c0b946e78dce118a67cc64d0c271c043094cf199e20c9a34fc6d50d3d17762ee800499ef00142f1c5e50bc517a62f4865099eb19441958cf38bd21a822edc5db0d320caa678c69f0daa193a677c3df19db0cac675c3bb19d31a6439486ba8d531c643544ce7862e175e34585d70bab17540024ce58d161c9c3314ce3802e058a665c14f1995191e2f4864699c332c435c4cad800a32b40b14cdf847a0f7c66c4cdd8daa1b02375c46307721bac66dc7010d7d192e231864b0e521b9a66cc3bb041a335e36086d50cd53356394866499a706040ba4cd1829e08f465ec463197a0832667c0451969333664f86648413082433285db0c9605d2665c23d041933263758462998f198c31ec7270c7933166608cc3997a118a660c219041518063938600997f0f540574ca399461aa265ec6eb0cd31c043344cbb86d2001435487190bb932de1828cb69973025c0238084996f0f5419045df8bbe0daa356c6d50d5932d61b485df8bbe1aa2659cca50d4d32c6393868a995f0014656c63d0e4e1752655c46908ce32a6023800a994f1b9c652c7290d31177e2ef86e98dd2118a651c7190dd1328604b8388993f1ca43254c9d829e05da103c151040d326e0a8820899330eac0f6847709c5) (q (ReplayFast.packedGroup 6 0x1bdc0ba4125824a02a2790c3ff06653c7e1c1831c9e3b139c26b4f1b815e02ac149c26f01c90a4614882f3052522ee3de890d01da22ea78cc6930e253c5e28a83b919ba1c4a78ac66d041535c66b881609e270e3c1934f1182f205aa6aec2d31ab93c3e16985b49e1b0b4c3434f019e020c5a785c6e70dba389a784c73d0b693c1e082828c9e0b025c01b4f038e7618bc08c4f01829a1a2a67dc14f19f53bfe0c581728d47053c1f282450d453bf611d8c9a9df7012c6e14ef987b602b277bc41f07713bd6022836a9de7005c1894ef1879e0c52777ccc91ddb19a464d4dc580923712775c20f1dd3047c05746ff8c7a1bfa773c11f02193b961eb83c09dc70f6418f4dcd847e3732770c03f001538ce71984aa9dbf0c0c2374edd802e0c5a76dc18102e53b6667083b68def17a437b4e7982f239e276bc49308dd3b560a680171d9537ce6f9832a9da7153429a4ed1862635c40b14ecf82f206bc75e4ecd8d3615da765c68b06293b2643884c510d53b1e0a9846e8cdf09843374ec58e6634ba761c41d07753b060a786e89d7f0394056453987ba14e275ec01702bd3aee31f8c9f02e93ae636e84808bc7178c0ba469986ce1a643534eb78e0e1d12714c3dd1c513ad66ba83269d6709ac2b24eb1824e0acc0564eaf856e072a756c4dd1c6612a2755c501085a0f0a754c2dd1d4f09a41274ea58112020c0fa809e9d47152c29c4ea18606360a74fc39306cd36ce6d98c9a9c5f08c47174e9d86ea0c5c1b48e9b878e10541e14e99847a05d274bc2d905193a5612281749d270f74748c3c707813a3e2168e309d1b08fc1064e8b860a353a744c3051acd3a1e2f0862501e93a1672385829d070d142404e818a9a120267ec15319f939fe1e785149cfb08f464d4e7b8a9a144273cc20f02d539de11e8e7382ea05e47394e75833e05aa739ce2f02d539c607080ac9cdf136c23f4e6d82f208c40ba4e6b81c200da734c3df0651399e69d85b49ccb0d1c6f14e638d520da2730c22502d5397e08a80589cbb0f1c20a83b89cb70edc19a8e5987ba0cc272bc3dd0655395619a831e9ca700445194e4f87ea393a728c375062d393e2138e309c9b17742eb86a91b353396672820a995f32bc0af4e4b8b12392622485829c8f0ad42d44e4584d6158a721ce4300dd094e28083c084a3094c17a82509c870adc0e34e4187ba0ca271fc42707da38c271ec18b02e938ee28083d5084e0f0a6cdc3351b3538e611e8a0a9c6f0f5418f4e35891e122c13a85629c671be437243d387a60f02718c5010789026604c806c8baf175c1894e2f841e326a716c36b1c57341c1dc4e298d3e0ca26e7c4971b9d389e26e847e9baf107c6eb4e258ac61232711c23f1c1538861a8831e9c3f0f1c1dc458786960cba2c2c58708ca16126ecc17f1bb138766538e1b87260caa70cc2451939385e31c82f0996732cc1b546798c7219e270ac34b0661384e65383289c230dd46514e0f882a0eea706c017001e2912705c219193538261278e0784d2033a702c3351c070f1c18f4e018a7211e40ba4dff86760ca26e3c5390a6a17341668dc70b6937f604b80389bf7038401d4df98a9a144a6c7cd8f08c537de18e8d3f066a0f1c6fac3291be733a41db4df18c2617826f7c01119ed37b667b8deb8cd6326a6f4c1330101379e1448de68b3713e424b858b0b1217042cd82fe9bcf0a2c17f4de5845205b26f1c37500220c4a6f0c20f0415377e19a83289bbb0cf41944d9b9b360cba6edc18d1bb3003c0af4dd786d6341c3934dd5876e374e66b8c9a86370db41e3831a998f331c0b14dd18092342a6e7c3011aa537363738dcb8e2e14e26e4c0e10155371e2f88746894b163426d84a48cc319842f34dc5823e01ca6cec30302a6353a6cdc38f06cd363e66e83b69b0b341c1b44d6f8a1a082a69ec1531aa534660248dc49a030c0c6a74cdf86f20d9a39ac66d0d5d1ca62d585348e4f107c1dd47238e0e118238cc53b077616ac20a858a8e230b3469e434988220d2231dc1430c751c3e0a28d6e8cdf173c337462b8ba2361221bc4370c551c260a78cde8e0305146c746fb828a3402190c30106411bce0a38d9a8dc310e46ce46d584da346233dc267049915562e885548aa717442a9454f8ba2153a08dc145023504660a28118822f051408b45b38b9a16ca2dac5cd0b6916be2e685ae8b6317342d8408d82920232047c149011d15462e8855082bf05340af4163829a058a0b0c14d02c102460a4809089cb174c27240df828e037a06dc14701b503660a380d881bb051c06e45938b9e164a2cbc5cf0b2d16462e785908b2b173c2ca44e18ba6138231cc6e10c71001633d80048cdb19ec33646158cf618522ffc67b0bfd189e36a86268c0b1b5430245fd8daa17f2359c7090d65198638486608cbf1c2432f46cb8e461b2a367c7350d9d1ac639a86b08cef1cd433b46f18e021c42312c7010c491bb638c86fa8c071c6430146dd8e521bca2fbc7290bed1b6e393870e8daf1c9c37844638dda118a230c6dd08c11a1636d84608d071b5c23042f18d0a0bc22f3c68305e100162f380048bb317640024d99860232a2095c143025504b60a1812c825f050c09740938292024a660c1511981082e0a8820a82eb053c0ba4171829e05c20b9c14f02e504c60a181309b230a8c6cc4d79829236426b9c5d31ae5) (ReplayFast.packedGroup 6 0x41d61418c3ea03b011480e4d8586ea3612657c181195d41ce1f08dad08c61a7c66e8e6320e30d8c1dd506f96022bec6818afea0db0f545ec506b879e363a544ca891b7e28aa834c33b20613616022841f1b0a0f3c77b4fcf8d5e3a7a789cf1319711cb63968fce9caf0e3c72b5067866a00ea832c5b90b15418e1e78f76a0c3010400246bf82a21afa674d03119d23dda82fca8f002a2e7264ccc990326195c3864f4b879e3d2a82ec04119ed416e5ee81b11529333677e8ccd20a1416613c8cbca0af1a2c7b44ebb82fe3aec0b04eb5867a3ad282ac54b090141460c090509edf025c036419b83363dba829c1791d31414611d81749db33b6476e504f817a030c12d80dea09b08f46db4ceb87c233ac818504b8302389a7fbc3cf04323fda75aceb51ea541260088a34a08f0cec51e504584da069a821cbb303162e527fdc18d1ff53d5e7ab8326a083118c37486e50d261bb431e8ef3095211dc75e503f879e2e7281ec2831fc540ee3368730a067376c8198ef2a02b0f8480a5039867a0c9a7f2c41f008a3f9281bc33b1d6a3f5281ac1f505fd398e1f0832a8bb70f842ed8f768d7f1afc7bb468f9cc61a3a819c4a108fd40c61f08328a05f047c0554f199e32144a816c1fd040601c2815c22f056602aa814c11501ed409e2fe8644a04b0aa4117501f802e407a78bc41d1e2d3c360a18f0c8c83058c25586ed0c81408e73e902199ae0eda7f9c6a1065126762a68dcc931b05347f9498b8b7216024b9c99d131602d44b94975a04226340598974a04302e405b89689ddb058477686428387070c0dd82fea03f18f465886db02c20c5423c8512a03b107c1b4501b829a1a2400b9012a0330f7c6c7501786ea0d9280ad0130d861c9a809c0450009404610c8e7ca01f1124269500d81ae02b2805c5f520131a5c194500781ae00a2802c3151aea0ca2801c54b1e5540061a783309977107c0228cba9fff0d841dc4efd84323bf27fece2b06d13fee0b0850b09013fe61ba8f009fef005c0a68cc90d123c0437886470a2a128c0b14ff59f621a227f9c0171b593fc61ee8d029d970cec7654fef883a1baa7f6c2310a8d3fae1ee82310a96151a7f4c2310b5615227f3c38f039e13627f2c6bf07713c362e68f0c9f6f051c7db4f8b80223e2a777c1511ddd37360a88dcc8e23173438847238ba61c8a7f1c14d198935760a18d5c8693051c1a44f01802e3c027f0c14d19911c3e153870e8c57051c31543d389f60f4a7e8c1ef1fa13f2e0f18fca9f0b099c7c24fa782a63e9a7c7c4971a3d046e152811a8e03173c38045538826154a270c3af09c106ae2218f8e835306ac17e81a89f43125c7d04f7d88263df278ec4931e39340e27e8d029e5713f47954d6584ea359233dc2dd0cf53f7e13b85669e4f3c9c2404fdd882a0f741e24fdb80220d1c18a4fd98572169a7ebc4e709193f5619d8ef29fa70bdc17e824c9fa30ebc048860d09c13f3e1f283289f9b07040b44fcb8992138a2a9c2630aa53f261ff83309ae714042374723875e1c8c6b94fc78926362a684cccd02e9179610c85e5076d15e62bc8d089f8b0e3c2ef4fc38926139c26a44e183de13827e0c5ad0a753efe0cf81688ce7155c24542478cfa19cc1234fbd8d0a3eee36583e89f7317bc2f34fb78166096c7dace1702613a1e0a3814307c202f2709c14502863a1a4e8c62301e926b619d8e12935327444d68181135127460bf818d13a10e06009801707013ece0fd809e9f63053c0024dd7808a375a7d7c4fd092a162a7d6c49509f216642c44f3b83823e241c184bd1e7612fa7d5c34d06613d4e0088f529f530f1c0574fa7839220ea7d2c3cf1bf13d1616a816d1e8a05aa2edc5db0d753e8e27b85489f4316e42694f9f841e3e7613c820a9f370f740674f9980023d9a78bc58f1e2d33661f0823b19b13e5e19a81790921331e663820a9f2b155c2914e338b1e38ca7c9c119025a18c43144ed1802e3b427c8c2d3025d3e3e15385929f1b1b643044f8b868e153418a86f509013e260e0816c9f0f10841dd41cd869e0cba0e4c1c905f607327c2c26502d53e0e0f783af09c51cfe131841301ba1cfc0494f81859e04c21b7c36f06e61a127bfc3010b320e127bec2630aa13dee21083b89a8f06fc0dc82fe836f06dc6a34ce1876e338418a4da1856a368237ac6930de914a619085289ef301940544f7787c20eda7bac11f02153dce1ad83309ee30f1c0564f6f844a059a7b6c151029e2f4a7b5c45502193da619d83129ecf0f3c79f4f658b0a162c27c85a89ec7134c26c8f6183ee13d27afc377062538b620e8e2c9ebb17dc34683149eb705b413681689eb3089463ac19b02d531be63a833d18dd3d5e34b86d71c4d3d561ff80d09ea70cf41894f5184e202b27a7c54d1e673ccc2404f4d888e11341e24f4b86760c527a4c36b1a0e0eea7a3c38709793d161338f409e87115422b84d89e8307e415582fe9e7f0c5c67083b89e7b0f846764f3b856a12c46d08d3e9e7312ec79bc2b50b493cd626881f709e53cce34f86f49e630f54797c3c11e5b11141e14f2b8b72150a794c23101a13c9e64f8ca5065214c40ba45e3829e08ec2f14e4589a601f426a45418a823912792c4971aa536361fb84ff0781349e13a8d268237110c02a84a3023636342ca44b7857212dc2d34f238406027a37bc18b0902))) (q (q (ReplayFast.packedGroup 6 0xcfc5ed8bd302a62e4c5f08219000e11a42f68bd5063a388c227844d08a20cbc43f8bd707262f7c269808309ce3282711c5ed17aa0c7c1e3864302a62e4c5f08bd3043211b4198888517ae441468ecdf917b20f841ef8add17c6443c1188c9b0cc61b6c289854b214917b6321815317262f845e9821908da17b41988bd7220a34745ec8df9888e0f1268ec5ed06622f5c3218bd302a62e4c5f08219110a005c1f08add1af60384118803b02f23bb22f6cbd302a62e4c5f082190c863474440830707b62f4c0a98b9317c208643218d1d11020ef44438df9007605e42f6835d089a21fa6fccbd302a62e4c5f0821901c20fbc12890ab10e534765f0846d078e0f3c7978bd88c87190c5eb871586621c4e226832e8c87054c19f8bdb1bf208bc17d8b9317c22f4c10c86431a8212442a58d1d17aa0c7c1e380a507aa144c5ec87130e2a33743368f77076e326c56e83dd1e51347619f8bdb1bf2190c0a9822f05f63504248854b1726290400782b317c22f4c10c833d1a3a02ac1e38f19062937e61368271092134760a9833f17b62f8413780a5045e234417d83cf1a822f6424885631b1a0a4a321cbe10c8634745ea464382a62e4c5e98219063e0f1c05283d5006e00ec5ec81791bf20584322864319ba19a41db83dd221937e60a98b930026025c54a4d1d82a60cfc5ed8b9317c22f4c10c846d002e347413780e1014a388c31e86db02c205e4248854b0ac6144c1e78df917b1388e5e98add02a62e4c5f0846d0cc61ae48318e2317b22f8c6fcc3ef078134760a98b93002e0cfc5ed8be117a60864234803b02f234740d18161045e191415982b50d2602ac1e3831706da440c25f8bdc867f2f84236901f065e2f5c19f831f17aa0cec46883cf17b20f041ee900917a6054c5c98be10432407c1978bd7067e0c7c5ea833b10ee005c88584690c7a32c40b081631faa05e40d7836d2206441a19fd01f065e2f5c885847117a6054c5c98be104320f1c8228877220a0d0c19f8bd302a62e4c10c814b089e1144222888f0faa221c37286db0a2a37e42b584351a6d442e2388153172606a45208345031a203a882c87710fe0c94442501f82a62e4c5f08bd3043211b4226901f17aa0c7c1e391050db6144c6fc854b214a2f8a882d01f17aa0c7c226910517ae0e3c2388bd302a62e4c5f082190cc6442c1a28a41208a4434442510f88aa0352886cbd302a62e4c10c83d517b20f8464d910915b941160a980a5006e00ec0ff9044a03f11348828bd7071e2f8419d901f22171a5c1935109846235ea80fc1531726005c5e9821908da32c480f8f4b078e0f045ec510780762f7413784bf056a08ba882c44d0661378e3458de2a2070db418e837517a935c66b883129f97042c225811090df21ac417849f10dd3ede116816a9cb70f3c72d4d5d85963eda391c1490e4534de2e68d5c8e1f173c38745ed802e17b20c3c3a11f95060e0c381831a6d4406137822e818303048068c9aa1ff047c0544ecf9d9e36fa87ec0d71ee143e61818ca88007000c87c50c382da430c0b450fb802a2a9287cc04502a305446d650f785560a3287ac5990b0105de0a88176a1e7014c01350c584764312806c20f201943c669986bb077543be0a98d148007107c0014ded82a237b2876c03f1b0543ae1ee90869fd70f3c10c8513076e3fac64d4fed87ba3fb2874c44d0a913e5627b8f949a53166469450e789ce122a872c69d0d4219a4871c5e91ced3c461ef8f10a1c30bdc1464ce1802e338285ec4f921790c3e2318fff1b59000e00180010dd60c3c65a50df845a39d2788d021076e1aec3618c9f0cda3c4473e46758cea0a1a739c23b1ce53c4610782051e2140861ef9021199543760218aa4a1b7050c0a380baa1b3124410084f0a1af2ea462d8f89156143563188130a0c3005483050d3827e020a868c4f70aae1482848c6690d36082c8488574a19f067c7e650cd87c210741c98ceca177107c02286eb217632d2865c5990971432620f8ef4a18f139c247503ba07615da63ac52318ea1592862cf891f9a430e107817904114306133824ea17f13e468a50bd8b32149a7bdc0111481335e1418f7b19ae332a7e2c46319ba3f1285dc30f1b593f16393841f008a3f1285cc653032542de1418c4a9c57107c715901c9cb719b472d50b585063172859c3cf1cb542c610790550a491b0636083ea9f8b0f747e28332a15f0f3c3754a7f86ee29fa7edc6931fb542b66b08550a1572b7411f8be2a153082c64d8283160208ec5f24b47847e2d1a6b9c4971ae5429e11d823f180542962298542a0bb005482e50a3879a0f243434fc199921c6c7e050a187c64084746509b89ee426a84fc4890ac942762db8749826217ce2f98748a137155c29250998aae150a84bc42306d13f662ab816d1fb2148a788cf1102e9192e0a8864b04763bbc73c8174968f2b3411d8b46a123163484850959d461492849c283175542461078526a11f152c2914177847605da820c37f03624102846c14f19cd37b611d8deca117027417f508987f2421e1cb8332a0f70dd40a6907a9b371a4c3568d9b1de53ffe000869319ba3ffc18b5085808a2d52347c68f062d420e1fc8dc0a1030ae42c1507f879e307283ec09700dd41ee00b8e4ca0f3107c6dd4dcd8a9a0f8c6e64e5b8d861a5472d50778d26337472dce5b0629) (ReplayFast.packedGroup 6 0x187e1b283dd0296187c1dd869199ba118a30fc33f0aae2f6c1b2853d02a62e4c0c9831d17aa11a4236814b083a107c5f28b3d0b02166428c851b17ba41047748a9486cb054c5c98193063a2f5400b833f08da052c1e2833117b22f5c1b28be30aae2f6c19d88d911960d846d6436582960f7c46a88e90612363a0c9c46d03260f145ec83650d1604fc0c9846d078a2f641b2868b17a6001c23480d5019e09a412782e105aa044c2c58b3d17ca107c2f2c283117d15ce16f824e86cb11b40c983650a9208c45e984690ae641642c54573867e11b40c983650a8615642ab85490bca0f145ec815317262f9420e89330a32146c25b8887108e055c41080ad0352069c0708fd286cb17942368193078a2f641b685ab0b762f942b9841d0e5e1ab41b2838f06662f5c1c985c517bd15ce20e85728bcb2f4c236800708d216342f28279077a16245f282830ada2cf449a8457022517962c6846d03260f145ec84690c3e16242f288be8c3f163430f8be50d22163430f8be508da11a42c082db03260cfc3788cc3198b093c132826b0a45330e22b80d48de3163430f8be508da11a42dd85808d2311b4234858103260f145ec85bb0d172b745e98be304a242ac345461f88da064c1e28bd917a6001c2b482910c3e0434156828f05b60b542a480d517c642ac56e868b87c6228a30fc56905222f4c2368193078a2f6419f82d9051e0be41548527078e04d422b8add049a15248508be28c2b0a442f6c28f05b204320c9c3dd06da0cfc5e98153172611b434886f117b2064c1078ee317aa3b641e380af0a4e113c1c283870c2a3eb468c8d1d0bd918561c283870b32047c14845ed88da11a42f688be83271a4419f81931dc62f520c9c14b0d121a441b686f117b22f4c1ee815317263b641e48017139a273c00386150c8e19b40b181610416326c0f2827905320b0412c82f10bce187c32a868b03262b740018b3d022604a482780210179064e0bc81531726064c0c68dfb1481064e0c9833d07f62f5a345c14b0d160c4a378cd97067d1a461ee836d02a62e4c19a8cc3078e0c645ea8edd0d1a1a446528cdb076e2f641f686f0998711a422783dd067e2f4c23683c317b2330c2938581041e2f9420e83bb126a24cc361856d1e29330e003845107ba0db42c68cc317ca10741dd8cc10d7a2cf4364811304f215d2661c45107ba0db419f8599071233043318b3c99831c9c683901c8cc7001c773433f97a6054c5c9814b17c20cfc6624363889e160219fc33f06c611145e9815317262f8410c846d08d209e43318887198224cc2c4850717ca24bc2b68271126a14f42b14cc1856a169445dc44f0b15198e13c8363088a198c5ec846d08d2113c2f6c58b0bcb10745f243bd84f211b4234858d07790cfe1b1833f088a2f4c3318bd907ba2f840a98b9308da11a41db85e5121a1b0c2c6866d198209e41dec56f0b122f9219fc66317b20ef45ea836307ba0cfc19a815317260f1c18c83b70d761ae465285ed001e29041a686f186522f5a331c3bd17aa0d8c23683d51e590ef619f836307ba0cd45f08153172611b43318bd9077a0f1c79643bd82a62e4c5e98be1067e0cd41b183dd0cc62f6400b8219062a1a54348866d0de214546618cc106c60ef42c68bd302a62e4c5f0821908da11a413c858917ca15bc45d888699870d8c2368f2c917709e45e9846d000e11a405383bd0222162468e4663879e33821b1c33f066a054c5c98be117a608641b18bd5002e198c5ec83cf19c20c5434a86910cda336c37888bb0a25198e0a9866317260d8c5ea8017067e0cd45f08bd3043211b41e083c5078e02942138315089610a434a80cf167a19b4854466382a62e4c1b18bd5002e0cfc19a8be117a6086423688850cc60f1c18a86950d2219b466d86f10a26152c45d8bd9078a112444785430a5a2f8a45dc15317262f4c10c846d1fd6326c2988be28cc72f4c0a98b93043211b41e08881079e2f621b1c3630cc62f4c23683c117b2054c5c98be1043222ec442844708960ccc5eb83e115ba0354650c2311ddd22ee1b1866308da0f045ec8153117608bc132827104de3284068854715ba0f8c5f148bb88da001c23482b3056a0aa4224844b0b06042c217466388da0f045ec8bd302a62e4c5f08219000e11a445d8cc3110e198c11782b3056a0aa40888589117e347659e8ce985062f92331cbd308da0994138826f01a2198c4534cc38766330a45dcbd302a62e4c5f0821908da220445d822f04ca09c413780d10cc6228245dc00705660aa408888bb1679330e5e9815317262f8410c8007110a328411782b305521efc08888bd01da2cf2650cbd308da0994138826f11460344331c54721550d8e5f0814b0cc608c466183628cc70cfc331834d17ae0f1c19a8d7b15ba33a48364663867e0c645e9815317262f8410c846d000e290400785ed0cc60d8c1188ca12156152466084570b76112413c811321522cf2650c0d501a2115422580a50c8721fc443835d10f517b61e3815317262f845e98219000e11a431e86db02c614540d7858d097e2f7425181b110f62a54053807286c72f4c0a98e0b17250cfe0a98b9317c22f4c10c846d0c8621dc19f8a4106c60cc44428bd7220a0cf45ea831f078e34721b1c15317260cfc520800f17a62f8410c864302961134222887f110e0d8c6d6433f8c86)) (q (ReplayFast.packedGroup 6 0x2c44e9819b041a02bc0548279078e0f6407183b913ae093420a800305be043c4da419b846203cc4ef90db1a661aec0a38143033615041e380a3076e3ddc1ee89db1a220ccc22a87788a8303cc4ef8231139a436c6998665041a09e40588fd304a2183c36b8da5049a0b7c08989b500060a0c4eb89ef1dc63eb42cd909b0a120cd44f289e713c6412c4e2419b882a0eec1ee83e113b60406223833281e7274c08080f3138a08642c989e881e708c4079819b136214260b58179139a436c309864d02e9066e08080f313a60c1407080ad01520f5c4f48219138a054c6c18e89020e0b7c084812700ba017c01a819b032e0bfa084c2b702d9041e05480ad028e05240a18949019e01742a08b4505761422080c23113a603cc18281470292050c30889b101c21e144b4894b01f701d400540f3841e274c1828147028a050c11880f30c4e03ec053877512b218444d8800b0196041c0848e8f12b625844f78da10ade258a07dc23113a603cc3138265041e3aac05589ef056603ec30889b081f702ac75581470286363407d85730ef103ee08f8305028e050c005810101f6040c4b5896d1b2e15bc2d289708c23051c0a186108c4f083c0a3814301c218444d840f3841e274c18281450292050c11889b501e602940508627082a199c07a8041194e26bc04b874e8ccf188c3338c9a8c4f26d44e9814502860f0c1df850108a20a444f7828312fd03ce4e989b5041e0c140a38145028608c44c0877512b2329c2288c9b0cd6189c07980f50506105471889ee9303274c18280a70566344c66181270896051c0a481430ef22602661c9b5028e050c1e183bf0a02114469689ee9307005c4eb4981929225f602e800a8a1305140a18cc3014625f44c185091301330e0a381431a4a25a2653c041195226ba644c41f1c2505360a6833b194e0c9a605c04b0152301615b8b44979f09946ab4bc98b3212547248fac97831c5c64f8ca507be08f47008e6896e317f4349802921fa0c522c9c3d70b2613ec22283c08c23326c30880ba968b049c054497587be41324b9c97512e5262e4c5841f084632224c5cb77083a2dc239dc73b1676107459a473b88462f22397cc0b08462d12379c6f3180a108c5a046f3883a107c5a446f195b22f3c1f28bc08d2343c4061468b84de0332320c08108aa021230fc29704be19f22f2c0e1019d164e27d83c28a6b0b740fb82fe8a3b005c0a68eca867f139c25e84b9057216920c9c4971315052e19f8193088a052a1b2cd3f06a5052e5e9846d07822f640a58193082a111c225833317ae14745f1868b07be0d9406a451d832611245e9846d029632842a44365877608c46e941bb91e63e9c24f88f0829706ec1b28bd5041e064c20a846d0296111419f83c1085e1ba477486a9152a0ef6021837706d10cfe0c98415067e052c1e383d70dd62f621b2c1bb041e064c20a833f08da052c1ec8527015e34fc6d1836d07062a540218cb48377064c20a814b03760d945ea8d3f06da10ac6678b3c86cb0d9459e833f08da083c0dd85270b322f740c98415029636ea1b2c307067e11b410781bb0a4e16645ee85251dd20e2c1ba872e83770cfc1ec83d717aa2f640c98bd30856000c59e4193867e054c5c9846d03760d941e383bd07b20f5c5ea8bd9083a2f940c9820f0a4616647fc8bdc832711a40c983bd067e0d941eb8bd9083a2f945e9815317260f645ea8017037611b429a85230b12029c13c851d198d14d60c983bd067e0d941eb8bd9083a2f941ec8bd50a3e1664661887a8a3b054c5c9800708d206bc03984bf20b50ef60dd819311da0d94234833f08da0f645ea837706ea2a545ee83bd17ca16647d68523097e160411382db03850ef619f836507ae2f641e3814b1fdd0d960dd8193067e11b469f85210a4a2f5415a836506ee0dd454a8bdd0b320ef468c866305b20a3a1dec19308da0f0c5ec833f0376148469f8bd506ca0dd45ee859917ca10742c98bd286cb054c5c981931a7e2f5400b846d03760cfc292820f0a4216341e18bd911da107420f8be5167a16645ee8641035e06c46e28a948377064c19f8bd302a62e4c1b283350a3a34fc5ea8535041e146c0dd88ed11e63bcc1de8ce4837714d4138833f0a36064c28e8d3f17aa0d94234837706ea2a545ee84bf097206ec24184f306a6420c2b2453588da14741e18bd9032634fc5ea833f17a6149c29a837706ea2a545ee859917ca10747748593967a0a442f2453588da14741e18bd9032623b420e841f17ca1cbc59e451d83260cfc2828bd302a62e4c1e385190a3a14d447688f310f60ef421a8211042a22dc1ec83d717aa2f6476c841d083e164c59e87370e76186c31781190f6a028c07e878f0de61f8a29ac33f0a320f1c1b2833508d2064c0a98b9307b20f5c5ea8bd906ee0dd454a8bdd19c212fc25c83dd0376120c2798dc106a50d9619f83651b2e2f621b2c36507ba064c18e8bd50a9611a419f8bd308da187c5f186f1083a107c5f28b3d0d220edc1e385350b321cbc661c37517b914d629385810b12083c2d582790a6a35fc105472f867e054c5c9851b0b323ba45ee8a9503623e9a348c14b0d211bc61b283dd02a62e4c0c9831d17aa005c234833f0a0a0eec47688d90d720c241bb83750c7a243454a8bdd0a3212fc49981af02be1c3c0bc87c300ca00e43b6801f1481) (ReplayFast.packedGroup 6 0x3a1e5c2841d1721396641d8309108139363de83090f69392654181b116a938ce0198d40980b11a40a981c9097207f40e24a4b851e18124e1ca4b14ea08f453549a788e2054c02e89a91386062c4d3409383de024a02fc0e10152017c6024cf98266033a539c10d055a0a3a061c23b193a33e40614a3d94e628f410c8a6a9c6313f424b90649c47011c4fe4e1d860a140468a434f869e00e25a2c2f904da2d12709c41d0bbd375605480ab041e0f1c6ea4cf586760c42466ccf502e5232e46588cd08dd38467cc83cf1ff91a062e682cd0d01380e0348fb29c0305a418e84b5091d37c602581391d4937be18b8deb99621b92043c2dd010d378e6ab8e628baf0cec2eb4ddf86d21abc00a800499cf0f8467349d193a217726e9c38f129d36ee00a8377078e1a3a6dcc6470d11015e02b86030bb936b600286949b53327c3734cdf8086337a6d2c5f50ba9363e0bf8d6b9ad605d2672c3dd19c919463288c9c9b1b05cc64f85d89aff336c4ac4d57994a1b9a6a1c01702c1339e67383ba9a5b25446f54d2587ba377a68ec00f02fe33240b0469987261a62683c17f02e5134626881da99ef00344a84ce7800a1b0a672c0051fe5268e27e90ee9323054c744498f9322268c05a898e932302dc05989908def153437b4ce18d9a333e38d8958999325443224cc79eda36e2661cf6d1bc532ee7b69018996b3db470e4caf9eda41aa187cf6d061d32b67b69060994f3db47e04ca39eda4172647cf6d1fe932267b68fc498173db47f74b799eda42ea4f7cf6d20f1279e7b690ae93cb3db465749ad9eda41024c1cf6d20e526067b6905692ff3db4656497d9eda32ea4bdcf6d1fc925e67b6901292e33db480a496f9eda26b24b6cf6d1c6525ae7b68dac8dd73db437545df9eda177a4b4cf6d1e15259e7b68d8e92cb3db475649639eda39324b0cf6d1945256e7b68e108bb33db42ec45d59eda17522eecf6d0bb917867b685e08d133db434449599eda3322372cf6d0dc91ba67b686e888c73db423146e79eda1b9a4a8cf6d19ed00167b68004929f3db46d4494d9eda32d24a5cf6d1bdd252619e85d6832713f40c947dd821a0a322ebcf6d0bad1f6e7b68ce68f370cf434c478b84ea1e260fc81ac8ef70cec802477782d63d040b6473783fe027a35ec1650a4d189e2798fc709e9184612b82050441117e22f8c8f08462de222fc41f083a2dfa177c32507290bae22f82ef05d613142718eb70b6918163c4878b001515be16e90348ac307ec0e245418fbe1f8400541978e6e19c411141678fb61f74005414f80ce0e2207dc41f01e903ce0ab873a817f065c0b4405d817e26c4070805d01f60f1c0a381450292050c11880ad041e08b44e289d3193619ac30280f30ef21dec4a4800b0ac200fc4d7801300ae0db469f837713ad03ce11880f313be017407d83c7017e26c405689d3041e326c3358693045a271413282df02ce275c00b8eed02f200ec01a8335029e0c4c1bb89ae82cf02ac69f8147029204d475880670e9615ba07dc23101e6277c07d89d30c22271402e80bf1362038431380ad07b2275c35e866b1936193c2a089cd02ce1ddc12782f904ce2d1401d833519c204cc7cd4777938a051c0a1823105e60b7c0e2896702ae05d235ec9c501e6277c07d89ed0a8226bc009869319ba0c541db833507ba0f7c333c33113b5189e11889d301e6277c07d89ed0c2227142a089af0026083c64d866b0d2633741db83dd07be276c1988fab066a0c544eb461180ba08b407989df13a6054c07d89ed02da273478889db0606002c2a080bf13620384605456f828e05240a189490e9a353c4da844b083e253a2a0c0bf0a8226c22b0c147028a050c3bc877b12fa25620cdc2df218103ee02e80bf136203cc4ef8147029209241258f6d01c203ec4e2819b029e25342b083d91305053e04e814f04560bfa2b0c14702921d2c3a6800b1a9e00fc64489b48a8303840a38149012e011c3a5874d0015066e0708147028a05240cd822b05fe026c4a680a7128d066e07080fb138a27340a381430152059c17f82bb1f2a278c0d38181027e25920b3c0e10152051c0a4814305f62d140b381ff0e9625243a68d4282cf026c01a40fb845a33f40b580a91a8e06dc065c1f91d5d01764f480bf136203cc4ef80fb078e0f3c4eb80e1015a02ac1808265056638844f1805d13da092c11782ff032e00d40fd816880bb03840a38149028614ac2b0854d12de25443cd80cb001625e402e8103076625ea084c9d10d79041e07089b081f727a405f89b1028e050c4e980e101f6083c10c89c502121dec6c1804b020d042605f89b113d2274c07080fb041e02a410c89c51f0a0b7c0b38035032e04220b3c0a902ce042608482fe82cf07ec0ff8166829f049484540fb817e26c411889d301e6277c0708c9b0cd633741db83b907ba033c0a381450292053c3bb89470eea03ea0a7c415029e36f420f89b4829f03f41568d12817f03cc4ef8231033600fc0a780bf1be2436a05fc0bf13ae00544d780490a1326d400189d2829f053c4e640bf817e276c74383e10c261a746ef8e871a661aec7018f76817f051c0a1834d1cb202fc69986bb1c060eda0cdc231139a066c4f489d321b634cc3328c9b1dfa083c28489c4833708c486d8d330cca066c1078c9b13a5066e11880f313be436c69986bb0cca)))) (q (q (q (ReplayFast.packedGroup 6 0x3a94479422382a6088a10ecee3043918660c08a368c230604522833b148d10d651d90471471088e8228a36843b0cbc0a3904f1ea215642ae850502a609d4138826b04ee095417c82fd05ea02b405483d70a3210d41a48611112a21dc46788df0ebe173c1d181eb043a22cc146811f01fa0714066840104450876825821c8c230d2405480ad065e11b42348411209a184430c8127009a190c2c48a110eba22e41d18d869423052c4c79041030228a24c7c28314c9190e1e3846d08d21114224844b01a23ff42c18a1b143228445018cd7140d1866236846902a6047c0e28a6b08561622308c0a9065e054c146811f01fa04140e28387019a263c32184011ffa402221ac147100e200c40b880f10521d5c208839f0b9e0a8c00e80df0c32186c69c86850c2210d44058f0710412c5640b880f064a207a1a4c01b00421d7a111c32f162a088c43b91050691088e19781530446225441b88d50ebe055c05b801b1409088e208802101be186469c83492026055c14f8222869300840a98a3b148e06041a44b15865e2c52827cf510ab2157413a827104d609dc17c82fd05ea02b405483d90a320d6c1979057209d2c56401880f202a402458a505786b611b4234809f023e01941468e4b14d5413e05487870f0a1df4003832f0f1a4134102809f0c0a047c146504d976631bc8224a75852e1842535c28f14d621cc401887700424104822814b030208f453a4a6ba09a201c407880b040a29a66378a6714d20cec5354c6f98de0d141a38c6a9767054c51b8baf068a2eca826c153209a20d444988b302ae008451b8a3f947e08f4519504d82a6413480c8021040a20dc0ab9042a09b41040ab883320970814822ca43030229aa820c153146920be4008157105d407e192845ea033201c0108894a02b201c05b881ea02720fc1928844a013054c8098325102e402441f501382a6207c42290098042055c502498f88023ff458a898e9ffb3ff445180b30fd93ff605a80b70fb12c565878b15068e283a4c7c40102a6263c40788d515c22b5c0bf8a0e9feb1ec43df83250f713f9614d80e91f253d462ae827504ee00ec7a885191fca0f641a94fe5807600d47f28ff49fd7001c7f54ff5800e421c7f5c44d08a20222079c153100e3f0407988a69fcb11a40a982f905fa0bd40ed807d012e37040e28d4b089e12fc7b14ae195c22bac1ef8ae29ea309dc7a847838efa05bc3c14fc1906601943d545f3825a17cc2d94f2d8ba607b433e4d6b8a1609842a84a7385aa3a9a4b8c00705220b5c53944cda012052c7f58ffd185e421c61e8fe51892133419a81531752001c4b88a6306a2314c0c086210dce073c652808920623fd24b8d0091fd6421c61e8fe51892133419a81531752003c6b58b5b12e22bfc09f8fc09ad7054c5d4800f029605fc60f800702723cb4041808b1ad540267f59087187a133419a838f200b355c1934ffd82a62ea400b8feb1fca3124266833502961b946588ef306ee2ac47f98c3d0666322422384550cc62d6a7f9c6e7194a323c1af83269fd70f7460f8fe51892133419a814b088a3fcc20f87270d7632941948c3d07f63faa7f9c00708a211145ad8113089e133422683dd066a307c0a58083011207d416b81db09863f1461e83fb04a22bfc11d87d911623e4416985f30b6d3f962368f31185e054c5d48017099a0cd42318693062a0f1c79744cd82963f942668c1f02a62ea42368447078a31247f98c2f063e0c7477183c706da3194715821916b63cb47774ff388da3f942668447078a312422a8153175226345bc804316b6198c5584fe5889a1332796c231047636ac57f4da988d2033c75480d509b209a4170824e899b0cbc61e800708d213341c98c611b52073c7a180889b5313341978c3d07263fcc0a58c1f08da36a41e28fe5189204a409f8aff07c2030a6d4c4cd065e30f41c98c610296054c5d48469089e134c6d481731db605e40bf8c5314c6139c6fe8c5b15620e247964fe598c2307c0a58fc108b2094457f90091fc93fce1978c3d183e052c222844b1f82094457f823b1fdf228c1928894899b0cbc61e8ff3099a111422588f90fce23347548fee919b001c04444cd865e30f400384cd0112114422b8ffc899b31841978c3d08da073c26683dd078a3ff4624845707c23aa457f44cd8296054c5d484cd119a136c0bc8181091e314a7f9c4691fe623f4804900509b1402623685bf089e31a41e2841d189140160e78ff311fa130c60f814b120e3ff41ee84511b621f9c11c823b0b6e2bfc3a383f10c72312420f812c9ffb11b41e288f908b231241f08ff5827e2bfa7f9c4690892111422584d911f23aa43f38fef84a22bfc05c889c9fd7094457f8fe58476229a7e2cd5706513f0600380891d53033c75480d49e5f11b47974fb388da3e9e1f68f9b9bf20cca6c6c17f001e36327ccc1530032007400d887710063dde24481a89edb054c24381a881d7001c45f80eb02cd11ce412882708e6203a7a0c2af051d3ca6003815303920aac7944f2d893606c41bc8fa69e5301bc0fd81c69e2b054c0fc8f149e33054c78ac2ab03893c2e15c8153096607f40e34615800e185276ec1f103b53b6615581109c9339245964ecb819a038404f4eb7883e312a757c41d16a13ab600382a90c292a461ba8a909d4b054c45b88f70ada317455981b11755) (ReplayFast.packedGroup 6 0x11a417e82f5010a020c0ed845709a50b0607984d70032019c10e826b04ee0d24151855b09061e3c00d875b000e054c0688769016e1574299877308ae020a151c55f03230d641fc833281e70bf426b8067000e11a40a9827504d609dc12a82f905ea064426d80f30f0e1e441d082a301121de40ed81430986134c16085bf14950b060f6820505820a5c2cb84710e550a8e22b8a0a81e70bf400c819109b61e3c03381ed013e135c10e846d08d2054c13a826b04aa0be417a8147086e115c09c844b00f20a341e2858b0b4a0a8c079854111fa2464433893509921c422a0c6f302fe1cea079c04d1162215c45780f305a21bea21bc4db0f1e019c0f685d3009a0874236800708d209d4135825505f20bf417a808903b6130c26985bf089217142d2828f078a157c08984710546150444e88a30fb2229c07983a1081210da2a0c1470ba6001c6ae87e702ce0e84160872a85470a5c15188c683230bf400c84d700ce0874003815304ea09ac13b82f905ea06442af85970d0a14ac3cc80212032236c10284f509e6222c4598d9f0986238c1468079059a16dc07386810a811e6600382f905fa0bd43c38799040a13cc445860509861e7c505828d059a16dc3bc80e70d031d1c31c8f9083230bf426b8067043a001c0a9827504d609dc12a82f905ea11c441487870f32222c3cf85cd059a282c044877903b6050c26184e70b52071c3ce87810546055c0f286810cfa194c39e8631032216dc1228130941711b423484510272112c03c828d078a1e543c1858b0de520a62ad84d700ce087413a826b04ee051c01088290906406450580b70166235422887de9417222c47182cd0b9a0cbc23680071416022442d8451027e112c0b788d5078a2b82505c00702a6095417c82fd05ea076c03c84e70a8216a40e3813111be20dc31882a303ca19f2445c00705fa0bd422b8089099e076a414c46d02a622ac3c7833301a2247405b855d0a6624fc22483c515c205fc271c23d15a9135e00c8067043a09c413582770f0a3e64010875910ee1a1423884d70906222a26bc87f0f0a21cc23482fd05ea136c0f683a10f1e034444280b709c6215426b816f09922b9a271c1db00f2130c3ea84e305961c0e38181308f1f001c23482fd05ea113c22884d30da7076c04446858abe42241ac4617980e06345cc4419883228f21f7c3ef1485106e09980cc8833060451a40d98c3603621f7ca4f043228ca033c27507de205c033821d0abe106413b877d028e09c4401826b100e054c12a86d3090620942e983a10f1e034440f90150812157406e85330c2e186c41586310d0a112422b88210f9e106c165812c8f1f209440b877d100e11a40a9844f08a220ac26980cd0f9e13140598b0915ce08f42ae46d38efa201c01d880f14161044227845101be20ac3e78617059a02cc86a43ef84e209d4401821d04d609dc3c7406784e209d44018277043a09ac3c7827104ea200c1358807043a001c17c82f500ce16ec22484570b4a0a3c41087cf1052202c08986d280cf09dc13a80670076205c2ad827104d611b42a483f9088a0d4c410835d1b26204a033ca370ab61064138827510060874135827705fa282c05680a9013e0fe41f7806706b20c741ed4a3784ea10641388803043a09ac13b80351416114450bc0070105282e3be815301a24054502ca051416086450b453d800e11a426981db010910661388275100609dc3be826b100e087423681530f1e14f420c833301a2207c80a855d0a6620ac22483c515c208f450dcb0507be2c1a20cc21d0a7a157c13a827704d609c4401878f102e1df4403846905fa0bd4228844f088a03343e7882b104202cc1658419101e120c41284d3098a2c9c584823d15cd10662e687cf102e051c0038411073e022409881db0c6218e426186830e8e1064787453d84ee09ac13a821d04e2200c3c780190efa201c00382f905fa0bd4295855b143614f4228882b0f9e0b3405980890262076c31c84c30e8e16da50dc81708da001c1998549103e0d642dd844908ae203c1478821078a0c94089845e8f1f11b422990e90efa201c0a9845308aa113441580cd1ffa207c39cc5330abb2c2c56d82191651087613a826b04ee156410e878f0aba201c3be8455089a03347fe881f0a662bfa00ec01d101d157610e8f510ab2157413a826b04ee1ce2509c23f0476294239cc455089a033450987870ef21e4c05c87389427113422a8ffd0e72270c80c839706b1270e0a98a1b14251ce60a987391386286e5028181140d1ce60a985970e722b440c68ae48e7305fc39c478f843a3d442ac855d04ea09ac13b878f08da114c2238455089a1e7c45880cd078a3ff4493839706b22b844718021044608f450c478f88a620aa39cc18b047a2f2a2cbd04302fe06345f6421d82a609c413b82f905fa413c10e874b0f220e8c2cb878f0e721e040e2806b0151284600f878c8e7309dc10e904f0f221d2c1d185970f1e09d43be82710f0a09ac3c38f510ab21574236815302ae1ce42938d17065e1e3400f8a3f17651ce613b82710e71165e13b82750efa09c43c285050b2e1ce628c80ac8b2f1d2c0f5815305f20bf43ce82a3087e28443c081c7038a126c02685970e7202462f7809094230db4003846902a606bc0ab8053094601c425f8a92843b08747a8855d04e209dc6aa46439076)) (q (ReplayFast.packedGroup 6 0x183c4ed830313a243b42ec49d1828e050c69987518176274c11d89cc8e9f01b44e28153028a050c031874f13b60c0c6c089b5083e27423a7c14702860f842ec8d33017901b63a7806d13551d3e00b81470292050c4e6817f004617ec3098d6a8c1f051c0a4814307c20cf405e80250bea183a036c017028e050c4e680630bb234cc6b54063828a052401f8045008626d44d78097023e01b43a8874f00c601ba6c0c1450292353c4d7805786ee015a6b8c3cf181535ae05d8d5d8476274a6adc05d135608c40ba817f1d8e2712671c3df19c60cac6f9850b1b65040e15b81029aab39041df4d3b85aa0b7c0854d3985460b8c0854d318676401268bc22905fd1cb62a683e5047e1cb2682c33b1cd10266023809899af1bbc72b8daa987306640b44c098a020c146824c07986e30cc5a78c3b1b0a308a5f6c12907ba03521f9c3f31f350bc60f2829f05e102de12d80b701b52f3e1548bce9797287c5a7834516a5065e28681971b212ece800844d03990306309866901812c9e70a844d0b0d2ba61bf8f5295cb153475c86e695bf099412782f3045d2b46211894c952708f471e4a7f87f60cca536d027004d29ae03382490a8d29461fd8a50949f1b7c1808d8302da01860308a4e94a304fc2f24a4f8566049a525c44b0bc919163228d42948f0d4c01d4a3fa05602b237bc3470ded28de1ba8a7e8def08f437b4a339d220c5250cc2fb05fa08ba508c33d02fe35c2505c375130128161c9900493870e4c4ad49738302350a47fc5130db61b92457ceb10155222e229833290df010400685e090d70aec0574861839643bc0e248298b72125c26a479f805e0392177c39f05dd1e76265909c8e07061c167870285970b2c0984799855e0bfa3c8c3db015d18367c1860d01251e3e22a844d019d1e360048dc28f0b09d417f478389f63b923c0c201090e13ca3acc40b061234c239cc4830ac91cae28c85668e1b421c1aa470b858a04ba382c4b109e1045e02681168df714b42d9467f8a32158a208c2f90821196e2068d6a8caf0ecc7de465584ee0392329c2770ac518be29985b28abb174c16384c50ada399a049c3af0125156e5cf8c3703622a9221bcc35186e137461c44198912349c2b284f70a4d06d60ab867f0cb606d2208c2fb056a0ae40b681a48693159c0d481ad03f233f2151c2a91ab50a8620e894c844719a466d869b04160ee42868574843b139c6c041959aae39a206ccecd12b1019e13a827104d609dc236821d00ce0364223845508a6113434283c50a92157c0ca82a10f0e40642418222854311b42a482a11ffa1de405c87928543054c15082a300361e143cf87390f250a8e0a987730ed21ce43ac42a182a601f41cb82a102fe05bc56d88710a662192150c15315c22b4456f8ae904322212111c46d0a9211a40a987871162228c4558ffd00361d6c03e8e4510ae0e5c2638ae102fe2b620cac21d04d60364229846d089a15242af8447078a09dc342845504ea09c40ca803b06a23be20cac153032a15041f78973140d06560a9878710e63ff450240f3869228443a540d981e6065403380d904460a8410e815304e209ac13b86850546270c197823b07de291c3c29105016611443ea40d9854206540798067043a054c13a827104d609dc17c82fd006a157c295855b09b613d427984c30b8a367c03c8097038a104412a80d9086e051c0598418886f1e7c3c087790b9a0b342db829f03ca050c69d40d98d0a054c12a80d90f021e640ab8ad481b3051c06c84198ffa1f442e682cd08310366165813101b218d2208c785111e1f5416685b701661d22150c19501e6019c10e815304ea09c4135827705fa0bd43c38873113a051c15083ef006a157c21b88ab09ae076c42b84c918122e6410c8bee854309dc1358787028e22741388873032a03cc033821d02a609d412a82f905fa0bd420880350abe10dc45584d703b6215c150818109922e922adc2fd05ea135c0ed846d000e1e3c04484570a91135e23485c509a510de295815304aa0be417e84f509e6130c2e28d9f116201e42e680970fb207141698833083316dc14f81e51a751046135827110e606540798067043a054c20c419581e6019c13a827104d609dc12a82fd08e2156c2ae8685029610dc241803b013e15043c38873112a104405480df022a18747e0865502ae07940ca4437829609dc13586850aba156c0798067043a09d413884d7086e15062a08e39143110de17e855d04ee09ac1388275043a019c079855b0296135c04f847104aa0be43c38873113a22ac1508079086d135e71a847108da11a412a82f905fa0bd41a884d709a6113c37d44d782a6076c26b82a102de21ac0f683a10c5e0654329870509ca126c2d481c710dd18be0b7885502a620bc7bc81c48543054c43988ab10ae07b40c3870b0e1a18bc32b819502ae20cc0e28069009a3f0444c82a108820472388c86111fe131c48346fb88920f1477c4685819a1144068455d8ab603cc10e800702a609d4138826b04ee00d42ae8a4307de21cc50990d3140d157613b8275006a156c079846d000e11a413582f905ea020c1fc845108ae04fc09c844b09060ccc14683c50b1628242a0889d112a228c80f88a68a83284c1228a6c89af22740b7886085831e0c3c340f380ce087413b801901e60b043a5801f0f1a0a8c24183f9800e) (ReplayFast.packedGroup 6 0x1c4e51c8bbd03162e5a35cc5cd1ccd1ace28c855e8ccf09dc2b2462784ea05b40d344618b9a0b4434341b5874a10e43ac4091829210e41d480530c2e0244201899f053e06d2048c0530752052404884608c2f10e420584610d661b822d1c5a30c2e29322d1c17f030229c228bcba1207e2e9a256c5a305fa159c25685170b323e3c27745a3895a145c7c784f2895b145c25684f70b4a0be42b344ad8c4e168c256846e8b4713d417d85a28c4f145c313846f05f612b42d345178aca0bf427a84ad08de145c2af46658b9a0b1c784861e886719942198439133119964cb84311329188e2e682cd0a6627dc6af44af895e169a301c2710a3608ba2fdc2d30b6517e622780f48a273da46ba8dfe8a13010c4a64249994a386a084c447020f112c04440fb8aae19cc2488201034903d627c849521e9034627f83f2818f0f541df40bd845a33f47db878b0a4902ee2a3844f0a8901b627d8f3080c71194292405b8b1a336c334849709fa16e40c98583082a09e46b783b880af015c01289db0046277c02d8101077d016e03183350056275c02d89ab0022051c0a483c71b01016e02b805d1af626c44e68d5d028e050c02d80ba80c700944ed8057066100ae02b802513b63eac0154057804a276c01189df07ea26c41ee814700d900960a3805700c626ac0008149017a275c19e80d10049018e031805780ae26bc01189df060a02f44eb80c7002e27140a98ca8818f031c4d580f5139a0cd402b89af1e0a025c02e802313be0c140a48ca90eb6274c11d810681eb36b42ec8ca500ae26bc05e89d706520f7401189df060a32a42368a32818f02f44eb81470292004419e80c681a703840664057817a275c00a81450292015a063cda5004902f601189df028e00ac02e80bd1c42278c18f83351e6213fc27d89ed0abe274c4f489cd0a9a1cb411e89b101c225da05ec02307aa277a015c9ab0046277c1ea802313be02f401589ae817b051c0a4800d063e0cd401285f700861762015cf2f1b31008e0a3802b1362008c036c143017a016e30989588057008c06389db00da275c0a38145029200ac0a989c51bee016c0078013135626bc07083830e96053c3ba405b80da275c06389db00462734015846d08d20c040a3814900b60cd419486970d4217d42f480251ab61d3c4d5405b80da275c01189cd13a600ac0a989c51dc60c7c4f483c704320edc35c863d0db6058428981790302152c24889e28057008c07a806d13ae0c046b3402380da275c0a38149139a00ac02d89c501a626ac007817f004617dc31f8ee313d2058410c89d281a7031c4ed83e113620f74284405b818e276c1f089b107ba1424015806d13ae0c7c18e836d018e276c4e683e113620f744d5805b01f605b405280d3014e051c0a28149128e2574192807b12bd03ee03689d7063a031c4ed83e113620f740a281490286380c07d895312aa0c9422a895681f736ac36f405b80da275c0a980c713b60f7c4f683e113620c040a281490462092c12489d3218606bc0db89af001a016c3018d670bba01044da402b939a0cd4015823100ba04244d5402b818e276c1f089b107ba35ec4d58335139a01b44eb8147029203ec2fc802b004a05fc00689c5135e054c6cc410980da275c0a381490c1e27140a9810902f205ac10789d3193619942fb85fa8213051c0a4810902e9183e0078d8e81f7188c07d45fb804a00346cc89ae81f7031c4ed83e113620f740a281431b5626d402280fa81a317f423140c780da275c0a38143018e26c438a834d135603442fd86130ea10d6e3898faa81a3051c0a48335069600ac4f1818b1399031e03689d7018e0fec70a80d113c608c402e89ab06620cd44e681470292062c71e81099ad200aa07ac9b5008a0422063c35b136a01b44eb814301c203d40a989c5164e26a40d487cf018e115419940f581ea26aa084c1450286107c084872681eb01b44eb8301001600fc0a28143008e26bc20f80f50c4a21ba1adc06d13ae0c04070835b1c2a278c6d580c51ace050c0a989a703521f3a1adc06d13ae274c180814307fe032406389ed139a08f43ec8d6680db27344e889ab002201b44d88147029235ac4f48d83138a05fc01185f70bea1a342ec869706b6276c19e903906be3bca1adc9d1135601b44d88d6b13d2360c4e28147002205240bf80230bee18fc6a1820f1a66199c1e383070c1e27b47e4909b06b5183e6b589e913a2183a6c1c011028e05247db8179004617dc2ec803f1b063a844ed4d83828e00440a480230bea1a5c2fe864f02e640e40e7838f0dde01144da4d6b93a226ac6998011028e05241e78667138a35ac4ed833d1b033d740124d6b93a226ac00883031b0600fc00290b28ccf00440a3814902fe008c2fb868d062a0cd419e86669a6727444d5801100da26c40a3814907ba34cc4ed830307fe27b44e6860f13d20f3c1db86bb0d8617dc0028023007e05fc6c189c48c1f26ac0088147029235ac7db89c502fe183a6b5c9ab028e05240bc860f804617f4327860f02e934ce4e889ab0022051c0a4833d201600924e8c06d136201743a7cd7b01c21144066460f847a274a284c05d1af501b603689c502a6183c00a89af0e9e276c1818d4f0a111d3e3078011135601b44e2814702860f8405e86131a661a7435d906920c6278c86f89e88c1f01b44e2874f1356))) (q (q (ReplayFast.packedGroup 6 0x79e007818b068a0f848188db70d2e090411a85f50c7a1b5c0138ddb02c211fc0f38d79053e3ee218bc6011962016418b81151f510ea63a186cb07d5087e10f83a9087610f44c343a9843e261422189a4843f10e421f844113110806144858280bb00241cd814103b20222029c201055e014c18084ad060a0c0c1a985a307de017410f8039075202b200fc01f00421d321d4c6670caa0ff4057829101fa0354125828e843f0804157805d043e159417a828e843f080c2798201055e01742d285a700a611ac2ac85c50e5a0b5416b8549089a367a02ec05306020c141f785a306060d4c100805d095a12cc0b684670ad2189c2bf84e90b323d8427a84ef1ec63d0c0ee82fd0406130c2268565007214ac10f83a90a36234a1d4c03908d6119c2d783ad1072232c408885d0ec2239446b829f04be05241d4840308c10eb6205859f08be0e941d687628b5f10e421888ee8b3f0c04181882d0ea2214a22fc5cd0b5e34dc3a38755029217c210fc879110621f444887d708160e9421c8d368403014c180805d060a0fbc10f8c2709d2168c029830306020d4c3018039040613d42cc859f0aca13cc2e2872d060a0fbc100805d096612b400484670bd60b7416f84d9088e044c22f88691112208c4778849121e1fcc49b81e1053e097c1d2843908163c32301c4e90a0a014c180805d060a0fbc10f85a309660804256816d0606309c30c8603086918661808a5506020c0c0c68345103a20544f889f30369167e0298301060a0fbc2568277015913a60298301060a0fbc2568fdf01590fbe28c83da843f168c100805306060c041a984ad096605b430c863b07de159c10f820300721c4a1f7c27704d613a210fc4f50b32167c2798053095a08042d184b30c7605b4182800908ce159439685c5043e14d416f84d9088e044c39d88ef0612243a10fc5a300a612b4259816d060a11ac10f85eb0a922f1c5e68445083a0fba259c1fd096613d231dc6190c76055c441830910f918ee42183091079186640e83091029180e1808303068a0d1c5dd44e982d60c041818a470e2613a440245eb843e0804256805308d6002423386030c761acc2f5811308ae11447a186188bd7014c10f84ad040211ac22484450bd61862359c30508be10bc1f7463b88d6119c313858b088e111426c86198a921862313c5bb0b7e18662b282fd09e5117e18283010606117a301c21f0402014c25681f709e6133c2f5c5eb0cce1acc05645eb860a0c0423583030012152422884451c62044c1f7845f93160cec22f43ef9112230410288a8843f014c100830306020d4c235821f148e00e413b8fdf0cce080c279872d09ea171c2a4844d03b2367a10fc301060629a2100c05306060c041a984ad116a21e42f58897040a08047ef8d65148e05ac4088597147a18641f7420180a60c0c1808353095a21e445a85eb112e081414b851911a60804282830306020d4c43c889704ae0c14235846702d620442cb860309ea12c425988cb1072055c5d689c9043e2ec44e583c90ce20dba301c81103ee080c42e803902de290a2f5c05306060c041a984ad10f222d414b826b1d66159c29f88e5058e168c0b588110bd607f410188390072055c5d18b93031628d22f5c053095a21e42d1881104be14fc47285050a5613d427984b3098620e42db81570bd61d022d1c4ad0403080427a84b30c4d13a618083030e2610d4274877e8a370c0418188430ea22072274c301060631bc010880d040a2022256c2710a36159a219c5a30e250d962e68d5e80a712b40a9805301230ad43014053895a019c23685650e5602b4057875900a611442a480c505be0932029c0670aca1cac0578759057602b42b385050122420c1b2835300a6220444788770faa17340a181b500ba21ea1b2d08308d234fc18f84b109ea0d647b185a705ee0384226824d1a05014e033856521061d6415d872b1e5e159c1a983651e6a1134223805300bb12c41c2405388da152426182bb0a56054c033874b1e16001c234805d09ea169c7b282f704063f4c8168569051a00e405880e7086618ec35886cf09d2211c476876d00a62362367c15311a21d44420463b8e8218cc2d787fd1f0221c2274c43102a61ac436784250766211447488d50ed2014e0ab805315221b82219c82b1036207c21988210f9e200416883b30c750176282815300ce1d2c78580070b3213a43968d590496044c32a805d0f3a1d7c415881b101e1c54409479d926a23b448688d90e2b17340da43659e5e141429581530e963c2c23680070e2a367c258859909d214d4396854905ae111408983650ebe24d4476890d0fe223643bac5cd028606d23afc15313161cec0ab8e59106d0d96415881b101e205c21988210f9e204c405840b073a15c469b4091815e1d6415d852b02a61d2c785846d000e13cc27782f703ba07dc101849b0962166469f902d051e049c0898447088a0ccc2a48365049a02c43af80911056205c3e7877510011d7e447887f0faa1dd442a409180720ccc236846902a6097c3c58713106e238c468875f1196216c2e682d101211e2e41781570fa2214441f8775859e1e723acc2bb000e16ec2e2844908ae17246d1828f09e612c4089902d024d1d460ab87128e9708040d3472d89ea167c17f471588d23d8c2774617873e173430b47138e2610d41a3833d177d) (ReplayFast.packedGroup 6 0x42642eb8469097e001c15680730bca3dcc1ab883711be1ec402a84a315710a96390846908da160c2a482d50b020f6c13882a9055a02ba138c06702a608bc1d2410780ce11b4234815311961f8c41d88f3054a16c42828d27204a0df2076c72108da152403384690b060b5412680b10b0214ac2b4827101da141484c8343020e16c43f141078a0a11a427084bf000e041c14680e7020a01cc2058435096a087e3e887f902361e82083c505066a0cc418e8469097e001c0a982fb055a069c039840b086a12d42f284330f9d03b619a831d08d211b42c080ed084e0f6a076c72108da152403384690b060b5412680cf0ace09c419a831d0b02138425f852b0ad2059424783ad09ca35646a0821f005a30ac08388f1075603b2083c309020e245c168886289cb054c17d8a19074b0a3408280ae82cb05942784271866a0c74234872100ce11b42c185810a920b5427084bf0a56001c2b4861704e2155c27282ff1ab22f3c308829500e6359421a837d084e0e94184840b07b61fa469b89168c2f0cd418e872100ce11a423685830b0215241a1856709ca2f3c2138d590f2118462238fa089cb13ac24781f310510d0e390806708d211b42c185810a920b54270824d019e02c429590990685138687b82ab020a30140e18f288687141419a8331063a11a423685830ad234a427085b109ca101449188450946321c1a18c8a8b6323dc47982d31e1e1d043a387330c7206ac09687b501ce1646156828c89cb12d421c843f0816028c48944e1866a0c743e887f90fda1f8c251840513ea1642138c72108da152403384690b060b542b38505066a0cc4295800702a615a413882ff034e35645e78295055634a4039837d081610d425a87d10f421fe42ad805509460cec55b44b5874a050c69b88511286128c2c84435866a0cc40a98339080a156c422440b887e11043e5437d8fc623dc409887b1076050c169825f06cb079435c427188da1524234858305aa16040b2c2fb0bad03b647387e302ca23da075c0eb01da03a43f84107874a0c2448487670fd2244448b8405029217ec1b2874506fa1c1c270406982a61c4c034818d02fe2fd2034c153086a29ba00fc4f90b3242f42908271020e0ac403481fd05fe18ec16d80f5088e01a485e810703fa13e42cc852104e2007c15882ff0c762f3c16c85b109ca3b8c16d80f5092a16bc25a849b0a0a11bc6cf886109e6013403290d1043e111430187b10f7a1e9c3dc87cd0f561efc726839f0816132c3114603828a1c3c48988df120623cc30b89428b6342f408382b109f21664290827100d207f417f863b05b612542d784831b3e13ca2d7c2e505ae160a272ca1709c910d6308843489cb13e400f8d1480d313e424a801f08de166424a84b909f214842d190bd020e0ac413880071c9612ec042815300d215821d0c3a109c9168e223845301e913b616a824e89770b5c69042e7828e02d43054165881634da01ec12907ba3ff405c8786803f42f408382b109f2166429083030602059400f83530b4600f41ee82e705ee43da173c27109f20bfc5e782db09d900f60838165007a0b6487b41b58e9216c201ec01f09f2166485e8521020e05941588505051a344c16d80f5007a1b7c05585af0a92199a00fc4f90b3242f42908271020e0ac424d85050ad2434417384b503fa121424182ff0976071431d82db05b22f3c16b80f5003e00f622281b4803f00f41ee80d5003d00f63f587fb0fca1f8420583090c05007e00f885d1022239444b853302de02e4575401f8286007c48a89450e2a23d200fc40502860134387859110be1edc40a889b0142019400f816f017200f450345918b9e0e9421f8d2f0e6616420dac7ef11d6249448588d7028606d231dc4f91791168e24a8e4a836b173c0da44bb845a42f2173c4f90b32041c180849509720b9c35e8fcd070d0b9e2cc8495097213e42908301020e42f4138863b09f216642908495097242f413881070b5e059436f84710562126c28282f7038a013403484bb0b86111c2258583179e0b5c173870f122a24f44928771080610f439142e78f461f1c3d487bb0f821eb405c870282cb42f408382b109f216642908271092a168c25c86410ce60ac436a816505cd19ce27c85990a4242f41388107056212542d184b90c823edc180863b05cf002417b82db05ce0714035810a8c830c0424a859909f2160c145863b83860e1a2d1c4950b3213e40fe8de705fe170c2c14107820e168c22580f48bf30b5412645af888a17e2083d0bd09f216642908271020e12542cc84f90b5e11242c184470c4f0024044808303ea0a8a2d7c00901ea3eb422982a905b6022481a808289db15242b244bb81ea3eb42e18d4c820f12542cc84bb09f2148485e82710b46160c07a85af09da345422382a3000e041a30cc3e3048a228a301c43b07a21b1c2c845af8b4603d485e8599092a13e42c182a9097610ac2d745a38b3213e429090bd089212542cc84bb04e23eb416d82a90b4517ae1f28c328b5f0a3422385af05ae367a2ebc42b051916be87084f28b47189c27682fe894b434425286728b3f00542eb457b872632cc70d4579a0763a3228dc57b0af113be27f83c489d30dd470844b388ee3262256c04708c3025c320445f8676389a1f7c04306ee25821d6c1f305ba076a120c19f06a2380211ac11f19a9)) (q (ReplayFast.packedGroup 6 0xdf43ea40b789da1f643fc8403078e11b408e852703561e8405080b70ef103b63fc83c70fda11b429087f70a0e14b4076811d14e6035208ecc83181a0944594823b0fb103b6067877904a23ff459440db8fda100c3fe85cd00aa001c2b4857f02ce0b1c07687f70a5a1bec3a087430e8e33fc36286d90c36196c3ea811d019e1de41288ffd04c6036a08ec2b502a609bc050822f0f4214142cc8145053610f42f8811d07a201341bd8307071a1f8a076c7fd000e15fc0b382c70b9a1fb402a815300ce02443ea829701da14cc3ec8251049e033c17982f70ca614142cc81c70fa2015c070814b00ce054c0d287cf02ae05260c18a3481db054c04887d5000e15fc0b3846d078e0f043f6805501da03543ec8205161631f47fe83e10ef231dc08bc66720021952076c5690ffa001c2bf8167058e16cc3a2870702a602443ea806700aa094412780b11d52033c17982f70fa6194c2cc8447038e36a43f3814909960d0c3e7405588da14ac2a4872100ce015408b80ed0fda061c3f48447080611b423485690b161fc415782d5051a10c41d9824d01ce10940588fbb0da1061e08b80550e42019c2368549000e11a4223858b055e0b54146824d021a028c06740ed822e111c295846d0a921c840338055022e065c16e824d019e09c410f80b1000e11a42b4858b055e0a34073810d01da061a138c2dd049a02c423684690ad2111c2c582af051a15bc29a80e701da24fc1d78772843f11b42a4872100ce065c16e824d0162050c02a852b08d215a410f858b055e0a3429a80e701da249c49a893f080610c42e98656843f111c08b4197822e01542368469032e0abc10f41978e42019c23685490a56001c2b4819704e20b54146824d05fe039c05880ed105607fc0404271822e11b4234821e832f045c390806708da152423481970162093416a821e832f1c8402a811702a60244033846d0a9214ac00384690ad202040cb909900a609c410fc4470b15065e08b80070e42015404081530122019c23685490a5615a42d4821f032e09c60a182d5051a0bfc07381fb01da04ac4478871127e214431c825f059e174c178421f84060bfc16a8197888e3eba0c3c0a3122d01a618e88f711c6245c1848068822f11642368549000e045c16e80888293019c0a981a708e212140c387f4822f01542bf81530e420244033846d0a9214ac2b4824d0162045c0a4819704e2001c464888f0f9a20ac16282970576097c10f85350111087e0a1893f21aa3cb20cbc14900aa1c8403380070ad2087c3e682bb032e0bfa10fc46d0a92019c12680b10a5609c20a4c1530e420154048806708da152429580070ad2059c3fe87a10fce1f5416382bb0b660bfc39e81490f9e065e0f98088829307742e682c70c3e05244d382eb0ea6080c3fa416582a63dda08bc46d0a921c84033824d019e02c402a857f02a6024429580070ad204540a28165022e173410f8167058e16cc39e8197015d087e295856904e1065e03385190e56029469384830faa1f3c3fa81ed0c3d045e29580550afe11b42a4872100ce0934058856902ca0ccc3fe88c9120e0b1414d80e9022e116c7c941178afe232407482c5053611b42a4872100ce0934058812d0c6618dc38386c519fe045c47b84411f25045e390806708da045c17f81dd032e141484c851906a6245c183843d07a1065e03385670b5211c4241849b074224fa08bc57f11920a6c2ce8117071105960b289270ffa232448388e3058a03a41928405025a0fac365863482cb087c0b288b3032e1f7a10fc7ed117a065e07480ec82cb001c202816502ce1f9c1638325075216ca0b2c40501da17ec074874311721b2c19283ea80ab1c84033846d0a9214ac23485690b06160416a824d01620154223833302ca0a940cb839f043e237c49187f91206101419283a90bf50e7e3d087bf1fea1ec42fd840507510a960828590843f1c84234846d0b0616042a482d500ce093402a84470666065c221814502ca1734058852b0ad2087c138c2d30e9217ea10fc7ed0fce046c3ef4197888e019c236842b051a0bec15481970ace0d4c18c8526832f001c2418fa10da50596234846d0b021c842a480670b060b5412680cf00aa111c19980b10a56249c3fe8943120e050c2e7842b051a43dc17d829505520ab4428888f0f9a110c08d88e31c66109c415825f02ae05940cb891706320f6c84c835282cb126c24f893f090613d208dc405064a0e7c360868280ab11b42a4872100ce11a42c182d5049a02c42c0852b0ad2138402a82fb051a039c0828165043e03b442887cd0236250a0b2c7e311ee03b616985f280ab015426184690e42019c23685830b02152416a84e1097e076c278844701d9041e25084a3127503b63888ec90996132449f405588d211b42c084270ad21c84234846d0b06152416a8067049a02c42c084e101da041c25f816500aa4264215828d05f613d4308405580ce11a423685830b0213842b382a506fa09c4308848311a220dc46f8877088e0ab43d8805509461434301437d82a64092152c0670ace0f6c18e8483088e135a0b2c4690e42019c23685830b02152416a84e1097e09340678007054a34fc38f856702ca1b8c0518447085601cc14682fb013e14f21a1c78b17490a962b4872108d211b42c1854905aa019c12680b10b0213840768107054a) (ReplayFast.packedGroup 6 0x115c190858105b20abc14680fd026a09342a484cd023a0b442b14343823a1332079c2f9009e0d841a1401d81e61d5c00e877c86f7166429143618272013a1a1ce97064311b4234844b08ae162a185c1350a860942184c88510e60bae096814885a3024428c80ae859f054c880429b85f6076a0a2c2df1d4d04760a2811d124105160a289270a5e228a14cc299127211dc46e429988ea11e446d421180361cfa083c107042106ae0a981c90356240a016c15303fe00b40d2428782a61e947fa855a8357054c491884f0356237a142c46d14d509c60fb81da8423212c24e884e83570c942ad41978356110c7814187887e174c24e8ec50b2905760a98ae715b205fc50a415980ce054c242874a8173201c05c87ce82932b840a48bfd07c2300a0a4c3e307ca2fea096c23d048a286a027c04f000e114c2e185bf0203036c04440ef964608f458340db800e076c0fa8082807b00f47fe8778816f052c11e8afe80d303b44514055957a08f456640518142028c293404f816e014449382d301b6013c0a1805508da11a40a98569029608f4451825101623aa4067886504d213b412785830b1622f417b8415020203bc442829700d204b45cf80e90f7e179405181a50782207c5d081e10cca132c67740ef84d213b445e82510162054c56f80a10a3e1efc484843d1fc901a602a8051009e036c0a5823d114609440678269049e0bdc179846908da13b42c18ea910ca02dc49382d302a615a40c382191e16071c48e84d50b32131c62f405181b6013c05b805508da11a40a98569029608f40ae82511d52033c13484ed049e160c2c582bf05e60bdc080819700a2194c04885050b32071c034814901de2154138882e81df02c40a9818710ea20c414c812d01de326c33485e5034a200c0ac85e0830f02c40c38215106a04b407782110ffe09c62f28d408423056c4b54187842217340a1829f03be3ed20a4c153173e0f7c5d040698296050c0a98851111e0a7c2f281a51056055c4e3814880a3033c08080b108da054c13882850142014414b812d01ce049c2f280a3009a069429285a909360a1c034818703be06cc86a865880d30a1c785832100d612341ab81310c721d1c14d806910550a6e29685b5098e24e2143c8710a5a21b2096c12d0cf20a1a142c271000e042c13080e90f9a14b43e44271919214b44624261969e0f7c5a841978f06065a10fc6750cf9065e02a815d04a23aa406d821f0a5a21c4067826909da23242e8846d078211a42c1867f049e0bdc15f80b70286054c2b48adf0bca01440d280a3052e20ac0cb87cc843f015423683c102ba0944067826908d213b42c1867f049e0bdc15f8ea901b602dc0a181530ad223144a0886d0b9a1e0c56f85e500a206940518297104e1f240cbc1e10c3e03a433a415d809e036c0a5823d016e0154236846901aa051408e8067032e158c33f85810202087c3c1815c843f0f7c1f18af2832f11b41e088a102ba0f7c1f183b315e60404453415d95ea0f9401e8117822e30ca059c3e30bd50146447852d1119013e02a80db009e014405980d5019e09a412784ed05ee05740a9814b173617940d28a5302fe20ac2968826830f2144296884c82bb11a4236858307be19fc1e08c1481670f7c1f28251160e051408e80670f06158a028c04f01b602dc02a80b304a201440a2811d022e00f457741458a5a14c4458411d928214cc456405184a22c1402883e3007a22c4639852d115a164c32940b380aa11b4234811c809f036c02a846d08d2013c059811d81aa033c13484ed0b16040460940b3924e11b4234815304a2228c29780511242040403385650b0219fc80080911d7d0146582824517d1013e02880b7124e0b4c06d805508da11a40a98569008a3e4431986370c7219dc2f787470b6a130c0598ea904a2228c2978921009e076c16b85af117a024414282971109013e0fa81f103ee1da4422891d009e35e2059c0b7124e0b4c2b48f910c721d1c2da84c308da001c234808901022194263891d088e080c2788581123212c41b088e880a3014400380b31ba60222059c0db00aa3aa412888a3029609145774051924e02dc02a846d000e11a40a980b311f20e6c22385810b160abc028808110ca04740a2891d09e23c2c2cc8845173605740ac8885103e060e136837c828b131c60d411d82a60bf40fd820303fe13b4422891d103e228c263815902de2e62028c07d05ae1da41468edd03b6039c42281f71f22014448e86370bde35e2059c05501b6249c05b800708d20e3c044808308b23aa40fa842704a2228c297892100ce158c2b28145023a1e7c39c87931c8a247405984c51611047608e8ee30709051623684690b3208742d781da823b235418e88e906162c0c5f3861918d9036e02a84cc816f01543fe80b701b61fb412887d90a662bfc076c23b0295036e3f682510fb214cc60f40b7816e1fa43fe87ed00aa11b4234856901623aa406a80cf0fa608c413482d109da160c2c5867f082a1fdc29684070df61d0c36c86cb07d2307c0a983b90d8619b464d82610aa208645d440b78ffa1fb402a846d08d20f1c1e080b701b6162c3f883b301da094470384ec81db1fb406a87d90a6631f4601823b164502de3fe87ed00aa11b423485690b061fe4076806709da03543ec82cd0a6618bc3a087430e66186c05b85050a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac2a18067056a1cac1a9826b0572173c14981671166050c192840516c22ebc1f38045002e1b2c1b7868e8573013c14888c711be0c9431142b58862059402782910cb609ac05a8c1302a60e4c19283111daa2ed410e8bb68527013c3398623064a3b52135c8b9120e15b44814165809e001c2d085a5043a0bcc17d86d281d70f1c32d804f0522133407588b9120e15b4299852d12062274480826b0cfd03ae05a815301d62d8480d8bae81d711a40a98393064a0f9476a8ad5176e3aa426c40b5982202961cf865b009e0a4426f842f0cea19cc45f88fd08222464199862307220c9446c804f085e246414888bf0cb6059444382b5126615b449a84570fe20b14149890d014a029c3ca80cf0f8602d40758ac08527050c2e7840308760b9c305879501620a4a15ac04f0522368479b82b51a7e089c2d38383115e18dc07287c3169604fc075416594a6013c217867302ca24cc15c83d91a7e19e425b884682cb013c217843d08e2102c4108165125e101c337440b881619ca21ec1530352165c41044118cb619d447e804f052222fc21e8683110e1a0415cc04f0b4a0ae420886768d07013c14888bf1e6e1a06499856d089e24d221ec04f052222fc32d846907b23b8c69f844f126a15b449984b7108e19e4443822b0b4e12c421e892b098a306a33cc46d041e055c2928165104119de4238157104119d620e842316c50e7e1cf8b4b008a323c5e944df88da3cc21cfc04f08da0e7c798842e873f196c23680071e620d6c339801309be2d8c5b08a85083a23f41c98b69012e0e7c09f84510cea2b0226fc04f0522001c26f88bf11fa188c2468c150726306c04b839f027e1144577867587c22462339c1531735196e0278c208cb30d146788efe8caf306485a8b548c83088c4ac463b879e23fa31bc2bb024d18ce141820a877f013c604432d87da37e4196431987ea0ccc1fa833106320efa317c3d5077f111c1df45798b5a15e2311cc1320ea2d3a30cd029015d185e1a58ee28c23013c70e409f813e1cdc79182fd1c49180e4b38e050329109e280842707e20f1229ac6af0a6917ee22b81828be713fc798453d801e14f22f5c34d1dc5175e00a801113f1174e1e380c08b1f312c2c78c468b8730c42dfcd2b169916c66f583128b2b062c23f459382fe350a06ec26301b9061e1d381868aa707e43c2418f88261b6430d8553031e037a2c8ca3714f916060708ef887431b5c31e8347031a0e847c5457f87ba36aa2aec44f1115156e0278f8e8aa3005c647453d99923762188c37508c61a4c18845358d2a3a7228fc2d70f3109b613682a28a1b012c044447984ce11e2283c0491ee913d62a68ccf0a6d139622b8449022513868498b2c89bf107c2118c7e89af0f747d544d1890211fc2e8855109be3582265c23d1a12382a24ec23d09390d8e11d836289830db471542a5883a0a92245d0d9091512d61ba8e5106260f1c19a84a48947086423a44a187fe3c8422a85e4893f0d140c586dd1e4d12760078eba891b2a0c5508283156511e60f981a488ef0c643864475831a11ce007816088b70bdc69c42a7853a157202ac2a700a906d616981b488b3011456842f184be0bc2220c01112910d2613a8348867f124c19f42a781622d1a0cbc2a7032d0d6e1a6835a887f011484b443385a604c2218c4f7213110960fb84d087d308b47a2439987320cba1e0c02313bd009601289da8743003c7fd438d8aae13dc29082b521350c7678f838303823f347c487811a460c721bec1c903f2390a18ec1691a7e0c746d084c1097e124c3c0436587c225ba1b1c23f17f10d865b2823b16850b3e70d8b56830711442a4414f85c60b74066412f8142028c292404f809e11341be8007025e0f0404482d701b504be0c1837d009e001c0978445089e0f0416780f5029e0e7a097c04f08d210f4003837d01120764261804f0ad2133c22283c1086204ba152cd7f0775051e0a181470ef1060e0c183a1054a0fa4261837d009e11a42b483c1089a11141b1843d09b216a416b84b1025f04bc14642a585e60a92167c04f08d2113421884330849060e16783c1030602a4003837d07d20b3c139802d073d0b3e1b283e909860df402784690ad21134222844f06c60f04218843d09b2391c16782d709620d84097c0e7025e1f8c47b86811e1d0d961f484c3071a0df402784690ad21134222844f06c60f04218843d09b216a416b81f709620bfc146825501ce04bc1b2887a825f1164220812f0c721d1c2da843e88b31f9c1ae87f088830b4c21fc90706ba24d21b2c7e3107623dc4098143053e0b4c1b2443d889a113c26944359066055c439442586fa013c003842488670b5c26c443186c60abc1e042a585760a92212c4450fba0f02205c17f02950fa6027844d06fa0fa406d82d707810fa61be88cc87a3028406643c1809e11b4234844511750eae11e84cc87530b5c044438d8752013c2368469071a3b7416b82e5088a162a1c6c38d1e160d8a1c6c38d009e11a42278e4487530df402783a5800e11340444299853211ca1d0c44f009d0e7e1cd8082871b0df40278007089a020a152c46d08d21604152858286c7013c2368469088a0d8a1bec451009d0d8614682ad055202a2190c345101d0b6644e8857099622c2168c091015903ce00381fb03e20212027c0f3009e11b423481530896) (q (ReplayFast.packedGroup 6 0x8ec11e8233059613cc401863508e2120c11786d9104e14142a740ed9c5e02b202ac01b014a013c02a40b7904a20ac262881680f3006c052804f16a60a0c62a4069800e02dc034836f02120dca034c39b003601a415c84c700f1037600d80a5009e054c270407986de04242298293126901a606e836f00d201e206ec007016f02dc044407982120a4c495406980f2006c027846d000e02dc0448081074a0e3c1cd8453072e0dbc10184f3214a188c1e184f100d2104412882f5019e00b42488335005e0d541938f230d3a0e0c1498cdb1c3e34fa05bc01b014a11a47a18451027e115c22a82b905ce102c06e4079803602940338079057202dc0a0813f08ae115412682e701bb03b416c40b7803601e415c8159014a013c2368007011202041c7820309e6120c22983a5072e37e4084814b0c460f0c0348231016e0f1c2ed8373058607441e08293126a1fc441083b90b9a10cc36186310cda187c64d40b788da001c044804f074a37e4229801b072e188c03483c302120ae4033831f0b8602dc1278251057e02c406e890907be133206ec01b08da001c0448df907860f241e68293126a1fc446c85cd02860cdc30540b78036013c18f85c302960f0c0038089071e019c05281530aae02dc173837304960b0c0e882ff07820a4c14a893511b2243441085cd066e145c0be90a2816f000c2ed8f3d079e3a1a03cc007016e11a47a14055931e287a00dc0550036171403c801b08da1524228804f0522232403c801b11260b3429580550986029400381670b6e1d1c31c814b04760b2a03cc01b0a560154261804f0522001c0a282e905da03744628211089e1144464816700f221642db81d90e861d1c31c84330162093433d82691016063c30240dd8036013c148853f01ba2322108c01b00aa11b42a585c50a8507ae19282ef0d6e0faa0a2c04f0522006c0a288c90b8a01520a2c01b0a56015426180a5009e0a4423680070b56173403c885903b20374462854308a2059c0a182d30b6e1d0c3a3873d0db218e421980b1049a095413482650cfa181443a82171ef9037602a804f052201e442c81d9003614ac261800700ce0934058813f02ce0b4c84e40798b56015423481cf0736136200dc05508d2006c7a1801b00aa0294027829108da01e4058825111261144225823b117a37041e2814880f3013c148801b00fe22e403c875d0746001c06e81450ae6066c3028067101623140f5821081bb013c1488893009e0a4400d84571192114445e85330999006e052804f052211b400d88c901ba0b942278449111622f42088ea9078a224c1d5814881bb001c05b80548037001c02a801b016f0e6c044401b800e013c1488167016e0ad44498251016210cc31a861b0c720b4c2e6814300aa054c16e8ea903ae093c86080c905f2019c132880b0c0a231443a841301ba0bc46c4801b106a1ebc3ae806503890ad6003804f0522059c16980550986029411f85330a5e10cc45e88c50c72019c3a38445067d02de003804f0522059c1698055098602942db87470c7210cc058825101da224a02ac43d056a103c027829106ba22f4052846d0876224c26f88c90a6602dc225813f078a22fc02a8b2b08422c8a05bc04f05220d7415a843b112610f420780a501aa02da26fc04f000e115c2e582e5011110f615a835d08da001c21d854908ae1724080443b87ce04fc20542158ba2086410a90ac856b013c148835d08da0ad2208ce0904a1103e027829106ba029423680b1029608ec449840b07ce0ad62238df90569102e128846d08ae0b7c2a1806704990f9e003808905ba036a1aec0a5009e0a441f38859089a114406d82dd112603b40a5804f0522113c464800708a2059c21986390e8e11341f3885901b60bdc45c840b098a230c16e889305a6111445f80a5047a16cc2b588c70e0a0d7445b440b809e0a441f38859089a114406d82dd11260bd422788c9000e059c1698445117e029419f872f0e8e08ec31c843287cf073c7f543c3814a013c85b8b50873f3ff401e879287230a4c45343738526219a1b7c46d1e9901a6052846d0a920354173806907c20f94624433f809e0a4445f80a508da16d42db856b0a5608f429788c70de6231433f83c285cf02940278abf05062c0215cc0a5009e2d5c1418c62856b22fc149c04f05263abc5ae42938846013c75b426b823a2bfa0b2cfef113904260038108816b249c19288e2814b029422380b50cb6013c148846d089a0f1433a88bf01d70e5c31140b5814a11b47a680a5071e196c0278291085e19cc33a88bf1696011477a8c150d4e1aac6528cdb0772263419383c71caa170a052c0b5014a2d2c5bc8c14814b02d432d804f0522029433980eb02ca22fc2118fb316c1059623683c3078e013c311832f066a3b52075c46d014a0f0c1e383c507ba02d4339801701d61dec60b40eb814a02d4339846d078a0f741e183c701d6059447e83930cb6013c5a58c1b08b23fe41b6865707ae0cfa0b2c4631e021a7c1ae832a81d711b405283c3078e19cc05a804f052222e445f835d1e0102961d884150892112c2228fb31e5e0f1c05a865b009e0a440528927117a23e43f685cd058e19cc311856d028614741c88923182e05942188519099a248408e82511e023b540588373081e182a052c65b078e02d4052804f052211b4003815301d6) (ReplayFast.packedGroup 6 0x16b45e241118292054c3788109025a1332084c435100d03c6774801a8067006c003803281d7199c00d815903423ba406fc46902a607147a340dd80fe14640a98091003a006c064cee91be102e603f851902a60b42034c01d065e01a40b28a0e816f007400d8007014b04e4041409380fe14640a9809110d501fe00d804f000e169415d82af1f950076226809300fe0ab400e801b000e04d4223810c80ff007400d804f026a024c06a82d5051d01f617b82fb051d00f60278d44803b02dc226846d01920072019c2db09c9007603e807f089a114c08e845506de00741f283e3022e00f200ec01d08a611a4226807d023a019c39c809308aa013c223897109aa15941b7803300fe029445588b110ae131c0ae8b2120020f7c58c40a581261154027844712e20dbc2998871126a05bc576841d15c501f600e804f000e02942238455012601f44b8802f01010296052807d889a115403e4033803a113405c880701be114c08e8aff08aa024c1cf80310066039205cc45500fe0074226801b009e001c223845301260434156828f05ee02e457f811d0a66037c41540b9873e042405c407f889a01fc229892680ff007422688a3009e11b423485ab0a92111c03f881f01ba0474033873908aa024c48e897110ca13540b784c715ce08fc5f740dd803a113403f881f088e11b42d58549009e001c07580dd0126115401889710f3e0202075c9190036013c003815302223ab430a888505560abc422892302ae15ac5e8407f888e11b400e844d0b56152403f80df023a03740198d0c81bf019c84f40dd923211b42d585491146013c06e88bd0ae23214607823b1655037623685ab0a92006c07e807c80ff006c0038f6a803b01fc049801d04e600b40278007088e11544b8808080ff02dc06f80dd00fd037e00e804f0142111c756809281bb114c236844d0a920074198801b000e194c28287831dc6111c22a8663021a028c1c384cd0186052409688951162228444c87750fb1030e46a892712121fb43ba88e880ff114c236844d0a92047403f40a58186039203fc491003a006c027846d000e11a4223845501260434156828f0146047c17b831f0a4a3c642d2839b070e13cc03f84bd0532325a00ec453012601540a9801d018602940ff81a506de1134198838f0036013c236800708d215242238455021a0e7c7828f15099a04740ac85631dc60e1c25e8da300fe2c5c5928db5163d0296061801d009e00dc0528d40818700c4049407d873e2bfa03dc39f04d5007605b844d003a01ec1cf814700fa00ec198801b01ce054c06e80c300f20dbc0108149058204b412d840913662c6c5858adb047205fc40787cf068211743054021903e1e4c01088d481bb11b4064c4530a91030e1cf8a08803b113400e8455073d007600e803b141102de02a8092816b01542a440a585ee0bec14780938036001c2238455022501fe23484bd020e06ea03cd0190f0d01a62a08a430a82284c50340558bf200c602782f505f20a3a00dc04f014a006c0a58069039e00c41c7805505ce08ec03c83dd1b6203aa03cc0790296029400d805505ce08ec0348031071e073c027846d0662188c6d883e11bf20f0a03cc14b014a006c02a82e7047601a4018838f039e013c19a807880ab01a4018807f071e073c0a5801b009e015419a844d01aa08c403ccdaf01d5015600d804f00620e5c311806900fa01fc1c781cf02960e6c22680d505ba0eb42128039091e015432c8078806301a400d804f00620cbc311809305ba02dc05a80c307fa0324860824f0076019c02a8491068a01e2061c007016e04fc04180930036013c018832f0c4603740a580cf04d200b458a817f1bf6015205ac093016e04fc1f384c3016208c400d804f00620cbc3118069039e052c3ef88cf0ca20b1409883dd0c723aa43a3852b0b8a16dc05a40b780d2024c16e801b009e00c4197862301ba052c126867b00ce09a401d849100aa01e40bf83208127052c00d804f00620cbc3118069039e029404982e7047622740b283dd089e111406188b1114e0b142b880f10e1618e41c987470b69024e0a580a5027e03541fe83f1088a133411e8390806303740a5801b014a001c018817f00aa024c118823b05ce04fc342802f0105024e0a58069039e33ca018c069000e054c05b80310cf611e409f8da6806302dc03481f302120cd40e7814b0036029434282e7047605c43c386490dae051412a8067115a104c0b3805501be068c018861d00f21d6c2f7809308fd059e0a2814b014a006c05b806903e6042434282e70476073c0b8864f0bfa0cd406e8019001e3db4013808b07f1051606e801b016e01a40f981090d0a0b9c0a580a50476073c0b8864d0cd23bf43c38335009e054c6a081a7003207342448623115a1a8c32884070c5504261398e32816f052c00d80a5021202dc26181450f9e0b140b38231047608f416582e70c7203543a3844f0b6e20aa0b3c007028a020c0458109016e0cd406e8069039e052c00d804f100e059c1738a7f0c46194430783dd00aa00bc067416780d2073c0a5801b009e11b40588251049a05c484185c500ce193c3118e290a8505160a5801b014a04fc22882e7081608ec40340b780d2006c15c80db04e2115c05b410980d2052c00d80a502a60bcc17a82f703b20b740a082e50572201c3e780b7040a))) (q (q (ReplayFast.packedGroup 6 0x4be5b29011171104b65a58b53025708f4084411d87ba35ea084c18119f5018e5ad8b4d00c604245968b3d02332d641e78017022e19ac7ff8950822f2d648088b4a82132d6c0318b4d021204465968b55020e118a084c61116822cd45c28b63043212745d98a26820f0dd46cd8105807e0082080c61116a1018e00383031aa603745ad8b4d165a2d5459e83751ff23f8437283c70cd21c6c6588ef316960cd411e8e7d041e018c198854b0a7103fe0bf80fd847a33ea07dc17f19f503061e380c10d3903ce6a38f3902d903c618e84931e7503ae1168cfd07b214a206fc3df0c05037600390be81b71a243728ed50c8e1b5c1e390b11a85033e3448ed50c8e0f1c6a1820f213503261e78017043241dc32240c387be377205cc3e1047636da030c0070602038400583d91a7e372403080ac816f0d4477140b589ee155c07d849104ce02ea054c34b1f91028e003830107b2362c69f90d1071a12bc28d83fd0861026e7a78e6881270d340324091a1ca3c447028e6880ff00c435d4077847a34b44a8820f0c9e414c0b54073833e073403b834e80d303847b840679cd6019c6fd40659cd637ec032806783fe099c0d3406587f635ea02acef10dea3a02029c54b0061014617c8d0e809f083c1e3909a807b0dfc6f7403b800e3b7a019ca4b018d00c66528c9f06523e5c0ba402f869638da016c03b0ca61242010c0071a210076873821d0a961ca200dc36d066a1a62003c01d0036013c003802108a2111404840218042007400d8007066600b409c80b70a1a00bc0fa8df1006236ac75482850ade014c283811f015e0aac6a880728063006c07280310a0d00b60108033003611b4003803d00aa019c03f8139016e044c016844900ca01443294065803a006c286806508da14ac2a483e705ba15bc261824d052a0acc05880930b9e028c05480790fbe238c459856d0369015601e8021003611b402a85470a8609a4170824d089236f202ac01d0036001c02a8069026e0222034c05505ba0b941a14055807a008402a834304d215cc20840558036001c272403d88da00f403480550a8e0d0c00e801b009e115c22489710a1901a601e801d0036013c23681330dde3aa44b884490a8500f603480310066007400d80e7009e02e409c81590a1a0b5c4b880db099e0a8c147810509860a54155803d00aa13b4058852b0126173c05180a900f221dc3ef88e3101e026c41b40a9803a006c07389070fce21fc40b809b107d028e00d80e70fda249c4428845103e026e0a1812b05a6097c0f28e168127007448188df124601e620281ea807b130c00d802108520074199803301ce11b46d585490caa199c2b18dfd043a14140d5828708860464314862d0d6a19c403c84cd003a0ccc1848257007a088203cc01d113a225417788a2807b08fc11e8adc804300f4051802102b202e2034c04f00f90086051803d00ce024c2768685013600ec00e832f0036013c09c850d12e21114214839f00d2133401082eb00f1024e051803d00ce007400d804f08da024c28680b905ae25c406d84cf088a033c05a409b814600f404d80a9090602e600e801b009e001c23481390106143416b897101b6112472240a980ce00740c88564813700d401e8067015215940498567014600cc00e801b009e11b4234850d012e026c16b82a312e23c640ed852708923d8c6a584be815300f4051801d0036013c23484830272143404d82d712e2403c0ed40a38036001c05181390225028e225803d088a019c00e801b08da001c234810b019e028c12680a90892152426c84d302b207dc39c803b05fe048c6f840a9803a001c08080a3803600f422280cf000e042c00e806708da0bdc041850d03b2019416e82e50a920e7c2b1856501520f64019801b009e11a428380a2815300cc00e801b009e11a48178df11c42028e1c384bf0c8613c4083859106ee2c42048c0910225024e00d846d026a04ec03dc24d0bf501960a982b700ca158201ec01b007a024c07f8445089201ea049c0930036001c08984570036024c003811308da02a405184510a8502a600d8093000e04d408940a38126094400d8007022611441a14093803600f400e804f000e03f4082809192e2022201ec01b009e02a403f803d1d5a0b6c09d844500f501fe00d80071f9500ce048803308ae1124049403380661144051403388da00cc03f80a30066006c23684510615028e027800700360244051810b05761694049803308da1114097807a8147013c7a040938036013c003810d02260aec14740918066007400d800705ea0bdc0488093014601ec22281130a3e022203dc46d019e150c128807a8147006c003844905b6044a03dc46d01761a1403d40938276006a048c01b027600cc049801b08da001c051810b021a0b540484093809e0bcc2d282f7003611b400385250142042c0868bcf01230b6c222807f8a8e0d0a029c01b000e0284085810d179e024a019c01d0036054c048807f0a3203240198153012201fc28c80528127111406a4053815a00bc05b4033809e024c2d3807f0a32054c04880330aae014c00e831f08d203c41c380df01e612f2019c0b900fe1464797831f003a0cbc02780930b4e14140a9809100ce006c33380dd01d600e424790c704063c2c25882ff027600cc1f380e10802030c0a48111099a04b40b288b10212) (ReplayFast.packedGroup 6 0x50e00e80ff02862cb2117ccb51fda3bba003c0071a1508860038dce8423001c87c4203800e347a0fbc0071f8d07d60038ca883d7001c76b41e5800e34520e6c0071d1507160038e888377001c6e841b5800e359a0d5c0071a0106960038d8a832b001c6a74191800e36620b8c00708dd050e0ab80170286005c0b2c6e908c61bb434984b516a9050e5aa814316b105667678dfc82af05641e383cf003e2d620a2c3fd1af5050e1e78deb1ca104be19d8fd5206e1a341c786dd1cde3e82095cdb9028903fe5a880ff000e0c146b98b4d060a2d3c5ab839302ad03fe00e84fd07e5037e1078f94816f1bb434984b4803b2cf400e8b5a80cf0f1c37540338bee401a00ec0df003a2cb401983b1085e02dc09586890cda03fc0a186e7193e1a24336812f03023a5420e895919b61c5c0b8816500ce404408b8b7c80cf2dac5608ae5066a019a0b8c17120223b0c26b8a2e82e328840498ac082871a24336812f030203fc4ac8cdb0dce327c0d58a9316d62b9419a81b482571a2433680ff023204ac5179011144104ae344866d01fe10744ac8cdb0dce327c0bf8e9902862c9c5b040ff96da40445c840b7816e04ac07f8171083a3b8c19a819103021a2437289590bd21b5c66d8175090214c476141919dc60cd45148b7b00c233ac563417196da2dfc5c58bc10dcd04ae1ad80ff145204ac51040ff81fe001c18083d91a7e0db477082a081ff03fc5b640b78c2e02dc15283df02e2046451241719dc60cd407d8195047a2d8205bcb7f02e202dc518417196da05fc4ba83351dc505960d48a25145e059451483df03020694769406780ce1d3a0a9c34d0369046608c8e2082870f7c7e28e05076904b61b68d3e80672cb400e814302e204b40c881ab0dce327c0198cd30d1219b45b28e0b171100ce11e815314420fc401941ab81f608f43738b65093e2d820c8c19102a603ec1ad8a29144228bc6668a0283230c6465b4171803a2cb40a18171170204ac5b1417180da00720a1cb2702e2050c096cb85025a2d8a0a1c00703221a2437385e9194a1c5c71b833506a2288451283d5047a0c9c69f83931b32050c1c4419182fe003c71b83d5066a1a242ff8647005240340b0417180da2d8c07f80b7144d045e1ef8bc10d763b0a083c00706023b5a06fcb5b003a2cb406f8107022e2d4c0c08b5909962d2a08bc0070762373c3738ca5022e0d6c0d54117822e287a083c1070039045e3738c9f02e1037e5ad801d165a041c5938191022e38841e381bb12b219a480880df16c106ee65d8b7c835709841678b4e822f064408b812d169506460038b271b9e0ec43738261169e09245ab4117945e03fc5b541079c762d42034c3ed07a5018e00383011a2900765a6801d16b500c623186ad12b2336c3728cb1083a0dd480b8ef3064a3b0a00ec00700c6045c1d8801d16921bcc0b38b3f08c61ab41de90f9150100765968063022e041c00e8031083a1b9434481670c7a17a45bd89730302083c74a8ac503221bac0348a2482330f1c605403197162dfc0c0833b12ea2db200ec01d083a1a244ac866d19b6059c5b0823d0dd639f476180fb078e083c1f18a25015a0384562401d96fe0f7c4e089bf08e21b9c0ca8ca50e2e0cd419c83370656386c1c78b8f003a2e347fc83cf079a371c2f8854b0e4a00c411b8554820f2cb4031811702322d7420e86e50d122564231863d196217a466d86ad077a06ac083819103023af40d781b5066a3bcc1b68375151106ae4ac8cdb0d1217a437286d7196218f40c88a1f036a0cd4779836d16a606044b98ebd1d2a11fc10781af09b606ac06d84650979064631e817f03223a641d08b64836b05f419841ab802e015476a806915950696297855f133504665ae895919b6063c34485e90dca18f408c8505143e06460bf80fb0b26376474c8621046e090c14f822103be26ec4dc8d34831f40040bec3dd1d8505c60bf8e99169505be4f38b5882cf0f7c1524117822e2d6a083c463020e2e1a0b2ccd31451057619e8cc28017001c005414382ba28b208bcb3d02861a2433681171659057664e8175039e05e47e18fd70b56152c29b4153847a09145604143965a2d44003830509f611bc080c15319562a0a031c10100c62cb4118814282a70ddc2848e9b1e01050e59e86e7193e334c5a9413b86ee010c2cf410180c604045a68b5b165a050c11883b1167a1b9c2318717020e2d3c130813a82872cb40a1815282b3005c1874153802e2d640a5c3cf061d050e0a98b5482773a8c018410196b62d3459e806302962cb4080814316a20c1409d4157800e0fbc6548a8282a713e42cc8bc905aa33120a5c2511c9e2d42098c20f0b25018e5ad8063167a04c4596814b02a62dbc5af83df047a3bbc373895919f6056c6528cdb191e41c4195415382ae13e409d8467169e0f7c37389590e2e336c0a98b4a82972d340a58157969e0f7c5ac8b4b079e0864811414b969e052c5a54153847a416438c414b89f2007c5e483c704f240820a3ca0b169d05165bd8b7d16c208644b94131969a2cb408081310276050e5a5812d16b104c61828b8316c60dd411e86e5113633ec658838b02f205fc7798131144d04ee0038f25169e2d2c5aa8b57047a1b941ba839319f632c475a83ef02f23bcc50f8a8302630cd46fe412d843208f4777406380c62d6c59e812d1659)) (q (ReplayFast.packedGroup 6 0xace2ad8aac855b2a9455489fd15620d342f58fc9155e333453d42a5954a2aa44fe85eb0302132c55742a38602013c0a8405387be08f4373805300550a667748e5d1a31079627e81e48407297400f8a60832f30ec00f8c3680b3175430080050dfa0de40d884ab12fe016410c819682df0c0c24a80dd040605ba130c49709fa16e48408260852b0e4c2ef429387264322143c3ed20010a1660f8e9515dd0a06280834b065909f619a8ce484e338ec608415b87be056c3934027804e2532135c0010bbe3f9c31042478dc6091c710415b8d8619b435d8c9f1d32056c73e42618b7213f424b85a90b05097600b8c1084b70114647425584622fb2124c04512d5091e1e384c080c713f4031424386f225f211bc30301b908be00286af0779088600a896a843730ec61b8ff71825030673180c10bb50856777815b19f508160c88c2483c7400c24041a58406298a0c7c3c7076618620bec415071e33ba0b2c165155d05ce00985d90bee05fc19e853d21e611020b7cc2f202230b20b2c01f1555055e10c8d1c82a71bfc372414b802e30920a3c01700262a8a098cc0b16b904ae6ab9038820f010c54140ff847e32f205ac00f12d5028e7098463071e33740be833280cf0ddc4b1406180be12fa027c03f001500ee27d803a8057372c373402786da019c69f401d967a03fc1d880a3003a14ac013802b085e013c59680b503021b9c64f8061169641444ac8cdb0cd21b9c64f8b5d1d860f740838e0b046235ec55f4107959644240ba4061816a1b9431e86e7193e06040d4814702ea05cc083814b083a0a440308992820f0b244dd89b916da2dac510841d08ea376c1a282570436077c6758246816b2cdc5c48b8b16ca086420e86e51dde256431e823106c2336c56383bb07ba35ec0988a28809f03fc01580270146013c00e8107025602d20a5cb91094628c2095c95919b604ac0a98b5c82571b9431e8b4b16b2128c50f4107803a013c05180ff004e00ac05a8301165e2cec3738959193e336c0a98a1d1c7a08ec55d8f2100160e3c01f8e12816b2cdc5c48b8b16ca08643728eef12b217d4118836119b62b1c0a98f551f9228a406b833502fe003c014402b809e00740158107165a060405a86e7169e046664f8ca50b72125c0ba81730462073c6818e5709b102d627e80630169041e0518b528057013c00e83010ab6007402780a3004e13f40318b53165a1b9c64f802b1f560ffc0c7402b8dca18f40c081a516962d647e484a3066a28ac4b48a2c804f03fc00e852b009e028c27b81e3023214145a98b2d03021b9c4ac8c9f0dba336c013810716962d7420e8c0b1d860f1c201831f21220cd432b827d050212040ba802b04ba1342030c20508ea287a013c4f70a0a14ac5a7802700c20592013c181143e003c1a280268233018c1108b53165a04643738ca5193e2d3c5a5905100c2055c564411982de2d540c086e70dca17dc64f863d169e334c0b9812b02320b241198a2d137a052a0f1c01d014613dc5a98b2d0dce1b7464f8181045e063a0d2c6e7193e063e5a59051157d05be36e86e682cb0604373895919f61b7466d823102ca302c76183c707ba0c7c0c7854682cb2dfc5678101171d055e70d83e1157d009e373896b0bee1b740218029004e11fc2408f7d1f1a35e20a5c181001e0d1423a80290b2a120420981e30429051e5b08b7d144a36e4251411996d228845b38345023104ae0c08b4f179604661c98f5681530dac35485dc81472cb407f801d009e028c0548b4b16b2086437281190c7a04c2054c0a30602069438f83d9071a12bc86840a3860213f42ad8063165a028c05480b5969e118c3568b5516ae0e4c0c88cdf150502a64ac86690dca18f40548bb3028e37641088e48814702d43738ca501463b8c55f833520622d3a08ccb5d0232287a080c3931bc502d65d9834b016903fe00e804f0be62d42027c01d01fe0404027815702562cc45bb8b7316be2dd466682190dca25645618eef0c7a336c11884a31d860474511412b82ca005c0a582370dca1a240958cb11f6234c41af8f688297005c0b7814a82af040407f804f003a13dc0ab8b3116ee2dcc5af81810dca1b9c4ac86d7193e336c8288ec315860f741178b6f19a608c42a38d7b0a963a0c511422f9f92090c0c7c33520a9055e00e810101fe013c5968b5d083a05bc37289590c7a336c5a9818112e6055c75e8ec307ba0a7c0c084630d5a0ef43738c9f09ee141476d8cfb03be08c40d985490cba16ac3388a7501b105be20e86e708c6327c35683bd02de063c1179051169508be1088a76831f0844543416f9e420e3c0828e1282cb0ec439d89e71671013e0278b4c826305fc23940cf8aae13dc121404f820203fc00e804f16ba10740b7404f965a005c0b2813116ba10742ab804f21ce3f5c19a8179019d013e2ab84f716962d5c5a786eb009e08ba098cb5d0dca118c605863d19ba0f1c0c7909b0262287a121cf2107fe42920a5c14b172105c666d8e1f212104060808b4c828f280c5178efd1441050e002853482230e4c0a64101803a2cb45a884ff060a04040b840ff969a2cb40a180ff0222051a0abc01714163fe437386e516c20f1c64f863d196241444b98e65158a083c7388a24828f005c5a98157002e051a0abd085191d044608880ff81fe055c59642398676281211bc14b1711) (ReplayFast.packedGroup 6 0x8ce2f18e791bd9086e0b5878902d9085e6f58314819705ac065816c80ff0784161829704be01fa10ac0231735084e1ee8ca684073f6c23141ed9602329c57d41e79a2e05b20f2c94b08c507562d684f4834b0ddc21f4073860601cc005419789ee3f6201ec015007905be0f684b282cb0bd422d416184e62d120adc14720bd041e0228106829b07cc136402382aa008a097c015062d04460088b7081fb09d420c40ed89f63e9a064c3ed1b8102de211857880cb108c0544033847a3bbc65e84f519f6085c10982c7030a1ae2011c02300660c1400980171c76036a011c0330026005c01180ec8067019405b803300cb0c140d24033830200cc0118065049200740258007184a032407e8c4881930444622833b03020464097863f0d1a0ddc0b0831504d62a9a032cc33042209fc5534061860a07d2019c14d00c20c1406480650066305c0c0833b02221a8c60d855b183d0536138806081db081455340c980c2032400b80131c7603b2064cc13046601840a6806502de30440218501043901960328061029a032418281f51541032618280c90a023cc4608804106ee167a06dc1f5154502de0118033188101960308aef1c9e304a030c0231829015620f802680470184009805500460194000830103ea06d400e815b083e2ac414a82b280cb0154180802300660184009800f03ea0a94156406180460a8c02ac055001e005c01180330596051c52a8061016e2bc2030c32301c20d4c782405580aa09fc551896b008a0adc00e405583aa060413f8055141605cc187801d078e0f3c0b28ee9041e36e46a1405583aa06040118055047633ea02ac1d504fe036c1088a7b00aa27f41a38cc3061e0f1c1e7816480ab008c0c08033004201940258335003a12844f78ab1155608f402a84951dda2abc0b2820f0b32352c03040db83aa060413f803315e62a9402380db03520d5c52b800b068e204206dcaa5030207d423580e11e0a0cd406d8197061d036e24d80db043507560198c2704fe00cc0ea817313060c3c00e8af7078e0f3c5548c51023e3ba400f8dc9041e313452d837514210756019827f1552084461a409380862632011c023060e0aec01180930066305c0b7c18101620644550804312a2279432781b1050a018c60c402384ba0534049802313aa30440ea83e102de05cc28981e7154200741b681c914a50756609823306060604058804312a2279432781b1050a079460c409381260c040c88aa10026069612480c9836a0072049cc11012605cc00e814d02de2bbc55080c905a6294a0b9c01704b505be009827e829b00cc60b40c983ea025c3c6838f0299024e01980c90026003c0b7817304220c0415c809313f905ce0b783010192004c0fa8aa482df0b2c06440ed858231aa064c0c9032209fc55040c99822091c06482bf003903261bb8043083e3d9c79f83c7183a007c15a40b78476085203fc66103a900ce01981c500fd01660218a7a806700cc03f80538096001a019c03300fe0adc0a3403380fe03b416780530066039c02c8c2304f605fc0218cf7000a36342f1864f0d42073c5788175011708c466b40598ad20844551804300b22544614866b02dd00ce03f80b702fe012c0648c33067a05cc553808b06da2844779820f0d1a00cc87f40c98422069455340b780fe012c06480b7067a0c3c66183c7079e05cc0b2808b1dd20db41078a10819305fc18182110192069455780dd15563b041ba8cc31ff203ec3768335078e08f42528ab0834b010c03340b781ce02dc552830f078e3ba4344820f0c8e164a05bc56900860ddc02c81970fb5014e52a81a514b20c3c1e383cf14c2080c02984630dd202dc53141a594b2295c10889fd00860c0c83d8a5d092a03740d28a611cb64042167cc1101da01fc52982d3059d022e0bf811f1b8a01bc0d7808b14da3762169c2b7154205ce0218172859f01fc15fcc1302a30c0c0da40ed80fe03b46128c1102a2010c13dc2b7154505460258021184605442f08af107c208ec2e986be8393012c08f907c82a32544327813304f639b406940ed80fe03b413f82b7154d03b615f807f03920c3c1e383cf02a20b3c00f80531306118c34486e50d2619b437c80ed15f212d457f40ed8266038407680d285a3047c6e442cf955e025c774902f046a038c68d4151808605420e4c07f0096002c01081c9056e2a920e4c04d00860ddc846819709360722162c0e119f1065e1e383cf032d0afe03f827f15420ade08f827c84ff010c4b5427d809610ac09c810c84f704cc6fd827d0bc909ae1e38eea839306c40e44247982608ce1088aa082972a9c1088c3280ff0adc03f814b0a023cc415b807f02960c140fa81468297004c0a5830103ea2a9a0e4c38b039220f20a1c21d02862aaa10ec0050d5e0ddc1de8e9b0fb505ee182800a80ff00741628013001e01fc18082471c46002a03fc01d058a0afc167815b083e005c0008c2f13b2051c0118cab00fe30b410c8295185616e410e8c29129a3f8c3758eef04d610e41b8827f04f60f2c119817b0d0d08761cd821c80ff13f420f8557052a30ac2dc8f2b0a8a0f74118807f0e4d0b3e16282cb802e308c1088146825b01144bd8005078e1abc20f8045025a0da2162c25b00390b061088ab4857f0adc00b82bb802630440c88aa0857307d453d42b78492007215accc71831)))) (q (q (q (ReplayFast.packedGroup 6 0xb9c6214027860206d439d8ba10602002c01f80268697088c437434782d6058410d4345963a192c63c433986860c0419c434386860d06180834086870c0400581b5007e01545ae4341801600fc173433f8662305219cc1b503ea312c5a88aa706f2116219bcc891516094c518433398a6075460b43318c962bd2113c4f9044d0cbe0218212865b011c83e42bf892a432a068c0d1057d0c860ce8776848f0554123419d833a398218ec011061d0c36231869f06520c344b3431b805e308a18cd07f1829026e04d8c1e852b32d47ee8294862f04bc3524255843218ca07cc6250cd203e2115c20f022103e666d828308423e1c106825501f106360c6834708c61a2437286930c8e1b5c8194201892a0802092c22b02490c56532825315650c2e099810a844f089c1bd4309999e14ea178c39319bd08062ce820085df005c4c142ed95f2337c53d402b87be32ec777850b00550bae1c1871e85d3011402a42e7883a009a032c39300c9063e3558625031d0b860218aa080a30a3c154805085b3111c6f842d3812e00d206cc9590cd20a0c1068fe901b10b3e1f08690858f044c6ac810c807b0f3c01e42b98726118c356901682e315ac0b840a980860034054401b80362e9214bc1f5151d006e00d82b9052d0ab600882ac85732e7418281f5151e056c0218377000a3f3a156c33d0dce32941948e93042d0a5e5d28ba1052e0404569429797420a5c00d8b9d055a32d41ee82c4855b2de45964297852e2e92152c35509150a5e00d8b9d146a0e4c095401b80362e9212ec3f709dd006e00d825c850f011400e401b8036010c0c88a8e85030f5407088ae80370f5469f801b063d09765d08393060206d400e804504b909fe0218a8e84bb107c2ef4253801a25aa10fc0050d861abc1a58e150b0e0f741c7821e848f003c18181b51912007210fc3b706360d9a0f6c3c71ffd06a6021822082af01144a840df808627f2007c02f001e2e8205ace5f0215003e017800f03da29640d58aa7008602d2007c02f1742007401781ed008a2f6452c8157004605fc0078c47085e312c14880050bc2108c14187310cd215d44c98ccb0c6616340d480df1891050e1ad81ed0606002c01f8c11028606541108aa0828707b40a18b4a843b0c0c4d141ed860606d40f68143003a1a243258abf094207545ad421386f20a820f6c15102862cf2033c04300cd078600a830e823b08c408e414386b6050a0a5c0151ebd050e6448143008a019c01783230295075633690e283a70acc11e8c4883630f1c6e4418183c219920a1c02f1849021e043824e820708c46d5402f805e0fd484340d1802e0054546402f81a200ba07fc043156103b60218a948193010c551406985fa076a01dc1b1172500be01d8c1f00762bbc0648069007600bc60d803b01da01140218b4b039a2a82076c03b182201a407682451c7e308408180ff12d5040e109900081db2f4c01dc0c900762bfc01d80ed00d2040c0e28c69005e2d6c6178423008a0b4c4c68cc715622ea48628c5a82070c0c28086110502008c6178ba900e607d407f8ab10086050a01dc03b01da08f4034810321d607b2081c3030a021844140802315f22bc4569807303ea0a942318a7b0d261ab40218e9c807703b403481c51c7e00bc081803b030203fc181896b03ea041a0c0c073059e007201dc1030076126414380ff047a33ec344896b02f225e40838fcd0039040e1298c2a81ff004413f40ed97c62b7411f825117be38fc5f285ad0aba07145f28b3d05220a0c4d040b7802a0872034c0c9016e2bbc5e98c1f048a305c60d80ed1c76308403485ad09ea307205bc0ed00a6040c07680b718c22d5c71d825d18c502de08181d301fe02dc17040ff85b22afa05bc0ff18aa2d4c14180b681ff08f477780ff19f6083c0bc818102d613820e9ce3b01d9040e5ef8add01da2f8c11f806d1c760752076c1c501da0c8c6088b4b08c6328c12340ed81da2bec0e280ed15fe2b74081823d157e2bc457b8afd05b20c0c280846319c21ab41ee83c5057210541de4103847a2afc65e82831602008c0818ad281db03b45ef81c5055a008c3258ba481db0714076821f03a60b845f141d381da087c11f81d5047e074c17385ad16a613d45ac4253858e2d320eac1d517c9087e10f8be305ce2d6a10fc56904a6074e11f8cd119f625643738eef04be184c64f829721b638640e981d105ce26dc10f427f842209fa173c04512d60844325815a84a72f845ed8bd5167a1404022899d07ba08441e28253152a10546dd41038422040a170cb5b18d208ec6be42ad96ae318c1568c6085b32bbc57f8b01050616b421180d885a70ef465686ae80cf005403342cf847e03fc77790930506086463342cb86ee1162163c0e70b8630c405b8c1083ab2f6c5f181d517c108ce0068232858734f467e8fb707ae365c2be86bc85830a0c105866912b10ab614180fe85474124156428585460a12081c10319f90afe5cb801315310aee008827e84db09b413f42b5847a0ace67d8e791ddd09c61388a45001a2a62156ca55001e2e72124ce0d0491040e0818020854b00bc2eb8a7d001a2832151c011002a27fa142ca67001a2ad2081c3d71b2e08b408180ae84ff27f400a8a5484e30044138427b802a2a52138c01513f509b60068aa284bb0a0c668425b839a0072124ce53172d) (ReplayFast.packedGroup 6 0xafc0048e030b460212027c02d000e013c0608fb7033e08b427c8007019903560ec813d0101032e0cf819d1a1a343c87f80ca819b003c0638c2f047a3c441ef81d5078e1c7484a404f9f6e06640cf84f9033a155c0278f2b0b7215141f484450b35031e15a8c5b02ba298a027c557054900b6003804f005a016c060819d015e028441484eb1bce301a02dc19d019a17046a381691a9205b2016c04f00b600b400381d30b720334057800f0d1209e473a866d1bc100b601680c7056a3192063c5b9019a067462c80af13de02845ac882909d6379a016c3cf1e22031c1878011002a298c5588fbf033e00b40e083350622316a063c5b9018e02bc066c09f1f85031e2dc8497033a017c050882909b213ac1c78de71be6344c7f840af8b7213f424b8e8504c205b2050c19d05ae0c840a684bb02d1016e0038c2500b630b204fc19d03b2075c6a381e680b70acc37386e512b208c411e86db185e13f42dc811900b615140bc854b02d6083c288404f809e30cc61d8007184632bc32589e707ba2bcc20a841f169e012c0508cf880ab012c185813307a1013e003804f03a601541598b79046208ec11e8c6516b62bfc2bf8cae80ab30946178c2b185a08f41c98ce2809f013c04f8055188a0e4c373812b0662329452c80e1064e067c8334055809e027c02a8c5f079e0c3c008801514be433c556405589fa12547638009056608c411d805515fa2de41c98b591b5604cc1ee80cd19da1054050409f89fa12547638009000e30946158393013e08c411d8af1015e0f746eb8e1b169a1a740998cdb019a383c050c1331b7a043414580a1064102be27e85bb0a91027e1c9819d000e430c0e08d47019202bc04f8af0815f04f412580d501a60f74136894e809f14ac00384630c9600840278c5f188a315c1e7837512ce3ffc188807912c1013e00380210dd21aa40278c43001e0cc41c98cdf033e03841698aa6809f001c3738ca508c60acc118804f08ce015462c80919c36270c15c83b31ffd015637286db09fa0f3c65789e707ba10542a385490a9616f447f850f041e16341908588809f015462c804f1385015623184fd033a0f3c65783dd0a8e15242a585bd11fe083c0b68e75036e013c15d895080431ba4354864b184a30ac5788cb505260acc1ee81031699003e6128c4302ba2962003c0071c76003c01080ae801f008402a80070046003c18081b505d22cb202ac02100aa001c0118b9e8043008418081b501223052010c2b5018e0c040da8021189232245ad40e5847a3d6461d8c3503aa430c38e8d470d9a0f741f18af31af60b7c2f240c780420154060c2b5187900860c8800700aa0084060821d1865030618080070ab6008402a8c330286031c6218c450662310452c86e509ba3f2436b80c0818f015407e80218602015417480eb028600840da803f06a9030619a8594815f085400340a98516379c6a38c3880ab015460a8055060206d4048c2e9169501560c88301036a0152031cafb07260bb202ac0070046018c5968107004601545d0406380c6041c0e9809100aa2d6a031c0070602156c0548063000d02a608384630d5a02a402a8c43154e0bc462240a995062d541788b56813f0f84060405f85e608a41904007860207d40034027996e05b436f8cbe800f001c1ea831f005e009c1ac80070be6017c013c007004e0f5465b836d005e07145278dc9013e0d1422c8b4e813f001c65b83d5063e0714083833506da1b9c4a68ca5082a3552043c43f0e6a18ca013c191004d017e036830100bd009e013800707aa00bc0438359063d021e013800700da0c042f9805f813e06d41ea88af0152039409f83f101aa18bc0434027800e0f540178301038a07d400e8107196e0c7c1b68335004e02bc1ee86e7129a329419484231789009e00383d5063e0c040fa81c5005e388419a8cb706da041c140801d00da017c1ee894d0dce108c6528026815f031c20a894c81530be4457812704de02ba013c329004d017e00383d51a7e0db4063841508520a1c4a6402798f2324c64a8ccd1639001e07c80270936001c02f833f01f2009c24d800700be03c4079864b14f602a458040f39542010c0794027804e06440f5812d154d07ae013819106822acc096c0130086323a07ecb27186503e619c834c80cb0db438f405f81e201941808343189630544ac8669036a017c5a8820f0c6503ce1738c208153010c17340a3827a034a02fc16d0602002c0da805f068d019607e8241033a028c078830101e6002c0da803f0152312c52c8aa7188a2d440068064815307ac119841d058202a450f8a5f01f2094a054c00d015204b41c98b5685831074556848d155e2a0c11182538d560a4a119cab314ca0d445ae41eb9542294c1a88b4a81e70c0424981eb09ce140c07985c703b23f0a07ec24101e20c045528c3314ae003409680eb836a2d3a051c3d919fa3b8c7db871f045a03ac25b80fc800f001c05180f104a6050c18081b5020e0b0457a8c1514b208cc55342c1820e0b9a129c0f1060206d40a18c4b020e0cda051c0070602094c0da90850146192c57c40a3814631ea129cb250c963202003c301164e001c528803f069a03c418a81b501e20b0452c8253154d0b061a3820f069e0b041aaca8304a6287a1a8c00d02590d3e6448b4a862b2944003803f06290d36003803f18ba)) (q (ReplayFast.packedGroup 6 0x4d4578408598523094551832f186100f601e8021013e02140d48aa6813f319c6238aaf01370ddc021841d1bbd021601080851ae22aca01ec007007a027c6358143020a026a04fc03d000e30b40108007184a308c5518c31083a050c0a88a550b860d2c5a6403d800e30b4003803d1821017e02a81330096017c050828f01020bdc16a8eca80ab03346de403d814e00840038c2518621074065809f12b2192c159822300aa00f4578409f800e30940108c31083a02dc04f80cd15e1027e20e90cd1e7a30ac1c7809f1e39033609984450bca0b62065cc31083a170c32040b78042001c61880b704f2017c05082230e123364147869d185e2bc41258cd6816f36f46b68af1025208ec16740a7800e2a8c0038021184a30a461880c90425018e02180b6805b07d45584021805a0efc010402d8042140418290ef004200bc01680630a020714003830501d607d408380cd002a323a016c021005e00b4031cc130c96109c579402d80421b9c652819d005a017c0318e8f1bce0f740cc832902d20cd40fe848e805b00840168007019608a472380631d5610b4053858508ae043a031c00700421a2433684630d5a1a4c3738c9f0a020c1407580dd1f7e07d421381cb00c63654739833502962a82065c50102d639d406e8e8f07e2032a06ec0eb055a297c06e8a1e81d72d3461580dd808a0a52016c501060a0b0a010c02d0042305204dc28512d500b601680dd0042026c60c82370632050c18e8a52813727bc0a88b4a805b00840168c12812304dc283402d805a037401080eb182e0cec5028c1b012204ec550409186763e247e6822d02f23074048809a81d7016c60d8b790726040465a8b4b02562bbc1ee82c514a500b6010802d1825039604b8234805b008406e802d183200ac60b402d81ba00842318c1902ba294c73a822d183a0c6401640dd8042001c60840218042084401080eb01ba050c08280e512d503ae06e80071849039600a8011140103760108211004203740a181050442028a06ec021060607d40108143000e032406e8077800e09b403b8c2e81bb001c0108303036a050c10e826d154630a41218b4c815f09b44b540a383ca27f2019c3770065024627e80908067010c019404f845a39c405e4033802a04bc2ea402d995e0c447ff832512b500ae19d8a0b12de00040194021804230cc016802b0146013c0108007186a308c61e8c3b0dee039452b4005801a0012051c4fd004200ac24a80071866308c0518cfd1f6e08b42cc81b9037e148c2ac85530b7a160c6f38003169d028e0038021184630cc0158c3b079e028c57990c521f60c3a051c007004200b461a8c23186630ec1e78caf04060f7452b85811af6083c6504085879e078202acf8902d6001c578858104363e140b08273083500f6118827900a90086016802b0042013c24d8569000e009401e80dc809f13e47db822d0b32148c63a8348807b1b9c34486e50c96329464f86dd0cda0ccc65886db1bfe34c419d803d041e013c0c48185031602146248c47047a153427a8e7b040e0a9c23d408587ba0f7c64d8aff2212298a027c33b1d32120423f8c4918ca101c10583cf1cfe33d414e8186807b05540b581791d32312463290d7002a3d2a010c4fd005612540168025004200f4107822d044a1a24372864b0cda1b6c027817902d2351c7ce85bd0b061634042896f03160f740518af514b2092c6bd40a3993639fc1188afd1af62982042cc511cfe3102027c6e70dba14ac2b48cfb0c420464118804f1a620cec4b7847f07ba13248378d7b18be311452f83cf0405013e37286db0d1219b46288c41189e0f3c73f863b041607444b3829d1ac500f6010816b02f214ac2b486e70c9633ec31081190462013c0428c408043001c613803d044a192c159802115e208c40bc818b02d229540518d46807b05ac0bc8021800e0084373402b807a00ac01680c11f6e05e467e81af045a13e461a8c370dce1ba436e86ed015e136c21b8829039e1882057c4a708fa1634847403d805600b401e4091867616e404882311a0615141ee854b1e6637fa048c1751b6e19241ee86d703c500f67db8179045a00f42b48cfb0dce1a24231864b046208f4048811906662bfc19d896f02220f746bd8a6281231b9c36e804f188a310c22f8c40809f18840e78cfb0462013c042c6e70dba118c698833b12de044423f83dd099241bc6bd8a5e809f1b9c6528af716f2335c5a9403d9f6e05e400386e7015e008608c8020805700ac016804f0dce1b9464f86db010a001c61a8c3b186600f461e8a931b9a3e9452b8af3041e038487f8c06810b001c611402b805a013c04880eb09861b9c6528569005500ce18883b3198d00ae012802b189231040198c46805700ac6298c6518b60cec042402b847a34140158c5081d7001c06ec0af0dcd02460168090815f30bc6128bc1184d013e027852b000e1ba43548463004a30ec61b8c3313ba308c1e784e906ea259c7ff8311082e0d9c325811a809f00b4048804f015d024600380210122311411c8c4081231b946588091189e317c62b8375079e33d2048c09104723132048c6e7194a024423140cd955a08e4554403d954a30ec61b8c33007a308a042c3cf0621013e3738689023219b40bc8f9f02d500b60ce802d09f233f47db822d033e013c24a85991a8e148c2d7848501ba) (ReplayFast.packedGroup 6 0x3bba051c3df114a08f40b38b0c81230c1400d8303162603bc02e4075860a0c0c12280b31149017e182801d002e0c0402280f317421544612401780be12b40e7801680bf017c145809080bf03940e1830100e9006e25681cf0602002404b80170036017c05180f101ea04dc04184471ad903d604b81c3046903c616b829b051d017e182800903ae076402f82ff02463b64016401b839e005c2358009004603c400d85b903ae076417f8de7049a048c0c1810a81e30c0c5cf4017803a03c41828301004a01140798c2515ea05dc00b8ba081e70a44182842f0602107c4608b790b8503c618283010606011460a8c1115de2e6c609841f002e339a075c26904ce0b4a06fc00905ba0b7c04040dd97aa3b445c940d983f637a2066c59d037e08a409082bc819709bc139816a818f099434540bf9a8e3efa03fc1b51679007e1e383cf003e2f82031c02500022eac4ac8cdb00fe2e846058ec3078e0f84569800700022e740318b7903522cb41688a8e80ff0004182800700fe25ac0fa815a80ff011412d827e80c700045ce8a3505460cf47f985b0804b02fc011800100c62e8400d89c70646009424b84c30ad21b9c4ac8ca519b6031c5d484fd0b72046403f82310476340c2a28ad307ba0cac39383bb071e007420a84d9083638c40c981d704ee147a03fc6e7193e32f403f8eee818f256433486e7193e08f41ef8cd11d3239f464e8181061101fe03f8c9c80c7140418280230002001c5ce8063052d02fe0118569017e00040a18007054625ac108827e817b02f44b540c180022e7205fc001173e008c61f40bd87be0c3205cc3930f35000e59e800317a9029e1be8070814b32e422a8080814712b405281f1014502960ed82f3038e028e1c28dbe814311ac16e82e305ca43a4041409f81c20b4a045c0071739021634486471e023b541b6833502b101de0bf833d0456164a03ac3850391017e019842e80bb1b9c67d8ca5193e05e464e8dfd039e0cd4789404f81ea0b6c7d64047851600aa01ec1b7017e076a019c049012e0e6c052402d808e3dba015c2ff1a8e02fa010c2ff036e02fa007cdeb15d10006010800f000e0c6c000400f800e008460880070042003c7ac80010c962bc4182803d001500860008061005600840168032807b00f43738ca5009e08c41278cfb027a05e42f28d251bf5013e6bd80d307ba01d419483351cd500ce6108aa105962d2a016c001060a07d40168001038a0084231864b0d5a2c0453d81a5157d00b60078001007a1a2433685e900020c140198e77002a00b201ec25d07ee292a007c00f000e00f4608400f807a00041828021000e06d4007403d80020c140fa802b000e041c15d8c8e80671a2433685e912d639dc07f402b93220002007cb4d0b8600840038c310002192c6688af1185e0fdc12e84ff082a0362002c01512a100060158007184a000467e80050382310c1ba8c150042312c116864b08b22bd45a890ff035603840078c32805700840008cfd000a0704116800708c600ac6088c21183210744f78cc7007a2d2a015c021000233f400281c10066256466d8fb703f208b4325804f00ba09cc0d6814301c22be457b802b15e5017687f80ad078e3bdc098404f804200044ac869b000e30c404f841d19a215d42bb8c2f09ee05c2019c00119fa00140e0822d1cea001c0198c111832294c4f7815d1696367460940338042000467e8005038208b40cb8e750066031c10880c08067008467e81c1045a065c7db8179000e30c4617841d047a05d40ea864d0d8619a41dc820d078e3ba42e14005800a000467e81af045a001c5538033184900160008cfd035e08b4003808b083a0014608805d15410016000805f011610747db8cfd03f206bc116800518160f1c0568273035a0384027805d80860282027c64b14f50016000805f0116107467e8021000e309c04280c9000a3d640a18d471846045c61784f7009e30ac02e81f6809f43341c98af11c5a0f1c0274005800e2a8c52a8077000a13dc3618e1f017902861de8377062d017e000822d1cea001c045841d00be30445508285008608ba02fc001045a39d4045841d1f6e05e401080a10146010c083810501be2a9419e80b900be29ea051c007045a39d420e80a10576028c20e822e814308b473a800715462954064800500ee1b0c70f909a811733f40d7822d0042001c6188033156500f60f68ee8800300f405380cb0002305405081c11eb63f340bc8f89041e070486284630d122bd434f85e90cda18cc5a8811f009208d46ce81ff18660bfc0ba8165011502860508001188e3054065803d0042310c2c783751886001c32586e512da116457a86db035e2d440b6811f1b3a083c61985150362003a000c0cb014200f4000841d019a279c60e40cd9f12083c20e90c513ce2bf423186891dde337433682311d8618cc1ee8dab16b1000620e83c100020c64375400188c6337437486a90dca32c4344841d0dd6192c4f38ec3079a27ac62c8375198e405c000831303aa046a065c03d014e02840108c4b18ce0f3c0658c5d1f9a05e47c4820f0382008461090c516020c7453281431f7e30fc62a833b041204746fa40cb89d2361420a8b5d016f047c02485ed1a31029e11481bd02d902860038c25004230c420e8c2d007a256404f82231821027e13c8007004230442e1864b0a0e))) (q (q (ReplayFast.packedGroup 6 0x8c01280011735005600c8033006203b41108015005e014c4b582711eb2006c56e83e1006a033401581371ada10547a4857b071e2fdc0ec850c806b0a24023401b9eb2012c09980e101a6179411883dd1baa048401582f7029e092c163808902fa2fe200ac053002a07145f94015805e0ddc00a8035006e300474f86a50c02006c5ff80390172292201cc04b1eb23efc05f80a9035e04dc05a4037802a0ddc02d898117fd00d675583c71bdd00ce01981c5153500ce018802f00a62a64076896b04e202f47ac8a9f00662a7465a810107ba0b1453c403389fa014c54c84950b720804015828b0b0638c42cc841513ce2f82018c05301a203b44b5402f82a22f5a016d0dd12d5009e1f089668033012408f81390a0e043422383a9005a3ba40138dc50032012408f8139021a111415b850700fa11dc0e68447009a039c147805105f20abc05881911b5606d4377838507b6093c0ed849b0a0a14ac2618069005e01e43e08701124900be3d9870111c100b615b811f009200b4223844b0a0e35140b28088805b0adc0174027804e0bcc0168d19051602da016c0270896141c16b844700920222013c049004e0ac40168133018e0bfc69080d8805b047c09c80170a0e09f40284027802e009c08f90ff005a00cc687865505fa0be40e38227051e00c2019c11f00920c2c155827d051d00b60dd8ee9039a0f6a013c11f0092009c0868137005a06dc11280cb21fd00b60138d19023e01240868137002e04cc02882890322073404c8cfd05fe089401640278896111c283802702da3d6c31381f4804f112c28384450856005c00081cd023e01240e081bd051e0bd469d8dab1e36343c1e3820f045a009c5f040318272141a017cd19055202da016c3db1dd1009e5ec8bdd1e2e2f92006cbdd17be2a5482d80131b72058c10c8be1004e2f6c0068bd708c61ab41784027935a25940328bd48043039c319903d041e009c5c9400d809a00bc5ec80ed005a2e4c0398a41001a00845e98151000500b61238bd2804300bc10f8bd880370cec34c40198012065200bc00903e9002e0058009802e3d641818021060a005c00080310292100400c846b0012119c01982e505c60b5c00d8447005a246a019c097003200240a08080806312b404b801900120282016c58b02261bca010c009012e008406a80198032005a010c097002e00240108081027a0062010c01b012e115401080df01a5008601e80168037025c00b80091972020c1718019836e37940104017803200b400d8017060a013404b8cb9006a3bec01985b9006210bc379876e806700d400d802d1972075c00480970106119c269803701d603141698033034d00de01680970012020c00c846b030500c600e84c3060a0c0418185b9099e0a4421786f3118224b42e18ce90c463f445ca8beb00622fc201ac01b005a32e40ec8009012e020c00c846b00ba01ea00cc02d0036130c00b830506020c0c0268019012e32e401c8add080209440a488fb114a1dac1d1808f0c0e1cf435a80351252133c48f860d006e2fa411f8bfc806f2f4c853836506c500d616685b70b6a0e5411f816717d500ce01b8487006900b61cd801b802e0c1423583030012119c02780e101c6025c02f801b071e020c17181db049a0bec0f8823508ae1144146844b0b1615243798032803700b400b804f01c2017c04b80e30012013400c80830eca0b8c0ed824d03ba07cc00d889f011a2064238825921721822016c447009e005c182805f08aa038c235846700de0074022806b1dea1fcc3558625005a045407b827900e2114c2c5407199d22f4a016c301065a00b43e2838501d2070c16b88c080df0024773406b883e2f62027c097009d01a63dd870f1209013e1808303006e0d4c0348037006a1e040358017060a0c040048467009a0064244807500de01c4053811f038612e41ed8599085e013a03ac035006e12240d080690f0201ac19a8017060a0c04026836d07b60e1409282ff00ea43fc11a820f035e037203ac30508d600242338019009e10bc22585990b5e0202027c305009e1bcc49689310f2e02543b7406b806a00dc00b8305060211ac181804d003240bc0558a3f06a61224290808500d63dfc21786f3125a24c43cb890f10921dbc0f483af00e902161828009009a029c15f842f0de623bc49689310f2e243c3b783a703de01d6131840d1aed01a6034805f80121182019c1491235005e0198017060a0c046088c1517362de4042801d078e0b42019c097002e002402f8033014a05141d6809e80d30bd40344033804a00cc00e80f30066007403a8173060a081203ac3051741017e00b8039812e002407082d3007211443c78082807335ec0cd85e480370c04181809d06a600e200bc01b002e0176235805d01d602ea02ec27504ee0b4a00dc30506061004128801b00ea006c182825115ea0c14181840100ba2c1456b823d004632f47778b1d12b209e4141820f19b60a6400e405d87be028c452802309c5006e57f830504a20c0c20080170036017463b8bc30476042464881a301c60b4a02ec30107c2229411d8bb905de31c200dc3050606017200bc3050606006c2008251002e2bfc02f805d991a31f411d805c80bf0c0c61e83e1114a08ec60f401780be0c1400d801704a20c0c200830100ea02440518b0515ae2c3c11e808504d6) (ReplayFast.packedGroup 5 0x140038013001e0cf45204013800600045f0400f879e085a006c0030002002c7bd80068007000c5c9800900360042005c0090022000c005801b1725002e000800d007e002c076400d92d600340038307002e056a006c017000209ec003400984220544002800700ce32245414005800a0022003c005000e00260018ba100022f62003c00700060022003c00700020c04174807e801303045ea40078006001c5c94003801a000c00480c9001e02ba001c0150012000c011801303522a84559898d020e256407d8cdb046208ec761857f00b1004e00a800f0012000c01189fd01362992007c0030012003c009800905c1004e00a8003001200644ac81430022041c009805907c2009c11d85d2802704cc012801301a500660018009001d00560188005184a002401c400f806a25aa004c003000e005400480030046003c61889590032336c5a684211f0e0f745a6800300461ba436486890cda30c460885bf04aa32f42bb8c2d046216ac7d1400f801e00560028c250012001400e80050d1217a4323846313c20134001805701f637642c98d07053e077c12b82c90bce197c60a81b3047608640c68af5188e310403b80cf0021002600280091892005400ec01714b1005600280030d1217a40bf8e9918290026004800f82aa2de40174009809a30bc007800901b5003e00186890bd229540bf8e99182100360038003801a000c00789cf00ae2f7400a8be5003a256466d8c0b0542384c7618439073a100c69786b1070225aa00ec021000700145ec801d00062f4c59e82831fc62f8400f8a9500820f6469f836d010e40747158cc1041e063a00fc00d05d62f72001c00317a500765f28155003a0ba420f800d17ba2f5400f86ea80430064076400f800a2f62006c00517b200345ea84630d5a06440298a95167a0de480e400d800a003454a8bd916f200ca006c155060e00ac01d800d001e00441bf85b1066a0e645ef400f86fe003c374868902a616c437686470952057c12f816e801b013424d84c3001a2f4a009c23120b1004601b8b9f00222a94009802c80232f5c0038bd7006e00840088bba804300dc010802e8023118c00080171476004400c8157166500e60498aa6806b0004003815a806300140038bd88043406c611400580c200140008021151e06a4045402180c2001401a8007028d00160308005060a06d459e8bd300da2f84344866d004200c2002c00517a900de0008bd6800b118c0028a94806b323c01f817a8067006459e40319c762f92017c019003900ae124801701a100160218004804b006402a401b8002018c5cd401580360054029801b17ce00640d48a968037)) (q (ReplayFast.packedGroup 1 0x8b40bc8013078e02b406b80cb0052086c2fa909b0d2e030c5f1401380060004004801100162904003833d001a085a007c00d0006000400580090022) (ReplayFast.packedGroup 0 0x1c00280090022002c0018001001a003c520833d1f6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28223 : (runProg 6 (evenMask 217) (s28223,get4 s28223 0) p28223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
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
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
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
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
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
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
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
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h71 h73 h74 h83 h85 h89 h101 h111 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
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
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s28223 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4258,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1245 96),Z6724,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2239 u108 108),(R Z7614 u83 83),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3372⟩,⟨⟨(R u71 (R Z347 u67 67) 71),Z4442,(R u71 (R Z347 u67 67) 71),(R u71 (R Z347 u67 67) 71)⟩,⟨Z1479,(R Z6933 u83 83),Z1479,Z1479⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7726 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3616⟩,⟨⟨Z652,Z4638,Z652,Z652⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7342 u21 21) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2936 113),Z3823⟩,⟨⟨Z993,Z5070,Z993,Z993⟩,⟨Z1950,Z7468,Z1950,Z1950⟩,Z3152,Z4062⟩⟩,⟨⟨⟨Z161,Z4294,Z161,Z161⟩,⟨(R Z1330 u10 10),(R Z6782 u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2314,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2314,Z2314⟩,Z3439⟩,⟨⟨(R u74 Z497 74),Z4486,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1531 32),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2750,Z3651⟩,⟨⟨(R u74 Z703 74),Z4682,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1763 u66 66) u114 114),Z7379,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R Z2993 u114 114),Z3860⟩,⟨⟨Z1034,Z5662,Z1034,Z1034⟩,⟨(R u48 Z2038 48),(R (R Z7505 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3205 u110 110) u128 128),Z4122⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4342,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1377,(R (R (R Z6806 u21 21) u83 83) u85 85),Z1377,Z1377⟩,⟨(R u48 Z2363 48),(R (R Z7667 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3491⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4536,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),(R Z7296 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2786 u114 114),Z3704⟩,⟨⟨(R u111 (R u71 Z770 71) 111),Z4726,(R u111 (R u71 Z770 71) 111),(R u111 (R u71 Z770 71) 111)⟩,⟨Z1825,(R Z7416 u83 83),Z1825,Z1825⟩,Z3035,Z3882⟩,⟨⟨Z1140,Z6347,Z1140,Z1140⟩,⟨(R Z2133 u73 73),Z7535,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3252,Z4168⟩⟩,⟨⟨⟨Z282,Z4390,Z282,Z282⟩,⟨(R u32 Z1426 32),(R (R Z6826 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R Z7683 u21 21) u85 85),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3540⟩,⟨⟨(R u74 Z593 74),Z4584,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1605 96),(R Z7323 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2864,Z3763⟩,⟨⟨(R Z907 u50 50),Z4916,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u37 Z1880 37),(R Z7435 u89 89),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z3100 u128 128),Z4012⟩,⟨⟨(R u32 Z1206 32),(R (R Z6467 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2204,(R (R (R Z7575 u21 21) u83 83) u85 85),Z2204,Z2204⟩,Z3323,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4268,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1278 u9 9) u57 57),(R (R Z6767 u21 21) u85 85),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2249 48),(R Z7627 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3394⟩,⟨⟨(R u71 (R Z352 u67 67) 71),Z4452,(R u71 (R Z352 u67 67) 71),(R u71 (R Z352 u67 67) 71)⟩,⟨Z1502,Z6941,Z1502,Z1502⟩,⟨Z2674,Z7753,Z2674,Z2674⟩,Z3620⟩,⟨⟨Z659,Z4650,Z659,Z659⟩,⟨Z1723,(R Z7349 u89 89),Z1723,Z1723⟩,Z2959,Z3830⟩,⟨⟨Z998,Z5176,Z998,Z998⟩,⟨(R (R (R Z1974 u101 101) u104 104) u110 110),Z7476,(R (R (R Z1974 u101 101) u104 104) u110 110),(R (R (R Z1974 u101 101) u104 104) u110 110)⟩,Z3156,Z4078⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4306,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u74 Z1350 74),Z6787,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u111 Z2334 111),(R (R Z7647 u21 21) u85 85),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3451⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4496,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1546 96),(R (R Z6976 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2757 u50 50) u53 53),Z3665⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7395,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R Z2998 u114 114),Z3868⟩,⟨⟨(R Z1038 u83 83),(R Z5977 u83 83),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u48 Z2045 48),(R (R Z7510 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3210 u110 110) u128 128),Z4136⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4352,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1396,(R Z6811 u83 83),Z1396,Z1396⟩,⟨(R u112 (R u111 Z2430 111) 112),(R (R Z7671 u21 21) u85 85),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3498⟩,⟨⟨Z548,Z4550,Z548,Z548⟩,⟨(R u32 Z1577 32),Z7303,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2797,Z3716⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4734,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1843,(R Z7422 u83 83),Z1843,Z1843⟩,(R Z3051 u115 115),Z3886⟩,⟨⟨(R Z1144 u85 85),(R Z6357 u89 89),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2138,Z7551,Z2138,Z2138⟩,(R u111 Z3256 111),Z4178⟩⟩,⟨⟨⟨Z289,Z4404,Z289,Z289⟩,⟨(R u96 Z1445 96),(R Z6830 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2517 113),(R (R Z7687 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3559⟩,⟨⟨Z621,Z4598,Z621,Z621⟩,⟨(R u32 Z1629 32),(R Z7329 u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2870,Z3769⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4924,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),(R Z7440 u89 89),(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,Z3105,Z4026⟩,⟨⟨(R u32 Z1216 32),(R (R Z6481 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2212 u47 47),(R (R Z7579 u83 83) u89 89),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3328,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4276,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1309,Z6772,Z1309,Z1309⟩,⟨(R u48 Z2260 48),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3424⟩,⟨⟨(R Z377 u7 7),Z4468,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6949,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7785,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3637⟩,⟨⟨(R Z669 u73 73),Z4658,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1733 u33 33) u50 50),Z7357,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R Z2968 u50 50) u57 57),Z3847⟩,⟨⟨Z1011,Z5271,Z1011,Z1011⟩,⟨(R u37 Z1978 37),Z7487,(R u37 Z1978 37),(R u37 Z1978 37)⟩,Z3179,Z4090⟩⟩,⟨⟨⟨Z186,Z4318,Z186,Z186⟩,⟨Z1360,Z6792,Z1360,Z1360⟩,⟨(R u48 Z2349 48),(R (R Z7651 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3460⟩,⟨⟨Z512,Z4510,Z512,Z512⟩,⟨(R u96 Z1556 96),(R (R Z6980 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2774,Z3672⟩,⟨⟨(R (R Z749 u7 7) u47 47),Z4700,(R (R Z749 u7 7) u47 47),(R (R Z749 u7 7) u47 47)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7401,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3009,Z3872⟩,⟨⟨Z1114,(R (R Z6245 u21 21) u85 85),Z1114,Z1114⟩,⟨Z2083,(R Z7515 u89 89),Z2083,Z2083⟩,Z3233,Z4150⟩⟩,⟨⟨⟨Z259,Z4366,Z259,Z259⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z6816 u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R Z7675 u21 21) u85 85),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3506⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4562,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1581 32),(R Z7307 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2823,Z3737⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4748,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1860,(R (R Z7427 u21 21) u85 85),Z1860,Z1860⟩,Z3075,Z3980⟩,⟨⟨Z1155,(R Z6425 u83 83),Z1155,Z1155⟩,⟨(R Z2162 u10 10),Z7566,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u48 (R u32 Z3283 32) 48),Z4194⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4418,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1452 96),Z6870,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2628,(R Z7695 u89 89),Z2628,Z2628⟩,Z3566⟩,⟨⟨Z634,Z4606,Z634,Z634⟩,⟨(R u32 Z1642 32),(R (R Z7333 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2890 u104 104) u128 128),Z3793⟩,⟨⟨(R Z958 u51 51),Z4935,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u37 Z1927 37),Z7446,(R u37 Z1927 37),(R u37 Z1927 37)⟩,Z3121,Z4044⟩,⟨⟨(R u96 Z1229 96),Z6533,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u111 Z2228 111),(R (R Z7587 u83 83) u89 89),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3337,Z4234⟩⟩⟩,⟨⟨⟨⟨Z141,Z4284,Z141,Z141⟩,⟨Z1316,Z6777,Z1316,Z1316⟩,⟨(R u37 Z2303 37),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u37 Z2303 37),(R u37 Z2303 37)⟩,Z3433⟩,⟨⟨(R u71 Z382 71),Z4478,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u32 Z1521 32),(R Z6961 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R Z2731 u85 85) u101 101),Z3644⟩,⟨⟨(R Z694 u10 10),Z4674,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1749,Z7366,Z1749,Z1749⟩,Z2984,Z3854⟩,⟨⟨Z1028,Z5398,Z1028,Z1028⟩,⟨(R u71 Z2022 71),(R Z7497 u83 83),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3189,Z4106⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4332,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1371,Z6796,Z1371,Z1371⟩,⟨(R u48 Z2359 48),(R (R Z7656 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3465⟩,⟨⟨Z531,Z4522,Z531,Z531⟩,⟨(R u96 Z1560 96),Z7027,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2781 u114 114),Z3697⟩,⟨⟨(R u111 (R u71 Z765 71) 111),Z4710,(R u111 (R u71 Z765 71) 111),(R u111 (R u71 Z765 71) 111)⟩,⟨Z1820,Z7408,Z1820,Z1820⟩,(R (R Z3023 u51 51) u57 57),Z3877⟩,⟨⟨Z1134,(R Z6305 u89 89),Z1134,Z1134⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7520 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3248,Z4158⟩⟩,⟨⟨⟨Z272,Z4378,Z272,Z272⟩,⟨(R u32 Z1418 32),(R (R Z6822 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u111 Z2453 111),(R (R Z7679 u21 21) u85 85),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3527⟩,⟨⟨(R Z586 u10 10),Z4570,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1601 96),Z7316,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2839 u115 115),Z3759⟩,⟨⟨Z895,Z4904,Z895,Z895⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7431 u21 21) u85 85),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3082,Z3998⟩,⟨⟨(R u71 Z1194 71),(R (R Z6455 u21 21) u85 85),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u74 Z2182 74),(R (R (R Z7571 u21 21) u83 83) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3319,Z4206⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4432,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1466,(R Z6919 u83 83),Z1466,Z1466⟩,⟨Z2648,(R Z7704 u89 89),Z2648,Z2648⟩,Z3595⟩,⟨⟨(R Z644 u9 9),Z4626,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1648 96),(R (R Z7338 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2924 113),Z3810⟩,⟨⟨Z989,Z5044,Z989,Z989⟩,⟨(R u37 Z1934 37),Z7454,(R u37 Z1934 37),(R u37 Z1934 37)⟩,Z3132,Z4054⟩,⟨⟨(R u96 Z1238 96),Z6715,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u111 Z2232 111),(R Z7595 u83 83),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3353,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4262,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z1247 96),Z6764,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2243 48),(R Z7616 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3375⟩,⟨⟨(R u71 (R Z348 u67 67) 71),Z4444,(R u71 (R Z348 u67 67) 71),(R u71 (R Z348 u67 67) 71)⟩,⟨Z1485,(R (R Z6934 u21 21) u85 85),Z1485,Z1485⟩,⟨Z2671,(R Z7730 u89 89),Z2671,Z2671⟩,Z3617⟩,⟨⟨Z653,Z4642,Z653,Z653⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7343 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2942 u89 89),Z3826⟩,⟨⟨Z995,Z5071,Z995,Z995⟩,⟨Z1969,Z7469,Z1969,Z1969⟩,Z3153,Z4066⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4296,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z1333 u10 10),Z6783,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u37 Z2315 37),(R (R Z7643 u21 21) u85 85),(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3445⟩,⟨⟨(R u74 Z498 74),Z4490,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1532 32),(R (R Z6972 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2754,Z3660⟩,⟨⟨Z705,Z4686,Z705,Z705⟩,⟨Z1765,Z7381,Z1765,Z1765⟩,(R Z2994 u114 114),Z3861⟩,⟨⟨Z1035,Z5666,Z1035,Z1035⟩,⟨(R u48 Z2039 48),(R (R Z7506 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3206 u128 128),Z4124⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4344,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1378,(R (R Z6807 u83 83) u89 89),Z1378,Z1378⟩,⟨(R u48 Z2364 48),(R (R Z7668 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3493⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4538,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),Z7297,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2787,Z3706⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4730,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1826,(R Z7417 u83 83),Z1826,Z1826⟩,(R Z3046 u115 115),Z3883⟩,⟨⟨Z1141,(R Z6349 u83 83),Z1141,Z1141⟩,⟨(R Z2134 u73 73),Z7537,(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R u111 Z3253 111),Z4170⟩⟩,⟨⟨⟨Z283,Z4394,Z283,Z283⟩,⟨(R u32 Z1432 32),(R (R Z6827 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z7684 u21 21) u85 85),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3553⟩,⟨⟨(R u74 Z605 74),Z4586,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1606 96),(R Z7325 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2865,Z3764⟩,⟨⟨(R Z908 u50 50),Z4919,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u37 Z1886 37),(R Z7437 u89 89),(R u37 Z1886 37),(R u37 Z1886 37)⟩,(R (R Z3101 u108 108) u128 128),Z4016⟩,⟨⟨(R u32 Z1210 32),(R (R Z6469 u21 21) u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2205,(R (R (R Z7576 u21 21) u83 83) u85 85),Z2205,Z2205⟩,Z3325,Z4218⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4270,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R (R Z1279 u9 9) u57 57),(R Z6768 u89 89),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2253 48),(R Z7629 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3395⟩,⟨⟨Z353,Z4454,Z353,Z353⟩,⟨Z1508,Z6945,Z1508,Z1508⟩,⟨(R (R Z2675 u114 114) u115 115),Z7754,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3632⟩,⟨⟨(R Z665 u73 73),Z4652,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1725,(R Z7351 u89 89),Z1725,Z1725⟩,Z2962,Z3831⟩,⟨⟨Z999,Z5235,Z999,Z999⟩,⟨(R (R Z1975 u101 101) u110 110),Z7478,(R (R Z1975 u101 101) u110 110),(R (R Z1975 u101 101) u110 110)⟩,Z3157,Z4080⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4310,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R u74 Z1352 74),Z6788,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u111 Z2337 111),(R (R Z7648 u21 21) u85 85),(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3452⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4498,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),(R (R Z6977 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2759 u50 50) u53 53),Z3666⟩,⟨⟨(R (R Z746 u7 7) u47 47),Z4694,(R (R Z746 u7 7) u47 47),(R (R Z746 u7 7) u47 47)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7397,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2999,Z3869⟩,⟨⟨(R Z1039 u83 83),(R (R Z5981 u21 21) u85 85),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u48 Z2047 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3211,Z4142⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4354,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1405,(R Z6812 u83 83),Z1405,Z1405⟩,⟨(R u112 (R u111 Z2431 111) 112),(R (R Z7672 u21 21) u85 85),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3500⟩,⟨⟨Z557,Z4554,Z557,Z557⟩,⟨(R u32 Z1578 32),Z7304,(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2807,Z3719⟩,⟨⟨Z830,Z4738,Z830,Z830⟩,⟨Z1847,(R (R (R Z7423 u21 21) u85 85) u89 89),Z1847,Z1847⟩,Z3052,Z3974⟩,⟨⟨(R Z1145 u85 85),(R Z6359 u89 89),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2139,Z7555,Z2139,Z2139⟩,(R Z3259 u128 128),Z4182⟩⟩,⟨⟨⟨Z293,Z4406,Z293,Z293⟩,⟨(R u96 Z1446 96),(R Z6833 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2518 113),(R Z7688 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3560⟩,⟨⟨Z622,Z4600,Z622,Z622⟩,⟨(R u32 Z1630 32),(R Z7330 u83 83),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z2873,Z3771⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4926,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),(R Z7441 u89 89),(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,Z3108,Z4028⟩,⟨⟨(R u32 Z1218 32),(R (R Z6483 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2214 u47 47),(R (R Z7581 u83 83) u89 89),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3331,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4278,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1311,Z6773,Z1311,Z1311⟩,⟨(R u48 Z2261 48),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3427⟩,⟨⟨(R Z378 u7 7),Z4470,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6954,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2708 113),Z7786,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3639⟩,⟨⟨(R Z670 u73 73),Z4666,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1735 u33 33) u50 50),Z7363,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R (R Z2970 u50 50) u57 57),Z3848⟩,⟨⟨Z1014,Z5368,Z1014,Z1014⟩,⟨(R u37 Z1989 37),(R (R (R Z7489 u21 21) u83 83) u85 85),(R u37 Z1989 37),(R u37 Z1989 37)⟩,Z3181,Z4098⟩⟩,⟨⟨⟨Z187,Z4322,Z187,Z187⟩,⟨Z1362,(R Z6793 u83 83),Z1362,Z1362⟩,⟨(R u48 Z2350 48),(R (R Z7653 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3462⟩,⟨⟨Z518,Z4514,Z518,Z518⟩,⟨(R u96 Z1557 96),(R (R Z6981 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2775,Z3675⟩,⟨⟨(R u71 Z761 71),Z4702,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7402,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3018,Z3874⟩,⟨⟨(R Z1119 u21 21),Z6287,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2084,(R Z7516 u89 89),Z2084,Z2084⟩,(R Z3234 u47 47),Z4152⟩⟩,⟨⟨⟨Z263,Z4368,Z263,Z263⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R (R Z7676 u21 21) u85 85),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3510⟩,⟨⟨(R Z563 u67 67),Z4564,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1582 32),(R (R Z7308 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2834 u115 115),Z3741⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4751,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7428 u21 21) u85 85),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3077,Z3982⟩,⟨⟨Z1166,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1166,Z1166⟩,⟨Z2170,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z2170,Z2170⟩,(R u48 (R u32 Z3284 32) 48),Z4198⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4422,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1456 96),Z6871,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2645,(R Z7698 u89 89),Z2645,Z2645⟩,Z3572⟩,⟨⟨(R Z639 u9 9),Z4614,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1643 96),(R (R Z7334 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2891 u104 104) u128 128),Z3794⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4979,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u37 Z1929 37),Z7447,(R u37 Z1929 37),(R u37 Z1929 37)⟩,(R (R Z3126 u53 53) u57 57),Z4046⟩,⟨⟨(R u96 Z1232 96),Z6535,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2229,(R Z7590 u83 83),Z2229,Z2229⟩,Z3339,Z4236⟩⟩⟩,⟨⟨⟨⟨Z158,Z4286,Z158,Z158⟩,⟨Z1325,Z6778,Z1325,Z1325⟩,⟨(R u37 Z2304 37),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u37 Z2304 37),(R u37 Z2304 37)⟩,Z3434⟩,⟨⟨(R u71 Z385 71),Z4480,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u32 Z1522 32),(R Z6964 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2734,Z3645⟩,⟨⟨Z695,Z4676,Z695,Z695⟩,⟨(R Z1759 u114 114),Z7368,(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z2985,Z3855⟩,⟨⟨Z1029,Z5409,Z1029,Z1029⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3191,Z4110⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4334,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1374,Z6797,Z1374,Z1374⟩,⟨(R u48 Z2360 48),(R (R Z7657 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3467⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4526,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z7293,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2782 u114 114),Z3699⟩,⟨⟨(R u111 Z766 111),Z4714,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1821,Z7410,Z1821,Z1821⟩,(R (R Z3025 u51 51) u57 57),Z3878⟩,⟨⟨Z1137,(R Z6307 u89 89),Z1137,Z1137⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7522,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u111 Z3249 111),Z4160⟩⟩,⟨⟨⟨Z273,Z4382,Z273,Z273⟩,⟨(R u32 Z1419 32),(R (R Z6823 u21 21) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2461 48),(R (R Z7680 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3528⟩,⟨⟨(R Z588 u10 10),Z4574,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1602 96),Z7318,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2840,Z3760⟩,⟨⟨Z897,Z4910,Z897,Z897⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7432 u21 21) u85 85),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3087,Z4002⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6457 u21 21) u85 85),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R (R Z7572 u21 21) u83 83) u85 85),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3320,Z4210⟩⟩,⟨⟨⟨(R u71 Z335 71),Z4434,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1472,(R (R Z6920 u21 21) u85 85),Z1472,Z1472⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7713 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3613⟩,⟨⟨Z646,Z4628,Z646,Z646⟩,⟨(R u96 Z1649 96),(R (R Z7339 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2927 113),Z3813⟩,⟨⟨Z990,Z5048,Z990,Z990⟩,⟨Z1937,Z7455,Z1937,Z1937⟩,Z3133,Z4056⟩,⟨⟨(R u96 Z1241 96),(R Z6718 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u111 Z2233 111),(R Z7598 u83 83),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3355,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z4264,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z1255,Z6765,Z1255,Z1255⟩,⟨(R u48 Z2247 48),(R Z7617 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3378⟩,⟨⟨(R u71 (R Z349 u67 67) 71),Z4446,(R u71 (R Z349 u67 67) 71),(R u71 (R Z349 u67 67) 71)⟩,⟨Z1489,(R Z6935 u89 89),Z1489,Z1489⟩,⟨Z2672,(R Z7732 u89 89),Z2672,Z2672⟩,Z3618⟩,⟨⟨Z654,Z4644,Z654,Z654⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7344 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2946,Z3828⟩,⟨⟨Z996,Z5158,Z996,Z996⟩,⟨(R (R (R Z1971 u101 101) u104 104) u110 110),Z7471,(R (R (R Z1971 u101 101) u104 104) u110 110),(R (R (R Z1971 u101 101) u104 104) u110 110)⟩,Z3154,Z4070⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4298,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u74 Z1347 74),Z6784,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2318 u47 47),(R (R Z7645 u21 21) u85 85),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3446⟩,⟨⟨(R u74 Z501 74),Z4492,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1534 32),(R (R Z6973 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2755 u50 50) u53 53),Z3661⟩,⟨⟨(R u74 Z714 74),Z4688,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1770,Z7391,Z1770,Z1770⟩,(R Z2996 u114 114),Z3863⟩,⟨⟨(R Z1036 u83 83),Z5800,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u48 Z2041 48),(R (R Z7508 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3207 u110 110) u128 128),Z4130⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4346,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1380,(R Z6808 u83 83),Z1380,Z1380⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z7669 u21 21) u85 85),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3495⟩,⟨⟨Z544,Z4542,Z544,Z544⟩,⟨(R u32 Z1575 32),Z7298,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2795,Z3708⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4732,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1828,(R Z7419 u83 83),Z1828,Z1828⟩,(R Z3047 u115 115),Z3884⟩,⟨⟨(R Z1142 u85 85),(R (R Z6353 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2135 u73 73),Z7538,(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R u111 Z3254 111),Z4172⟩⟩,⟨⟨⟨Z287,Z4398,Z287,Z287⟩,⟨(R u96 Z1440 96),(R (R Z6828 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2515 113),(R (R Z7685 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3555⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4588,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1607 96),(R Z7326 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2866,Z3765⟩,⟨⟨Z920,Z4921,Z920,Z920⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),(R Z7438 u89 89),(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,(R (R Z3103 u108 108) u128 128),Z4020⟩,⟨⟨(R u32 Z1212 32),(R (R Z6473 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2209,(R (R (R Z7577 u21 21) u83 83) u85 85),Z2209,Z2209⟩,Z3326,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4272,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z6769,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2254 48),(R Z7630 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3397⟩,⟨⟨(R Z374 u7 7),Z4458,(R Z374 u7 7),(R Z374 u7 7)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6946 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7780,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3633⟩,⟨⟨(R Z666 u73 73),Z4654,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1727,(R Z7352 u89 89),Z1727,Z1727⟩,Z2965,Z3832⟩,⟨⟨Z1005,Z5241,Z1005,Z1005⟩,⟨(R (R Z1976 u104 104) u110 110),Z7482,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3158,Z4082⟩⟩,⟨⟨⟨Z184,Z4312,Z184,Z184⟩,⟨(R u74 Z1353 74),Z6789,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2340,(R (R Z7649 u21 21) u85 85),Z2340,Z2340⟩,Z3454⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4502,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1548 96),(R (R Z6978 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2762,Z3668⟩,⟨⟨(R Z747 u47 47),Z4696,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R Z1812 u115 115),(R (R Z7399 u21 21) u85 85),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z3005,Z3870⟩,⟨⟨(R Z1040 u83 83),Z6005,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u48 Z2048 48),(R Z7512 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3222,Z4144⟩⟩,⟨⟨⟨Z247,Z4358,Z247,Z247⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6814 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R (R Z7673 u21 21) u85 85),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3503⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4556,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1579 32),Z7305,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2810 u51 51) u53 53),Z3721⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4744,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1848,(R (R Z7424 u21 21) u85 85),Z1848,Z1848⟩,Z3054,Z3976⟩,⟨⟨(R Z1146 u85 85),(R (R (R Z6401 u21 21) u83 83) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2141,Z7556,Z2141,Z2141⟩,(R u48 (R u32 Z3274 32) 48),Z4186⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4410,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1450 96),(R Z6837 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2519 113),(R Z7690 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3561⟩,⟨⟨Z628,Z4602,Z628,Z628⟩,⟨(R u32 Z1636 32),(R Z7331 u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2879,Z3773⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4932,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1924,(R Z7443 u89 89),Z1924,Z1924⟩,Z3109,Z4030⟩,⟨⟨(R u32 Z1219 32),(R (R Z6485 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u111 Z2226 111),(R (R Z7582 u83 83) u89 89),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3333,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4280,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1312,Z6775,Z1312,Z1312⟩,⟨Z2295,(R (R (R Z7636 u21 21) u85 85) u89 89),Z2295,Z2295⟩,Z3430⟩,⟨⟨Z379,Z4474,Z379,Z379⟩,⟨Z1519,(R (R (R Z6959 u21 21) u83 83) u85 85),Z1519,Z1519⟩,⟨(R u113 Z2712 113),Z7795,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3641⟩,⟨⟨Z671,Z4668,Z671,Z671⟩,⟨(R (R Z1736 u33 33) u50 50),Z7364,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R (R Z2971 u50 50) u57 57),Z3849⟩,⟨⟨Z1015,Z5383,Z1015,Z1015⟩,⟨(R (R Z2002 u7 7) u47 47),(R (R Z7490 u83 83) u89 89),(R (R Z2002 u7 7) u47 47),(R (R Z2002 u7 7) u47 47)⟩,Z3182,Z4102⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4326,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1368,(R (R Z6794 u21 21) u85 85),Z1368,Z1368⟩,⟨(R u48 Z2351 48),(R (R Z7654 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3463⟩,⟨⟨Z519,Z4516,Z519,Z519⟩,⟨(R u96 Z1558 96),(R Z6982 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2776,Z3680⟩,⟨⟨(R u111 Z763 111),Z4706,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1818,Z7404,Z1818,Z1818⟩,(R (R Z3020 u51 51) u57 57),Z3875⟩,⟨⟨Z1121,(R (R Z6301 u21 21) u85 85),Z1121,Z1121⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7517 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R Z3235 u47 47),Z4154⟩⟩,⟨⟨⟨Z267,Z4370,Z267,Z267⟩,⟨Z1413,(R (R Z6819 u21 21) u85 85),Z1413,Z1413⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z7677 u21 21) u85 85),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3512⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4566,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1599 96),(R Z7309 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2835 u115 115),Z3756⟩,⟨⟨Z883,Z4758,Z883,Z883⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7429 u21 21) u85 85),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3078,Z3984⟩,⟨⟨(R (R Z1172 u7 7) u21 21),(R (R (R Z6451 u21 21) u85 85) u89 89),(R (R Z1172 u7 7) u21 21),(R (R Z1172 u7 7) u21 21)⟩,⟨(R u74 Z2171 74),(R (R (R Z7568 u21 21) u83 83) u85 85),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3317,Z4202⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4426,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1457 96),Z6872,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2646,(R Z7699 u89 89),Z2646,Z2646⟩,Z3589⟩,⟨⟨(R Z640 u9 9),Z4616,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1644 96),(R (R Z7336 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2892 u104 104) u128 128),Z3799⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4985,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u37 Z1930 37),Z7450,(R u37 Z1930 37),(R u37 Z1930 37)⟩,(R (R Z3130 u53 53) u57 57),Z4050⟩,⟨⟨(R u96 Z1235 96),Z6549,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2230,(R Z7591 u83 83),Z2230,Z2230⟩,Z3351,Z4238⟩⟩⟩,⟨⟨⟨⟨Z159,Z4288,Z159,Z159⟩,⟨(R Z1328 u10 10),Z6779,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u37 Z2312 37),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3436⟩,⟨⟨Z391,Z4482,Z391,Z391⟩,⟨(R u32 Z1523 32),(R Z6967 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2748,Z3647⟩,⟨⟨(R Z697 u10 10),Z4678,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1761 u66 66) u114 114),Z7369,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z2988,Z3857⟩,⟨⟨Z1030,Z5592,Z1030,Z1030⟩,⟨(R u48 Z2032 48),(R (R Z7502 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3193,Z4114⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4336,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1375,Z6800,Z1375,Z1375⟩,⟨(R u48 Z2361 48),(R (R Z7658 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3488⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4530,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1570,(R Z7294 u83 83),Z1570,Z1570⟩,(R Z2783 u114 114),Z3701⟩,⟨⟨(R u71 Z767 71),Z4716,(R u71 Z767 71),(R u71 Z767 71)⟩,⟨Z1822,(R (R (R Z7411 u21 21) u83 83) u85 85),Z1822,Z1822⟩,Z3031,Z3880⟩,⟨⟨Z1138,Z6333,Z1138,Z1138⟩,⟨Z2110,Z7525,Z2110,Z2110⟩,Z3250,Z4162⟩⟩,⟨⟨⟨Z275,Z4384,Z275,Z275⟩,⟨(R u32 Z1420 32),(R (R Z6824 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2464 48),(R (R Z7681 u21 21) u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3530⟩,⟨⟨Z590,Z4578,Z590,Z590⟩,⟨(R u96 Z1603 96),(R (R (R Z7320 u21 21) u83 83) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2841,Z3761⟩,⟨⟨Z900,Z4911,Z900,Z900⟩,⟨(R u37 Z1873 37),(R (R Z7433 u21 21) u85 85),(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z3093,Z4006⟩,⟨⟨Z1201,(R (R Z6459 u21 21) u85 85),Z1201,Z1201⟩,⟨Z2189,(R (R (R Z7573 u21 21) u83 83) u85 85),Z2189,Z2189⟩,Z3321,Z4212⟩⟩,⟨⟨⟨(R u71 Z336 71),Z4436,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1473,Z6922,Z1473,Z1473⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7716 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3614⟩,⟨⟨Z647,Z4630,Z647,Z647⟩,⟨(R u96 Z1652 96),(R (R Z7340 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2930 113),Z3817⟩,⟨⟨Z991,Z5060,Z991,Z991⟩,⟨Z1941,Z7458,Z1941,Z1941⟩,Z3139,Z4058⟩,⟨⟨(R u96 Z1242 96),(R (R Z6719 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u111 Z2234 111),(R Z7603 u83 83),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3357,Z4250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4266,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1275 u9 9),(R Z6766 u83 83),(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2248 48),(R Z7619 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3392⟩,⟨⟨(R u71 (R Z351 u67 67) 71),Z4450,(R u71 (R Z351 u67 67) 71),(R u71 (R Z351 u67 67) 71)⟩,⟨(R Z1490 u21 21),Z6940,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2673,Z7736,Z2673,Z2673⟩,Z3619⟩,⟨⟨Z658,Z4646,Z658,Z658⟩,⟨Z1712,(R Z7346 u89 89),Z1712,Z1712⟩,Z2958,Z3829⟩,⟨⟨Z997,Z5163,Z997,Z997⟩,⟨(R (R (R Z1972 u101 101) u104 104) u110 110),Z7474,(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R (R Z1972 u101 101) u104 104) u110 110)⟩,Z3155,Z4074⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4302,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u74 Z1349 74),Z6786,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u111 Z2333 111),(R (R Z7646 u21 21) u85 85),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3447⟩,⟨⟨(R u74 Z504 74),Z4494,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1535 32),(R (R Z6975 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2756 u50 50) u53 53),Z3663⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4690,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7393,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R Z2997 u114 114),Z3866⟩,⟨⟨(R Z1037 u83 83),Z5973,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u48 Z2044 48),(R (R Z7509 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3208 u110 110) u128 128),Z4134⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4350,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1383,(R Z6809 u83 83),Z1383,Z1383⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R Z7670 u21 21) u85 85),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3496⟩,⟨⟨Z545,Z4546,Z545,Z545⟩,⟨(R u32 Z1576 32),Z7301,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2796,Z3710⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4733,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1834,(R Z7421 u83 83),Z1834,Z1834⟩,(R Z3049 u115 115),Z3885⟩,⟨⟨(R Z1143 u85 85),(R (R Z6355 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2136,Z7546,Z2136,Z2136⟩,Z3255,Z4176⟩⟩,⟨⟨⟨Z288,Z4402,Z288,Z288⟩,⟨(R u96 Z1444 96),(R Z6829 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2516 113),(R (R Z7686 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3557⟩,⟨⟨Z618,Z4594,Z618,Z618⟩,⟨(R u96 Z1608 96),(R Z7328 u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2867,Z3767⟩,⟨⟨(R Z931 u114 114),Z4922,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),(R Z7439 u89 89),(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,(R (R Z3104 u108 108) u128 128),Z4022⟩,⟨⟨(R u32 Z1215 32),(R (R Z6477 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2210 u47 47),(R (R Z7578 u83 83) u89 89),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3327,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4274,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,Z6770,Z1307,Z1307⟩,⟨(R u48 Z2259 48),(R Z7632 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3422⟩,⟨⟨(R Z375 u7 7),Z4466,(R Z375 u7 7),(R Z375 u7 7)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6947 u21 21) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7781,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3635⟩,⟨⟨(R Z667 u73 73),Z4656,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1730,Z7353,Z1730,Z1730⟩,(R (R Z2967 u50 50) u57 57),Z3842⟩,⟨⟨Z1008,Z5248,Z1008,Z1008⟩,⟨Z1977,Z7485,Z1977,Z1977⟩,Z3163,Z4086⟩⟩,⟨⟨⟨Z185,Z4314,Z185,Z185⟩,⟨(R Z1355 u89 89),Z6790,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2346 u101 101) u110 110),(R (R Z7650 u21 21) u85 85),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,Z3456⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4506,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1549 96),(R (R Z6979 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2768,Z3670⟩,⟨⟨(R (R Z748 u7 7) u47 47),Z4698,(R (R Z748 u7 7) u47 47),(R (R Z748 u7 7) u47 47)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7400 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3006,Z3871⟩,⟨⟨Z1095,(R (R Z6053 u21 21) u85 85),Z1095,Z1095⟩,⟨(R u48 Z2050 48),(R Z7513 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3232 u47 47),Z4146⟩⟩,⟨⟨⟨Z250,Z4362,Z250,Z250⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6815 u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R Z7674 u21 21) u85 85),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3505⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4558,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1580 32),Z7306,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2822,Z3735⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4746,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1854,(R (R Z7425 u21 21) u85 85),Z1854,Z1854⟩,Z3074,Z3978⟩,⟨⟨Z1148,(R (R (R Z6403 u21 21) u83 83) u85 85),Z1148,Z1148⟩,⟨Z2144,Z7562,Z2144,Z2144⟩,(R u48 (R u32 Z3280 32) 48),Z4190⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4414,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1451 96),Z6842,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7691 u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3564⟩,⟨⟨Z632,Z4604,Z632,Z632⟩,⟨(R u32 Z1639 32),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R (R Z2887 u104 104) u128 128),Z3774⟩,⟨⟨Z941,Z4934,Z941,Z941⟩,⟨(R u37 Z1925 37),Z7444,(R u37 Z1925 37),(R u37 Z1925 37)⟩,Z3115,Z4032⟩,⟨⟨(R u32 Z1221 32),(R (R Z6489 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u111 Z2227 111),(R (R Z7584 u83 83) u89 89),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3335,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4282,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1314,Z6776,Z1314,Z1314⟩,⟨(R u37 Z2300 37),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u37 Z2300 37),(R u37 Z2300 37)⟩,Z3432⟩,⟨⟨(R u71 Z380 71),Z4476,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u32 Z1520 32),(R (R Z6960 u83 83) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2718 113),Z7835,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3642⟩,⟨⟨(R Z692 u10 10),Z4670,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1737 u33 33) u50 50),Z7365,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2973,Z3852⟩,⟨⟨Z1027,Z5385,Z1027,Z1027⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z7491 u83 83),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3184,Z4104⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4330,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1369,(R Z6795 u89 89),Z1369,Z1369⟩,⟨(R u48 Z2352 48),(R (R Z7655 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3464⟩,⟨⟨Z522,Z4518,Z522,Z522⟩,⟨(R u96 Z1559 96),Z7022,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2780,Z3684⟩,⟨⟨(R u71 Z764 71),Z4708,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1819,Z7405,Z1819,Z1819⟩,(R (R Z3021 u51 51) u57 57),Z3876⟩,⟨⟨Z1133,(R (R Z6303 u21 21) u85 85),Z1133,Z1133⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7518 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3236 u47 47),Z4156⟩⟩,⟨⟨⟨Z269,Z4374,Z269,Z269⟩,⟨(R u32 Z1414 32),(R (R Z6820 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z7678 u21 21) u85 85),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3515⟩,⟨⟨Z565,Z4568,Z565,Z565⟩,⟨(R u96 Z1600 96),Z7311,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2836 u115 115),Z3758⟩,⟨⟨Z894,Z4760,Z894,Z894⟩,⟨(R Z1867 u104 104),(R (R Z7430 u21 21) u85 85),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3080,Z3986⟩,⟨⟨(R u71 Z1184 71),(R (R Z6453 u21 21) u85 85),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u74 Z2172 74),(R (R (R Z7569 u21 21) u83 83) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3318,Z4204⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4430,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1458 96),Z6917,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2647,(R Z7703 u89 89),Z2647,Z2647⟩,Z3591⟩,⟨⟨(R Z643 u9 9),Z4618,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1645 96),(R (R Z7337 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2921 113),Z3800⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4999,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u37 Z1931 37),Z7452,(R u37 Z1931 37),(R u37 Z1931 37)⟩,(R (R Z3131 u53 53) u57 57),Z4052⟩,⟨⟨(R u96 Z1236 96),Z6561,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2231,(R Z7593 u83 83),Z2231,Z2231⟩,Z3352,Z4242⟩⟩⟩,⟨⟨⟨⟨Z160,Z4290,Z160,Z160⟩,⟨Z1329,(R (R Z6781 u21 21) u85 85),Z1329,Z1329⟩,⟨(R u37 Z2313 37),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3437⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4484,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1530 32),(R Z6969 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2749,Z3649⟩,⟨⟨(R u74 Z702 74),Z4680,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1762 u66 66) u114 114),Z7378,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z2991,Z3859⟩,⟨⟨Z1031,Z5611,Z1031,Z1031⟩,⟨(R u48 Z2035 48),(R (R Z7503 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3202,Z4118⟩⟩,⟨⟨⟨Z194,Z4338,Z194,Z194⟩,⟨Z1376,Z6804,Z1376,Z1376⟩,⟨(R u48 Z2362 48),(R (R Z7659 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3489⟩,⟨⟨(R Z535 u9 9),Z4534,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1572,(R (R Z7295 u21 21) u85 85),Z1572,Z1572⟩,(R Z2785 u114 114),Z3703⟩,⟨⟨(R u111 (R u71 Z768 71) 111),Z4718,(R u111 (R u71 Z768 71) 111),(R u111 (R u71 Z768 71) 111)⟩,⟨Z1824,(R Z7414 u83 83),Z1824,Z1824⟩,Z3032,Z3881⟩,⟨⟨Z1139,Z6345,Z1139,Z1139⟩,⟨(R Z2131 u73 73),Z7533,(R Z2131 u73 73),(R Z2131 u73 73)⟩,(R u111 Z3251 111),Z4166⟩⟩,⟨⟨⟨Z281,Z4388,Z281,Z281⟩,⟨(R u32 Z1424 32),(R (R Z6825 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2469 48),(R (R Z7682 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3531⟩,⟨⟨(R Z591 u10 10),Z4582,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1604 96),(R (R Z7321 u83 83) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2853,Z3762⟩,⟨⟨(R Z906 u50 50),Z4913,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u37 Z1875 37),(R Z7434 u89 89),(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R (R Z3099 u108 108) u128 128),Z4010⟩,⟨⟨(R u32 Z1203 32),(R (R Z6465 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2203,(R (R (R Z7574 u21 21) u83 83) u85 85),Z2203,Z2203⟩,Z3322,Z4214⟩⟩,⟨⟨⟨(R u71 Z346 71),Z4438,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1478,Z6927,Z1478,Z1478⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7717 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3615⟩,⟨⟨Z648,Z4634,Z648,Z648⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7341 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u113 Z2933 113),Z3821⟩,⟨⟨Z992,Z5062,Z992,Z992⟩,⟨Z1943,Z7460,Z1943,Z1943⟩,Z3141,Z4060⟩,⟨⟨(R u96 Z1244 96),(R Z6720 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2235,(R Z7612 u83 83),Z2235,Z2235⟩,Z3359,Z4254⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28223 ok28223)
