import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s30004 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6863008537417445982238) (lf 90117) (lf 90117)) (node (lf 11363716799950966136868) (lf 141300532396102) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135254427492550) (lf 909817294212071438) (lf 135254427492550) (lf 135254427492550)) (node (lf 2105585) (lf 882796790993535014) (lf 2105585) (lf 2105585))) (node (node (lf 95668115996815) (lf 7896125297933001785398) (lf 95668115996815) (lf 95668115996815)) (node (lf 12684992669) (lf 882780298318888968) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 107756703137814) (lf 17114587295) (lf 17114587295)) (node (lf 3326247) (lf 134148203888690) (lf 3326247) (lf 3326247))) (node (node (lf 12684861581) (lf 88519813513224) (lf 12684861581) (lf 12684861581)) (node (lf 14362935495) (lf 137448080949256) (lf 14362935495) (lf 14362935495)) (node (lf 15369609389) (lf 16777887766) (lf 15369609389) (lf 15369609389)) (node (lf 3178857) (lf 16778870866) (lf 3178857) (lf 3178857))) (node (node (lf 128104447402121) (lf 16778534934) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967755) (lf 111060070055948) (lf 131405666967755) (lf 131405666967755)) (node (lf 140204444672183) (lf 16777887770) (lf 140204444672183) (lf 140204444672183)) (lf 6862891440528599253016))) (node (node (node (lf 9740205143287027277828) (lf 8043699237328807100446) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 65424633159703) (lf 16778870817) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885013) (lf 1125991175837499406) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 1126007670122774566) (lf 3383707) (lf 3383707))) (node (node (lf 114908697043081) (lf 9150566947541339553850) (lf 114908697043081) (lf 114908697043081)) (node (lf 17114325167) (lf 6125057697579801018376) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 130852889853974) (lf 2105565) (lf 2105565)) (node (lf 3375425) (lf 1071965576119238724) (lf 3375425) (lf 3375425))) (node (node (lf 999903581619609742) (lf 88520081686540) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 99135754527527676485861384) (lf 909805199449767948) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1974385) (lf 1044925280483049498) (lf 1974385) (lf 1974385)) (node (lf 3162487) (lf 16779165778) (lf 3162487) (lf 3162487))) (node (node (lf 483339) (lf 135250735710234) (lf 483339) (lf 483339)) (node (lf 5436465225) (lf 891789697536802828) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445145505848) (lf 8560036937906308562980) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7379409283991684235292))) (node (node (node (lf 221195) (lf 7896107275837910876200) (lf 221195) (lf 221195)) (node (lf 12416639145) (lf 1157560359734657128) (lf 12416639145) (lf 12416639145)) (node (lf 6241869853) (lf 9076680867865308987406) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 137450094215206) (lf 3227927) (lf 3227927))) (node (node (lf 30238650343447) (lf 9372026966613175435342) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548465) (lf 891787497708077064) (lf 1548465) (lf 1548465)) (node (lf 1876133) (lf 13556400150) (lf 1876133) (lf 1876133)) (node (lf 3260743) (lf 9076843027138708570180) (lf 3260743) (lf 3260743))) (node (node (lf 1315079681447600132) (lf 88520215707662) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8560262138234951729288) (lf 1107962482066112524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1675407239156768820) (lf 108856349179930) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3441021)) (node (node (lf 131403519221903) (lf 891803996489564198) (lf 131403519221903) (lf 131403519221903)) (node (lf 1522266157846528083) (lf 9003056020057410568204) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144052310303523002) (lf 882795692421578788) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 6862999529118679597084))) (node (node (node (lf 94568470151309) (lf 7896044228741662457902) (lf 94568470151309) (lf 94568470151309)) (node (lf 137451705696443) (lf 909804099669688328) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087631) (lf 1098956382189273102) (lf 6376087631) (lf 6376087631)) (node (lf 3440925) (lf 137452107366450) (lf 3440925) (lf 3440925))) (node (node (lf 50029859676187) (lf 725156514947497992) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459212463857246212) (lf 909835985507368968) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 136905372803241) (lf 108857154650134) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342675) (lf 1098987168514850886) (lf 3342675) (lf 3342675))) (node (node (lf 26940786663461) (lf 17247387670) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 7305649320498383061004) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150688575524852891828) (lf 111063962533914) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 8043483056850111528976)) (node (node (lf 11879702701) (lf 141300398178372) (lf 11879702701) (lf 11879702701)) (node (lf 16443416773) (lf 1107963581577740302) (lf 16443416773) (lf 16443416773)) (node (lf 140204578824415) (lf 137452510806052) (lf 140204578824415) (lf 140204578824415)) (lf 8043699236229295472668)))) (node (node (node (node (lf 4630585349) (lf 7379535385880762466334) (lf 4630585349) (lf 4630585349)) (node (lf 134702859460773) (lf 141303217700934) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901719) (lf 9002749776382260445198) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 1044926379994791974) (lf 3219847) (lf 3219847))) (node (node (lf 113261375897743) (lf 9150548930943806783542) (lf 113261375897743) (lf 113261375897743)) (node (lf 8523341883) (lf 1044909887320145928) (lf 8523341883) (lf 8523341883)) (node (lf 761945) (lf 127550328356886) (lf 761945) (lf 761945)) (node (lf 3309867) (lf 1099005860212703282) (lf 3309867) (lf 3309867))) (node (node (lf 17044242358287) (lf 130852689346568) (lf 17044242358287) (lf 17044242358287)) (node (lf 57729259987013) (lf 1126027459319103496) (lf 57729259987013) (lf 57729259987013)) (node (lf 131956697825452) (lf 134156391448598) (lf 131956697825452) (lf 131956697825452)) (node (lf 3342697) (lf 137454524383336) (lf 3342697) (lf 3342697))) (node (node (lf 128104447385737) (lf 3355713562) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532717255) (lf 1098955282677383180) (lf 131405532717255) (lf 131405532717255)) (node (lf 140204310192311) (lf 137454523580442) (lf 140204310192311) (lf 140204310192311)) (lf 7379409281792660979736))) (node (node (node (lf 110512261177481) (lf 9150566932148176764958) (lf 110512261177481) (lf 110512261177481)) (node (lf 1107989974287311014) (lf 127554154201170) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 51133398278171) (lf 78070828908558) (lf 51133398278171) (lf 51133398278171)) (node (lf 3244301) (lf 9002902911963730853926) (lf 3244301) (lf 3244301))) (node (node (lf 7674638256168252833928) (lf 8855365006862502707272) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 516145) (lf 909817293809418248) (lf 516145) (lf 516145)) (node (lf 1777825) (lf 91262820859926) (lf 1777825) (lf 1777825)) (node (lf 3506497) (lf 111063828414532) (lf 3506497) (lf 3506497))) (node (node (lf 270361) (lf 88520081948684) (lf 270361) (lf 270361)) (node (lf 110514274869385) (lf 9002650696090946486284) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194345) (lf 137449959620634) (lf 16175194345) (lf 16175194345)) (node (lf 3309943) (lf 1108016365787070568) (lf 3309943) (lf 3309943))) (node (node (lf 4094009381) (lf 891802896977936420) (lf 4094009381) (lf 4094009381)) (node (lf 7583965257) (lf 1126008767889588236) (lf 7583965257) (lf 7583965257)) (node (lf 9445854497302812360888) (lf 1125991177313894436) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 8043492070646436053020))) (node (node (node (lf 15944059559941) (lf 9371846801737359360040) (lf 15944059559941) (lf 15944059559941)) (node (lf 16711622837) (lf 141303620681844) (lf 16711622837) (lf 16711622837)) (node (lf 8389369933) (lf 8560181040999756775438) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 1108016361357885478) (lf 3375385) (lf 3375385))) (node (node (lf 1252047977422454807) (lf 9372062998708729348180) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1515681) (lf 130851010920456) (lf 1515681) (lf 1515681)) (node (lf 1908841) (lf 134148203626518) (lf 1908841) (lf 1908841)) (node (lf 3490121) (lf 137454926987332) (lf 3490121) (lf 3490121))) (node (node (lf 125356406571173) (lf 891801246435426318) (lf 125356406571173) (lf 125356406571173)) (node (lf 119860593524939) (lf 76969169600524) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104664576213) (lf 15972319258) (lf 139104664576213) (lf 139104664576213)) (lf 3359103)) (node (node (lf 131404458745999) (lf 107762944606258) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 9076897039547911536652) (lf 1744981) (lf 1744981)) (node (lf 14020102025498824769596) (lf 1126007669988556836) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 8043600157037493141532))) (node (node (node (lf 918828892453732493) (lf 9150539919346505515054) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094124077) (lf 9002641686692668473352) (lf 4094124077) (lf 4094124077)) (node (lf 8523604047) (lf 9003056021156922195982) (lf 8523604047) (lf 8523604047)) (node (lf 3490079) (lf 130855171833906) (lf 3490079) (lf 3490079))) (node (node (lf 50029859659787) (lf 141296371154952) (lf 50029859659787) (lf 50029859659787)) (node (lf 116561924391109) (lf 9076689871766028861448) (lf 116561924391109) (lf 116561924391109)) (node (lf 1117024664621449384) (lf 1107994367903711254) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3473749) (lf 9076843028238220197958) (lf 3473749) (lf 3473749))) (node (node (lf 57727649128487) (lf 108862456250390) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027432077) (lf 9076536751577721241612) (lf 14027432077) (lf 14027432077)) (node (lf 69827109511255) (lf 1107994367903711258) (lf 69827109511255) (lf 69827109511255)) (lf 7895918111459421437968)) (node (node (lf 11879686289) (lf 1098986069875916868) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470535) (lf 882783596853805070) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310388927) (lf 1107975676206137380) (lf 140204310388927) (lf 140204310388927)) (lf 8043744272225569259548)))) (node (node (node (node (lf 1122313) (lf 7896044219945569435678) (lf 1122313) (lf 1122313)) (node (lf 31339772796967) (lf 137452242346054) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 7231871352502177021966) (lf 5973385241) (lf 5973385241)) (node (lf 3318163) (lf 137450093953062) (lf 3318163) (lf 3318163))) (node (node (lf 26939175837705) (lf 9372026953419035902006) (lf 26939175837705) (lf 26939175837705)) (node (lf 8523341871) (lf 738665108095582216) (lf 8523341871) (lf 8523341871)) (node (lf 106390194915959185433296928) (lf 16777429014) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195187) (lf 135255903092786) (lf 3195187) (lf 3195187))) (node (node (lf 52228882915343) (lf 1107974028146950152) (lf 52228882915343) (lf 52228882915343)) (node (lf 48933166964745) (lf 9076897037348888281096) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203907735727) (lf 137455328985110) (lf 140203907735727) (lf 140203907735727)) (node (lf 3441009) (lf 1108019662308687988) (lf 3441009) (lf 3441009))) (node (node (lf 8560118009301034123400) (lf 108862456250394) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 131405532717199) (lf 909834886264160268) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144050661371592886) (lf 1108019656671526938) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 8043618169236979400728))) (node (node (node (lf 109962438246537) (lf 7379481348182792060968) (lf 109962438246537) (lf 109962438246537)) (node (lf 3825655861) (lf 134149076582482) (lf 3825655861) (lf 3825655861)) (node (lf 138003542139083) (lf 1107963581577969678) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326223) (lf 1044946175365283878) (lf 3326223) (lf 3326223))) (node (node (lf 1482909) (lf 9150548940839411433544) (lf 1482909) (lf 1482909)) (node (lf 1056825) (lf 9076536749378697986056) (lf 1056825) (lf 1056825)) (node (lf 1990885) (lf 91264968343574) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 1107996572161851460) (lf 3195205) (lf 3195205))) (node (node (lf 1319065) (lf 141303217225740) (lf 1319065) (lf 1319065)) (node (lf 114912455598217) (lf 738667307118805004) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846332147) (lf 111061814788122) (lf 16846332147) (lf 16846332147)) (lf 3449251)) (node (node (lf 12684992677) (lf 130852890877988) (lf 12684992677) (lf 12684992677)) (node (lf 14027448521) (lf 1098989369148997644) (lf 14027448521) (lf 14027448521)) (node (lf 140204713140467) (lf 90165456814116) (lf 140204713140467) (lf 140204713140467)) (lf 9371657643955939688476))) (node (node (node (lf 42334217707533) (lf 9150539916047970631720) (lf 42334217707533) (lf 42334217707533)) (node (lf 1531963) (lf 141304023400566) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1126008768023805966) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 1126035157913878566) (lf 3490073) (lf 3490073))) (node (node (lf 10330428900450345598984) (lf 9372063014101892137072) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2105505) (lf 7305793433487435923464) (lf 2105505) (lf 2105505)) (node (lf 66527500509225) (lf 111063828299798) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359055) (lf 111063962632262) (lf 3359055) (lf 3359055))) (node (node (lf 161631833489447) (lf 1157559254183215118) (lf 161631833489447) (lf 161631833489447)) (node (lf 1679437) (lf 1044912086343434252) (lf 1679437) (lf 1679437)) (node (lf 139104933028053) (lf 891820483057057818) (lf 139104933028053) (lf 139104933028053)) (lf 3506559)) (node (node (lf 1071961176731410574) (lf 17248927794) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327135158341) (lf 78068681195534) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599005) (lf 9002902910864219226148) (lf 16980599005) (lf 16980599005)) (lf 7600896313666168111132))) (node (node (node (lf 43432789811215) (lf 8043618184630142189620) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107765) (lf 6051171642093026263048) (lf 8389107765) (lf 8389107765)) (node (lf 14967070927) (lf 1108016359747272718) (lf 14967070927) (lf 14967070927)) (node (lf 3260709) (lf 13556662322) (lf 3260709) (lf 3260709))) (node (node (lf 10404368998033204142090) (lf 747686057956655112) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1630279) (lf 130855440809992) (lf 1630279) (lf 1630279)) (node (lf 16980517093) (lf 15973564438) (lf 16980517093) (lf 16980517093)) (node (lf 3318163) (lf 137454927003718) (lf 3318163) (lf 3318163))) (node (node (lf 97318121824421) (lf 17247649814) (lf 97318121824421) (lf 97318121824421)) (node (lf 8117504253868195217548) (lf 909818393589497868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1684415537923154006) (lf 15973564442) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 9371765723749927010320)) (node (node (lf 32439284441139) (lf 1157560357318737988) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 1044913185855062030) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105473) (lf 9076843009546522525732) (lf 2105473) (lf 2105473)) (lf 9371927859933582409756)))) (node (node (node (node (lf 22541666230281) (lf 9297996769550045495326) (lf 22541666230281) (lf 22541666230281)) (node (lf 65425170161715) (lf 17248927946) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564384981) (lf 8560036925811680657422) (lf 14564384981) (lf 14564384981)) (node (lf 3449251) (lf 8560172046994641551398) (lf 3449251) (lf 3449251))) (node (node (lf 82209907429036952849072140) (lf 8043699252721969889338) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292335) (lf 111059801423880) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 891802890870751254) (lf 2105567) (lf 2105567)) (node (lf 3391797) (lf 137455463219250) (lf 3391797) (lf 3391797))) (node (node (lf 86441664369572614550798350) (lf 88520081489932) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259970569) (lf 6051171644292049518604) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654084812974) (lf 882795691481792538) (lf 139654084812974) (lf 139654084812974)) (node (lf 3539313) (lf 1099005860212703314) (lf 3539313) (lf 3539313))) (node (node (lf 483373) (lf 10805198874) (lf 483373) (lf 483373)) (node (lf 8781650092566125297862) (lf 9002893890470824935436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528440393817) (lf 7231871364596804927524) (lf 66528440393817) (lf 66528440393817)) (lf 6346391615862070296604))) (node (node (node (lf 1812045835) (lf 9371765736944066543656) (lf 1812045835) (lf 1812045835)) (node (lf 3825541145) (lf 17249026130) (lf 3825541145) (lf 3825541145)) (node (lf 137453853442267) (lf 882783597793673230) (lf 137453853442267) (lf 137453853442267)) (node (lf 3457297) (lf 137452510822438) (lf 3457297) (lf 3457297))) (node (node (lf 14295474329) (lf 9372026965513663807564) (lf 14295474329) (lf 14295474329)) (node (lf 1564857) (lf 747672310437429256) (lf 1564857) (lf 1564857)) (node (lf 15638241477) (lf 1107976775717404694) (lf 15638241477) (lf 15638241477)) (node (lf 3342661) (lf 1098986069003223108) (lf 3342661) (lf 3342661))) (node (node (lf 29140078338053) (lf 137449759145996) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107668906121) (lf 111060069826572) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727597867093) (lf 1098969576328445978) (lf 68727597867093) (lf 68727597867093)) (lf 3219847)) (node (node (lf 1433647) (lf 141304022728740) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 130851279618060) (lf 14027432081) (lf 14027432081)) (node (lf 1144052860663513306) (lf 1107975676205875236) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 8043555121041219354652))) (node (node (node (lf 81000834017446539126980612) (lf 9372062974519473537064) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228341787) (lf 6124949611188743929864) (lf 4228341787) (lf 4228341787)) (node (lf 16980353237) (lf 1107996568537972750) (lf 16980353237) (lf 16980353237)) (node (lf 3277083) (lf 1044942872669356082) (lf 3277083) (lf 3277083))) (node (node (lf 14563877001) (lf 141302814277665) (lf 14563877001) (lf 14563877001)) (node (lf 46734412128261) (lf 1071964472581062664) (lf 46734412128261) (lf 46734412128261)) (node (lf 1621361843598065704) (lf 1098986069003108374) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195219) (lf 1107996572296069190) (lf 3195219) (lf 3195219))) (node (node (lf 11678318759) (lf 141298250317846) (lf 11678318759) (lf 11678318759)) (node (lf 114912724082885) (lf 137448348925964) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104664330421) (lf 130855037599770) (lf 139104664330421) (lf 139104664330421)) (lf 7895891089861657165840)) (node (node (lf 3288703017) (lf 111063828299809) (lf 3288703017) (lf 3288703017)) (node (lf 134704738771141) (lf 78070828679182) (lf 134704738771141) (lf 134704738771141)) (node (lf 2089087) (lf 1044946175231066148) (lf 2089087) (lf 2089087)) (lf 9150422815860589019164))) (node (node (node (lf 9961448981879765196810) (lf 7896044233139708969014) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12685107381) (lf 1125977981295116296) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 1126035156303265806) (lf 17114587351) (lf 17114587351)) (node (lf 3211559) (lf 135253487173682) (lf 3211559) (lf 3211559))) (node (node (lf 33537051025421) (lf 882794046778015752) (lf 33537051025421) (lf 33537051025421)) (node (lf 179226167328839) (lf 1044909887320637448) (lf 179226167328839) (lf 179226167328839)) (node (lf 16980517037) (lf 127550328815638) (lf 16980517037) (lf 16980517037)) (node (lf 3473761) (lf 127556905664594) (lf 3473761) (lf 3473761))) (node (node (lf 97318121824393) (lf 134151224066070) (lf 97318121824393) (lf 97318121824393)) (node (lf 12322848423588720590862) (lf 9076545758776975998988) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140204444672243) (lf 127550328815642) (lf 140204444672243) (lf 140204444672243)) (lf 8043744265628499492880)) (node (node (lf 1482805) (lf 141304022990916) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 6125057700878335901710) (lf 135804653068487) (lf 135804653068487)) (node (lf 1056881) (lf 137454926725156) (lf 1056881) (lf 1056881)) (lf 6862963501421172195358))))) (node (node (node (node (node (lf 17314168836) (lf 7527091324072197799966) (lf 17314168836) (lf 17314168836)) (node (lf 12416622757) (lf 1044943976006484038) (lf 12416622757) (lf 12416622757)) (node (lf 1108007568621101254) (lf 738668409717555214) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3162371) (lf 891803990382493734) (lf 3162371) (lf 3162371))) (node (node (lf 113260302041231) (lf 7896161326730020814902) (lf 113260302041231) (lf 113260302041231)) (node (lf 16980091053) (lf 891787497707847688) (lf 16980091053) (lf 16980091053)) (node (lf 778333) (lf 108856348983318) (lf 778333) (lf 778333)) (node (lf 3457321) (lf 135247849734194) (lf 3457321) (lf 3457321))) (node (node (lf 14832345229) (lf 141296371646472) (lf 14832345229) (lf 14832345229)) (node (lf 14362984647) (lf 1071984263790657544) (lf 14362984647) (lf 14362984647)) (node (lf 16980222125) (lf 1099005860212703254) (lf 16980222125) (lf 16980222125)) (node (lf 3211625) (lf 130857454616680) (lf 3211625) (lf 3211625))) (node (node (lf 128104984289445) (lf 90170758299674) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912858300559) (lf 76971317280780) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905775308983) (lf 130857453813786) (lf 136905775308983) (lf 136905775308983)) (lf 7895909108658213191704))) (node (node (node (lf 9740205152083120300036) (lf 8043735266125826129950) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 93694038668630720082395158) (lf 16778870945) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885001) (lf 882783596854001678) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 909835987520634918) (lf 3178761) (lf 3178761))) (node (node (lf 6493974569610265067656) (lf 9298140900131284402234) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 17114325151) (lf 738665109035188232) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 1098968476816801814) (lf 1810593) (lf 1810593)) (node (lf 3408193) (lf 9002902928456405270596) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 882794047046451212) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 639588118403596300) (lf 114912455614661) (lf 114912455614661)) (node (lf 1657395039200477232) (lf 130852889853978) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3211639) (lf 1108019656671526994) (lf 3211639) (lf 3211639))) (node (node (lf 1342104577880981514) (lf 16778534938) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 5436465169) (lf 8560181039900245147660) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955257345633878072) (lf 1071947981785448484) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 7526983236581629083676))) (node (node (node (lf 1155085) (lf 8855337967672552390696) (lf 1155085) (lf 1155085)) (node (lf 12416639129) (lf 137454523580449) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 1126007668512161806) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 9076843010646034153510) (lf 3277079) (lf 3277079))) (node (node (lf 47830836387863) (lf 9150548947436481200212) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548449) (lf 111059801620488) (lf 1548449) (lf 1548449)) (node (lf 16443547845) (lf 5503336470) (lf 16443547845) (lf 16443547845)) (node (lf 3293511) (lf 1126027463345635396) (lf 3293511) (lf 3293511))) (node (node (lf 99517413531813) (lf 738678859104550926) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769480) (lf 137448348893196) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1675405039931916340) (lf 13556400154) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3473789)) (node (node (lf 105015105872015) (lf 91270270304294) (lf 105015105872015) (lf 105015105872015)) (node (lf 185823237144659) (lf 9076842996352382992396) (lf 185823237144659) (lf 185823237144659)) (node (lf 2072701) (lf 8560172045895129923620) (lf 2072701) (lf 2072701)) (lf 8043591149838238384156))) (node (node (node (lf 112160656195725) (lf 8043618181331607306286) (lf 112160656195725) (lf 112160656195725)) (node (lf 16778756283) (lf 630578720125583368) (lf 16778756283) (lf 16778756283)) (node (lf 8523604059) (lf 1107963581578231822) (lf 8523604059) (lf 8523604059)) (node (lf 3473693) (lf 111063962533938) (lf 3473693) (lf 3473693))) (node (node (lf 50029725442059) (lf 1157502079175065608) (lf 50029725442059) (lf 50029725442059)) (node (lf 117111747322053) (lf 891787498513547272) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789159081) (lf 1044943972181000214) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375445) (lf 1107994367903809606) (lf 3375445) (lf 3375445))) (node (node (lf 22542605918217) (lf 107762944606230) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 909817294077853708) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298262528114529304756) (lf 108857154650138) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 6862900443329807499280)) (node (node (lf 11879702697) (lf 1157552660737228868) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854716100) (lf 137448483110926) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204578824383) (lf 1044925280483426340) (lf 140204578824383) (lf 140204578824383)) (lf 9371864809538799108124)))) (node (node (node (node (lf 2483134469) (lf 7527109338470707314718) (lf 2483134469) (lf 2483134469)) (node (lf 16443154597) (lf 1157559257941311558) (lf 16443154597) (lf 16443154597)) (node (lf 5973401625) (lf 9076536752677232869390) (lf 5973401625) (lf 5973401625)) (node (lf 3227907) (lf 130853024186406) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 9298122883533751631926) (lf 1187857) (lf 1187857)) (node (lf 4228309023) (lf 130851010691080) (lf 4228309023) (lf 4228309023)) (node (lf 761937) (lf 15972122646) (lf 761937) (lf 761937)) (node (lf 3326251) (lf 1108013059601662002) (lf 3326251) (lf 3326251))) (node (node (lf 34636696870935) (lf 141303217192968) (lf 34636696870935) (lf 34636696870935)) (node (lf 40136939708425) (lf 1099009160089862152) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554572898476) (lf 135255903092758) (lf 138554572898476) (lf 138554572898476)) (node (lf 3285391) (lf 134156392153204) (lf 3285391) (lf 3285391))) (node (node (lf 128105521160329) (lf 8657453082) (lf 128105521160329) (lf 128105521160329)) (node (lf 113813078204559) (lf 1107962482066341900) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144050661371822294) (lf 134156391448602) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7895918115857467949080))) (node (node (node (lf 110512261243017) (lf 9298140884738121613342) (lf 110512261243017) (lf 110512261243017)) (node (lf 135252682408119) (lf 141302814277714) (lf 135252682408119) (lf 135252682408119)) (node (lf 52232909905947) (lf 1044913185855258638) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 9076689888258703278118) (lf 3211535) (lf 3211535))) (node (node (lf 1286297) (lf 9150512912042392404040) (lf 1286297) (lf 1286297)) (node (lf 499769) (lf 738665111182671880) (lf 499769) (lf 499769)) (node (lf 2105553) (lf 882796790993436694) (lf 2105553) (lf 2105553)) (node (lf 3522881) (lf 1044946177378549828) (lf 3522881) (lf 3522881))) (node (node (lf 270353) (lf 141296640081932) (lf 270353) (lf 270353)) (node (lf 119310502125705) (lf 9076437672385918910476) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194321) (lf 91262820859930) (lf 16175194321) (lf 16175194321)) (node (lf 3342711) (lf 1108019664724607092) (lf 3342711) (lf 3342711))) (node (node (lf 3020201997) (lf 111061681578020) (lf 3020201997) (lf 3020201997)) (node (lf 5436416017) (lf 111060070318092) (lf 5436416017) (lf 5436416017)) (node (lf 9445854497302812229816) (lf 882795691481907236) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8855148809891132719132))) (node (node (node (lf 42332338626565) (lf 9371864816135868874792) (lf 42332338626565) (lf 42332338626565)) (node (lf 12416524441) (lf 141303754899574) (lf 12416524441) (lf 12416524441)) (node (lf 6241755165) (lf 1071965572495360014) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 137454926741542) (lf 3408153) (lf 3408153))) (node (node (lf 1252047979033067543) (lf 9150666042126304673878) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 2105529) (lf 1098953083654127624) (lf 2105529) (lf 2105529)) (node (lf 66528037642313) (lf 135247849472022) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391821) (lf 9076897070334237114436) (lf 3391821) (lf 3391821))) (node (node (lf 1368103) (lf 88520216166414) (lf 1368103) (lf 1368103)) (node (lf 13826097355) (lf 882782497342177292) (lf 13826097355) (lf 13826097355)) (node (lf 139104664576181) (lf 134148203626522) (lf 139104664576181) (lf 139104664576181)) (lf 3383707)) (node (node (lf 855780697969049742) (lf 108862456250418) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 48933972369477) (lf 1126034056657403916) (lf 48933972369477) (lf 48933972369477)) (node (lf 1711438235534327868) (lf 909835987386417188) (lf 1711438235534327868) (lf 1711438235534327868)) (lf 9371765730346996776988))) (node (node (node (lf 1171471) (lf 9150666020136072118318) (lf 1171471) (lf 1171471)) (node (lf 4094124061) (lf 9076428662987640897544) (lf 4094124061) (lf 4094124061)) (node (lf 6375989279) (lf 9076842997451894620174) (lf 6375989279) (lf 6375989279)) (node (lf 3522847) (lf 1098987168514752562) (lf 3522847) (lf 3522847))) (node (node (lf 50031738740763) (lf 88519813054472) (lf 50031738740763) (lf 50031738740763)) (node (lf 125358017413317) (lf 1126008767621152776) (lf 125358017413317) (lf 125358017413317)) (node (lf 1080992018976014504) (lf 137452241600534) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3490133) (lf 1126027463479853126) (lf 3490133) (lf 3490133))) (node (node (lf 57727112241161) (lf 141300532297750) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738501) (lf 1125990076191637516) (lf 14832738501) (lf 14832738501)) (node (lf 69827109511223) (lf 137452241600538) (lf 69827109511223) (lf 69827109511223)) (lf 8043492064049366286352)) (node (node (lf 16174686381) (lf 1157559257807093828) (lf 16174686381) (lf 16174686381)) (node (lf 65427317907539) (lf 891790796242763790) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445881521099733975230) (lf 137449959997476) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 8855419025868775440412)))) (node (node (node (node (lf 13745036271621) (lf 8043618172535514284062) (lf 13745036271621) (lf 13745036271621)) (node (lf 31339772796951) (lf 141304023007302) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901705) (lf 7305658328797149446158) (lf 8120901705) (lf 8120901705)) (node (lf 3326211) (lf 7305793449980110340134) (lf 3326211) (lf 3326211))) (node (node (lf 44531361882121) (lf 9372062982216054931510) (lf 44531361882121) (lf 44531361882121)) (node (lf 8523341855) (lf 747672307484540936) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 747687700647411734) (lf 1827037) (lf 1827037)) (node (lf 3277107) (lf 16779165746) (lf 3277107) (lf 3277107))) (node (node (lf 52231030431771) (lf 137449759113224) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729259986953) (lf 1126034056388968456) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507191861423) (lf 137455463219222) (lf 132507191861423) (lf 132507191861423)) (node (lf 3457393) (lf 137455329689716) (lf 3457393) (lf 3457393))) (node (node (lf 8560118009301034107016) (lf 13556260890) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 131406606491847) (lf 882782498282045452) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144050111280234678) (lf 137455328985114) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 9371864807339775852568))) (node (node (node (lf 109962438312073) (lf 8855220874082240544808) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825655833) (lf 135250735710290) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356811) (lf 137448483340302) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375377) (lf 130855441055782) (lf 3375377) (lf 3375377))) (node (node (lf 1745053) (lf 9372026963314640552008) (lf 1745053) (lf 1745053)) (node (lf 401441) (lf 747672308289945608) (lf 401441) (lf 401441)) (node (lf 1982692) (lf 1044926379994693654) (lf 1982692) (lf 1982692)) (node (lf 3227973) (lf 137452511068228) (lf 3227973) (lf 3227973))) (node (node (lf 1319057) (lf 1098966829160628236) (lf 1319057) (lf 1319057)) (node (lf 128107668906181) (lf 747674506507763724) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846348531) (lf 91264968343578) (lf 16846348531) (lf 16846348531)) (lf 3506553)) (node (node (lf 11611185293) (lf 141303217422372) (lf 11611185293) (lf 11611185293)) (node (lf 16174948559) (lf 1107996568403755020) (lf 16174948559) (lf 16174948559)) (node (lf 139105067229403) (lf 1044925280483164196) (lf 139105067229403) (lf 139105067229403)) (lf 6862945485923151052828))) (node (node (node (lf 42333143932933) (lf 8855401018067335692328) (lf 42333143932933) (lf 42333143932933)) (node (lf 4094124083) (lf 630578716099051528) (lf 4094124083) (lf 4094124083)) (node (lf 16980353243) (lf 111060204535822) (lf 16980353243) (lf 16980353243)) (node (lf 3522841) (lf 891820483057057842) (lf 3522841) (lf 3522841))) (node (node (lf 10330573028833030774806) (lf 9372081028500401651824) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 9445588753034933305504) (lf 909834885995724808) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361844068098120) (lf 107757643005974) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3440975) (lf 1044946177512767558) (lf 3440975) (lf 3440975))) (node (node (lf 161631833538599) (lf 1107974028549603342) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535388872717) (lf 130851279159308) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028021) (lf 111063828299802) (lf 139104933028021) (lf 139104933028021)) (lf 3539327)) (node (node (lf 1071961176664227982) (lf 17249026098) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544200349672429731908) (lf 882783596853772302) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16980598973) (lf 9076689887159191650340) (lf 16980598973) (lf 16980598973)) (lf 7822257242551085383708))) (node (node (node (lf 43433863553039) (lf 9371864822732938641460) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094009373) (lf 639585917232857096) (lf 4094009373) (lf 4094009373)) (node (lf 17114587355) (lf 137454926544910) (lf 17114587355) (lf 17114587355)) (node (lf 3309861) (lf 127556905664562) (lf 3309861) (lf 3309861))) (node (node (lf 10404369013426366930954) (lf 1157516372826439688) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1468220762757857351) (lf 1098989368880562184) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16175112397) (lf 134153975529494) (lf 16175112397) (lf 16175112397)) (node (lf 3375457) (lf 9076897071433748742214) (lf 3375457) (lf 3375457))) (node (node (lf 101716168335525) (lf 127554154201110) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 747674509460684812) (lf 1695823) (lf 1695823)) (node (lf 1684415537923153974) (lf 134153975529498) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 8043618164838932889616)) (node (node (lf 168228903354419) (lf 137452107366433) (lf 168228903354419) (lf 168228903354419)) (node (lf 65427317907479) (lf 130851413377038) (lf 65427317907479) (lf 65427317907479)) (node (lf 1056895) (lf 1126027461198151716) (lf 1056895) (lf 1056895)) (lf 9372026939125384740892)))) (node (node (node (node (lf 40133852274697) (lf 9371783745845017919518) (lf 40133852274697) (lf 40133852274697)) (node (lf 30239992635415) (lf 134153975529505) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 1071947980309053454) (lf 14564384969) (lf 14564384969)) (node (lf 3482023) (lf 1071964474594328614) (lf 3482023) (lf 3482023))) (node (node (lf 82209907429036952849072136) (lf 8043708259921224646714) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819292319) (lf 74772293828616) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 111061680554006) (lf 1826977) (lf 1826977)) (node (lf 3359031) (lf 909835989533900868) (lf 3359031) (lf 3359031))) (node (node (lf 86441664369572614550765582) (lf 738678858970333196) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729796874249) (lf 639588116256112652) (lf 57729796874249) (lf 57729796874249)) (node (lf 131957436039342) (lf 891802890870751258) (lf 131957436039342) (lf 131957436039342)) (node (lf 3178869) (lf 137454523580498) (lf 3178869) (lf 3178869))) (node (node (lf 368651) (lf 17247649818) (lf 368651) (lf 368651)) (node (lf 8191291231262545068174) (lf 9076680866765797359628) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440393785) (lf 7305658340891777351716) (lf 66528440393785) (lf 66528440393785)) (lf 6641539521041959993372))) (node (node (node (lf 106507) (lf 8043618178033072422952) (lf 106507) (lf 106507)) (node (lf 8120639529) (lf 141303217979496) (lf 8120639529) (lf 8120639529)) (node (lf 6241869909) (lf 8560172033800502018062) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 1044926379995054118) (lf 3490065) (lf 3490065))) (node (node (lf 14295670937) (lf 9372062994310682837068) (lf 14295670937) (lf 14295670937)) (node (lf 1564849) (lf 1071947979906400264) (lf 1564849) (lf 1564849)) (node (lf 15638241445) (lf 137450093854742) (lf 15638241445) (lf 15638241445)) (node (lf 3162439) (lf 1107993268392181828) (lf 3162439) (lf 3162439))) (node (node (lf 1315079681447624741) (lf 141304022532108) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8560262142083443769540) (lf 76971317051404) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727597867061) (lf 1107976775717404698) (lf 68727597867061) (lf 68727597867061)) (lf 3375485)) (node (node (lf 3154436111) (lf 882796790993436705) (lf 3154436111) (lf 3154436111)) (node (lf 16174948553) (lf 1098955282677645324) (lf 16174948553) (lf 16174948553)) (node (lf 1144052860663513274) (lf 137449959735332) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 9297933718055750565916))) (node (node (node (lf 81000834017453136196747268) (lf 7896026213243641315372) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3959840795) (lf 630578717978099720) (lf 3959840795) (lf 3959840795)) (node (lf 16980353229) (lf 137452510625806) (lf 16980353229) (lf 16980353229)) (node (lf 3293467) (lf 130855037599794) (lf 3293467) (lf 3293467))) (node (node (lf 972878685320454280) (lf 141303619682337) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1459212463857270853) (lf 9002893888271801679880) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 136904835899561) (lf 1107993268392067094) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227987) (lf 137452511084614) (lf 3227987) (lf 3227987))) (node (node (lf 12215189671) (lf 91270269943830) (lf 12215189671) (lf 12215189671)) (node (lf 114912724082829) (lf 6125057699778824273932) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298276040563618513108) (lf 1098986069003108378) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 5829873768000938803216)) (node (node (lf 3288702993) (lf 111063829061700) (lf 3288702993) (lf 3288702993)) (node (lf 14564368581) (lf 1044913185855029262) (lf 14564368581) (lf 14564368581)) (node (lf 1720445434923302974) (lf 130855441039396) (lf 1720445434923302974) (lf 1720445434923302974)) (lf 9297996768450533867548))) (node (node (node (lf 9961593097067841052682) (lf 8043618185729653817398) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16980091067) (lf 74768535699464) (lf 16980091067) (lf 16980091067)) (node (lf 14967038111) (lf 90162369609750) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 16778870834) (lf 3227943) (lf 3227943))) (node (node (lf 51129237069837) (lf 1157532865501102088) (lf 51129237069837) (lf 51129237069837)) (node (lf 118211393167559) (lf 130851011182600) (lf 118211393167559) (lf 118211393167559)) (node (lf 16174915757) (lf 15972581398) (lf 16174915757) (lf 16174915757)) (node (lf 3490145) (lf 15973564498) (lf 3490145) (lf 3490145))) (node (node (lf 128104984289447) (lf 141303619682326) (lf 128104984289447) (lf 128104984289447)) (node (lf 1504253957957607438) (lf 1125991175703281676) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 136905775538391) (lf 15972581402) (lf 136905775538391) (lf 136905775538391)) (lf 9372026932528314974224)) (node (node (lf 31339638579237) (lf 108857154650145) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568621101254) (lf 738668407570071566) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2105599) (lf 9076897052742051069988) (lf 2105599) (lf 2105599)) (lf 8043555122140730982430))))) (node (node (node (node (node (lf 872488965) (lf 7896026205547059920926) (lf 872488965) (lf 872488965)) (node (lf 134702591025317) (lf 1157552660871446598) (lf 134702591025317) (lf 134702591025317)) (node (lf 135254830145734) (lf 8560027918612425900046) (lf 135254830145734) (lf 135254830145734)) (node (lf 3187075) (lf 111061814886438) (lf 3187075) (lf 3187075))) (node (node (lf 113261375783055) (lf 9150539923744552026166) (lf 113261375783055) (lf 113261375783055)) (node (lf 4228341815) (lf 111059801391112) (lf 4228341815) (lf 4228341815)) (node (lf 778329) (lf 13556203542) (lf 778329) (lf 778329)) (node (lf 3195179) (lf 16777887794) (lf 3195179) (lf 3195179))) (node (node (lf 990895282853224588) (lf 1044923633363648520) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1646665) (lf 9003056017858387312648) (lf 1646665) (lf 1646665)) (node (lf 138554573095116) (lf 1108013059601661974) (lf 138554573095116) (lf 138554573095116)) (node (lf 3260777) (lf 1099005865984163944) (lf 3260777) (lf 3260777))) (node (node (lf 101716168319113) (lf 91262015512602) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967751) (lf 1044912086343630860) (lf 131405666967751) (lf 131405666967751)) (node (lf 140204310421719) (lf 1099005860212703258) (lf 140204310421719) (lf 140204310421719)) (lf 8043483061248158040088))) (node (node (node (lf 9740205152083657170948) (lf 8043744273325080887326) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 135802505322663) (lf 16778870913) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 891790796242960398) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 891803991187963942) (lf 3211529) (lf 3211529))) (node (node (lf 7674638256168252850316) (lf 9371927876426256826426) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9371806279240076607646) (lf 7231862342004387381256) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1777873) (lf 1107975676205760534) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 9076689904751377694788) (lf 3440961) (lf 3440961))) (node (node (lf 270367) (lf 891801246301208588) (lf 270367) (lf 270367)) (node (lf 119310502125765) (lf 8559928838321111941132) (lf 119310502125765) (lf 119310502125765)) (node (lf 13577380161131920359472) (lf 1098968476816801818) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3252619) (lf 137455328985170) (lf 3252619) (lf 3252619))) (node (node (lf 1417261) (lf 1157516374705487908) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 1071965572361142284) (lf 7583965261) (lf 7583965261)) (node (lf 136905775554793) (lf 9002758795676143108132) (lf 136905775554793) (lf 136905775554793)) (lf 7600770212876601507868))) (node (node (node (lf 15944059559947) (lf 9150485872852442087464) (lf 15944059559947) (lf 15944059559947)) (node (lf 16711622839) (lf 137454523785320) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 909835985910022158) (lf 8389369941) (lf 8389369941)) (node (lf 3293463) (lf 1126027461332369446) (lf 3293463) (lf 3293463))) (node (node (lf 47832447000599) (lf 9150666041026793046100) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105533) (lf 74772294025224) (lf 2105533) (lf 2105533)) (node (lf 16443547813) (lf 127550328553494) (lf 16443547813) (lf 16443547813)) (node (lf 3342663) (lf 1099009164116394052) (lf 3342663) (lf 3342663))) (node (node (lf 125355869667493) (lf 747686058359308302) (lf 125355869667493) (lf 125355869667493)) (node (lf 8560262142083443753096) (lf 738667307118837772) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1675407238955171892) (lf 5503336474) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3506557)) (node (node (lf 131404458746023) (lf 1157552658723962918) (lf 131404458746023) (lf 131404458746023)) (node (lf 185823505580115) (lf 1126027459587538956) (lf 185823505580115) (lf 185823505580115)) (node (lf 1711438235534524508) (lf 1071964474460110884) (lf 1711438235534524508) (lf 1711438235534524508)) (lf 6863008536317934354460))) (node (node (node (lf 112161729937549) (lf 8855337970971087274030) (lf 112161729937549) (lf 112161729937549)) (node (lf 16778772667) (lf 8559919828922833928200) (lf 16778772667) (lf 16778772667)) (node (lf 6376087583) (lf 137448483602446) (lf 6376087583) (lf 6376087583)) (node (lf 3490077) (lf 108857154650162) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 725157614459142152) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377215173) (lf 1071965572092706824) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835670185) (lf 130855171833878) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391829) (lf 137452241698886) (lf 3391829) (lf 3391829))) (node (node (lf 57727112241189) (lf 107760797122582) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980237) (lf 738667310205927436) (lf 13758980237) (lf 13758980237)) (node (lf 9298276040562678857908) (lf 1044943972181000218) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 7379409277394614468624)) (node (node (lf 16174686383) (lf 141303217684548) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 747675606019424270) (lf 1761367) (lf 1761367)) (node (lf 140204578693311) (lf 130852890230820) (lf 140204578693311) (lf 140204578693311)) (lf 8043708243428550230044)))) (node (node (node (node (lf 4630618117) (lf 7600896314765679738910) (lf 4630618117) (lf 4630618117)) (node (lf 1098981675520925860) (lf 1107994370789785670) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973385289) (lf 1125990076325855246) (lf 5973385289) (lf 5973385289)) (node (lf 3260675) (lf 1098969576328544294) (lf 3260675) (lf 3260675))) (node (node (lf 9346855575561) (lf 9371909859828724056118) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341879) (lf 1098953083653898248) (lf 8523341879) (lf 8523341879)) (node (lf 1056857) (lf 134148203429910) (lf 1056857) (lf 1056857)) (node (lf 3457327) (lf 137454523580466) (lf 3457327) (lf 3457327))) (node (node (lf 52228882915351) (lf 1098966828892192776) (lf 52228882915351) (lf 52228882915351)) (node (lf 57729796874311) (lf 1108016359344619528) (lf 57729796874311) (lf 57729796874311)) (node (lf 138553767592108) (lf 16779165718) (lf 138553767592108) (lf 138553767592108)) (node (lf 3375473) (lf 135255903780982) (lf 3375473) (lf 3375473))) (node (node (lf 6789194545579406164104) (lf 17247387674) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 131406606491851) (lf 137448349122572) (lf 131406606491851) (lf 131406606491851)) (node (lf 1144050661371822262) (lf 135255903092762) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 8043492068447412797464))) (node (node (node (lf 92369178460297) (lf 9371927861033094037534) (lf 92369178460297) (lf 92369178460297)) (node (lf 135252279746726) (lf 17248927826) (lf 135252279746726) (lf 135252279746726)) (node (lf 1558297154291458130) (lf 130851413573646) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 3244303) (lf 1126008769634418726) (lf 3244303) (lf 3244303))) (node (node (lf 1482905) (lf 7896161336625625464904) (lf 1482905) (lf 1482905)) (node (lf 499761) (lf 8560027915313891016712) (lf 499761) (lf 499761)) (node (lf 1712289) (lf 891803990382395414) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 130855441301572) (lf 3547567) (lf 3547567))) (node (node (lf 1319071) (lf 1044923633632083980) (lf 1319071) (lf 1319071)) (node (lf 128106595147913) (lf 1125977981563551756) (lf 128106595147913) (lf 128106595147913)) (node (lf 9445818464106941382832) (lf 882796790993436698) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3408249) (lf 137455329984628) (lf 3408249) (lf 3408249))) (node (node (lf 11879686309) (lf 90170758676516) (lf 11879686309) (lf 11879686309)) (node (lf 7583965201) (lf 1044946173620453388) (lf 7583965201) (lf 7583965201)) (node (lf 9445854497302006923448) (lf 891802890870865956) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9150296715071022415900))) (node (node (node (lf 24740957921293) (lf 8855364989270316662824) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622825) (lf 17249026286) (lf 16711622825) (lf 16711622825)) (node (lf 8389369885) (lf 9002902898769591320590) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 9076897053841562697766) (lf 3424537) (lf 3424537))) (node (node (lf 1252047979033116695) (lf 9372026971011221946454) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1450145) (lf 1107960283043086344) (lf 1450145) (lf 1450145)) (node (lf 66528037642281) (lf 16777625622) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457357) (lf 1126034060415500356) (lf 3457357) (lf 3457357))) (node (node (lf 30239724216359) (lf 1044923633766301710) (lf 30239724216359) (lf 30239724216359)) (node (lf 14631403723) (lf 891789696731136012) (lf 14631403723) (lf 14631403723)) (node (lf 134706483601589) (lf 135247849472026) (lf 134706483601589) (lf 134706483601589)) (lf 3408255)) (node (node (lf 1071961176731410598) (lf 10805198898) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327403610195) (lf 1126035156169048076) (lf 64327403610195) (lf 64327403610195)) (node (lf 14020102025498824769596) (lf 891802891676336164) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 7379535384781250838556))) (node (node (node (lf 17043571204107) (lf 9372026949020989390894) (lf 17043571204107) (lf 17043571204107)) (node (lf 8389107771) (lf 1125976881783472136) (lf 8389107771) (lf 8389107771)) (node (lf 8523603999) (lf 1126027459721756686) (lf 8523603999) (lf 8523603999)) (node (lf 3178789) (lf 1107994367903711282) (lf 3178789) (lf 3178789))) (node (node (lf 50031738707979) (lf 738678858701897736) (lf 50031738707979) (lf 50031738707979)) (node (lf 125358554284229) (lf 111059801882632) (lf 125358554284229) (lf 125358554284229)) (node (lf 1117020815994978472) (lf 13556662294) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3359067) (lf 1099009164250611782) (lf 3359067) (lf 3359067))) (node (node (lf 57727112224777) (lf 13557309462) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758931085) (lf 747674507313201164) (lf 13758931085) (lf 13758931085)) (node (lf 66528440148023) (lf 13556662298) (lf 66528440148023) (lf 66528440148023)) (lf 7379454313390888255504)) (node (node (lf 11879653521) (lf 1107993268392067105) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003847) (lf 111060204077070) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445881521099197104318) (lf 1071984265669705764) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 9150566931048665137180)))) (node (node (node (node (lf 40133315338245) (lf 8855274911780210950174) (lf 40133315338245) (lf 40133315338245)) (node (lf 34638307680295) (lf 13557309522) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 909818393723715598) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 909834888008990758) (lf 3350935) (lf 3350935))) (node (node (lf 44533509398537) (lf 9372080996614564446262) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819325111) (lf 74770146344968) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 90163309215766) (lf 1827033) (lf 1827033)) (node (lf 3309875) (lf 1108019656671526962) (lf 3309875) (lf 3309875))) (node (node (lf 52228882882575) (lf 725157614727577612) (lf 52228882882575) (lf 52228882882575)) (node (lf 44535120437257) (lf 1126035155900612616) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773255855) (lf 747687700647411738) (lf 140203773255855) (lf 140203773255855)) (node (lf 3482023) (lf 137455463907446) (lf 3482023) (lf 3482023))) (node (node (lf 385069) (lf 13557309466) (lf 385069) (lf 385069)) (node (lf 131405532684431) (lf 8560172032700990390284) (lf 131405532684431) (lf 131405532684431)) (node (lf 2039929) (lf 137455463219226) (lf 2039929) (lf 2039929)) (lf 9372026936926361485336))) (node (node (node (lf 900812294652559497) (lf 9150368779262130241576) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825639449) (lf 141303753916498) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967399051466) (lf 7305793436785970806798) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3408145) (lf 1098989370893828134) (lf 3408145) (lf 3408145))) (node (node (lf 1745077) (lf 9372062992111659581512) (lf 1745077) (lf 1745077)) (node (lf 96718788214909369626001440) (lf 7231871349203642138632) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1908965) (lf 130853024088086) (lf 1908965) (lf 1908965)) (node (lf 3260741) (lf 1044942872669470788) (lf 3260741) (lf 3260741))) (node (node (lf 1351717) (lf 1157559254048997388) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 76969169567756) (lf 119310502109321) (lf 119310502109321)) (node (lf 137455464251635) (lf 1044926379994693658) (lf 137455464251635) (lf 137455464251635)) (lf 3539321)) (node (node (lf 12684992653) (lf 1098968479837356068) (lf 12684992653) (lf 12684992653)) (node (lf 14027448465) (lf 137452510609420) (lf 14027448465) (lf 14027448465)) (node (lf 139105067229371) (lf 130852889968676) (lf 139105067229371) (lf 139105067229371)) (lf 8043537106642709839900))) (node (node (node (lf 80999653353768227677749252) (lf 9150548923247225389096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094124059) (lf 630578716367486984) (lf 4094124059) (lf 4094124059)) (node (lf 14832853149) (lf 1044946173754671118) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 111063828299826) (lf 3195163) (lf 3195163))) (node (node (lf 84628054252200188107210760) (lf 88520082333708) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1613893) (lf 882780299258789896) (lf 1613893) (lf 1613893)) (node (lf 1621361844068098088) (lf 1044942872669356054) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457359) (lf 130855441317958) (lf 3457359) (lf 3457359))) (node (node (lf 100617059377319) (lf 10804740118) (lf 100617059377319) (lf 100617059377319)) (node (lf 1495245659191222284) (lf 1098955282677186572) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 136905641074869) (lf 107757643005978) (lf 136905641074869) (lf 136905641074869)) (lf 5829855753602429288464)) (node (node (lf 3288719405) (lf 891820489163980868) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262711230546) (lf 891790796242731022) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16980549821) (lf 1126008769500200996) (lf 16980549821) (lf 16980549821)) (lf 8043618171436002656284))) (node (node (node (lf 43432789794827) (lf 9150548929844295155764) (lf 43432789794827) (lf 43432789794827)) (node (lf 8389107757) (lf 7231763262812585050120) (lf 8389107757) (lf 8389107757)) (node (lf 14967070879) (lf 9076897040647423164430) (lf 14967070879) (lf 14967070879)) (node (lf 3326245) (lf 15973564466) (lf 3326245) (lf 3326245))) (node (node (lf 10404369013426501148682) (lf 88519813251080) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 179225630408775) (lf 1107996568135319560) (lf 179225630408775) (lf 179225630408775)) (node (lf 16175112365) (lf 135253487173654) (lf 16175112365) (lf 16175112365)) (node (lf 3408225) (lf 1126034060549718086) (lf 3408225) (lf 3408225))) (node (node (lf 92919941079177) (lf 15973228566) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523106831) (lf 1071947980174835724) (lf 44535523106831) (lf 44535523106831)) (node (lf 1684412239320891446) (lf 135253487173658) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 8043681215233716191248)) (node (node (lf 168229171789875) (lf 137452108128324) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426780905495) (lf 1098956382188814350) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056893) (lf 1099009161968910372) (lf 1056893) (lf 1056893)) (lf 6862945487022662680606)))) (node (node (node (node (lf 40134926016521) (lf 8043681222930297585694) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424633258023) (lf 134153975636084) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 9002758783581515202574) (lf 16711885015) (lf 16711885015)) (node (lf 3514795) (lf 9002893904764476096550) (lf 3514795) (lf 3514795))) (node (node (lf 82209907429036952849055752) (lf 8043735281518988918842) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 17114325175) (lf 1098953083653931016) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 90165456699414) (lf 1810649) (lf 1810649)) (node (lf 3391803) (lf 891820483862380612) (lf 3391803) (lf 3391803))) (node (node (lf 122056529404046) (lf 1157515273583230988) (lf 122056529404046) (lf 122056529404046)) (node (lf 57730333745161) (lf 7231763265011608305676) (lf 57730333745161) (lf 57730333745161)) (node (lf 1144046262788145326) (lf 111061680554010) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3277173) (lf 134156391448658) (lf 3277173) (lf 3277173))) (node (node (lf 483375) (lf 15973228570) (lf 483375) (lf 483375)) (node (lf 8781650092566125265038) (lf 1126007668377944076) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528440295481) (lf 909818395200110628) (lf 66528440295481) (lf 66528440295481)) (lf 6715326497336932417564))) (node (node (node (lf 1812062219) (lf 7527172394363048755240) (lf 1812062219) (lf 1812062219)) (node (lf 8120639513) (lf 1099005863232700520) (lf 8120639513) (lf 8120639513)) (node (lf 6241869901) (lf 1071964472983715854) (lf 6241869901) (lf 6241869901)) (node (lf 3522833) (lf 130853024448550) (lf 3522833) (lf 3522833))) (node (node (lf 14295670941) (lf 9372081008709192351820) (lf 14295670941) (lf 14295670941)) (node (lf 1564833) (lf 9076545756577952743432) (lf 1564833) (lf 1564833)) (node (lf 2007269) (lf 107756703334422) (lf 2007269) (lf 2007269)) (node (lf 3211591) (lf 137452107481156) (lf 3211591) (lf 3211591))) (node (node (lf 1315075283132653572) (lf 88520215674894) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 7969930299079227113608) (lf 1044912086343401484) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528305913909) (lf 137450093854746) (lf 66528305913909) (lf 66528305913909)) (lf 3391869)) (node (node (lf 11142112670088899641358) (lf 882796797234806822) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027399313) (lf 1107962482066604044) (lf 14027399313) (lf 14027399313)) (node (lf 1144052860663316666) (lf 7305793448880598712356) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 6862972507520915324956))) (node (node (node (lf 112711552868493) (lf 8043618180232095678508) (lf 112711552868493) (lf 112711552868493)) (node (lf 11584834534455804051482) (lf 7231754255613330292744) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832738461) (lf 1044913185855520782) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 1098986069003108402) (lf 3375389) (lf 3375389))) (node (node (lf 17044376608779) (lf 134151224172660) (lf 17044376608779) (lf 17044376608779)) (node (lf 1459208065542299652) (lf 9076680864566774104072) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 128108474212521) (lf 137452107366422) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277139) (lf 1044943972181098566) (lf 3277139) (lf 3277139))) (node (node (lf 12215238823) (lf 141298384551958) (lf 12215238823) (lf 12215238823)) (node (lf 121509793849541) (lf 738667308058443788) (lf 121509793849541) (lf 121509793849541)) (node (lf 9298276040563618513076) (lf 1107993268392067098) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 6715317483540607893520)) (node (node (lf 3288670225) (lf 111063828799556) (lf 3288670225) (lf 3288670225)) (node (lf 134705007206597) (lf 130851413344270) (lf 134705007206597) (lf 134705007206597)) (node (lf 14093889002893308837950) (lf 1098989370759610404) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 9371783744745506291740))) (node (node (node (lf 9961593105863934074890) (lf 7896107283534492270646) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12685058221) (lf 738665108095549448) (lf 12685058221) (lf 12685058221)) (node (lf 17114587343) (lf 91262015455254) (lf 17114587343) (lf 17114587343)) (node (lf 3260711) (lf 127550328815666) (lf 3260711) (lf 3260711))) (node (node (lf 10478164998020239958042) (lf 891801246032773128) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117661570236615) (lf 1098953083654389768) (lf 117661570236615) (lf 117661570236615)) (node (lf 16980418765) (lf 134148203888662) (lf 16980418765) (lf 16980418765)) (node (lf 3514795) (lf 134153975529554) (lf 3514795) (lf 3514795))) (node (node (lf 101716168335497) (lf 135250735710230) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322848423588720590862) (lf 882782497342373900) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905775538359) (lf 134148203888666) (lf 136905775538359) (lf 136905775538359)) (lf 5829873772398985314328)) (node (node (lf 64324987412517) (lf 108862456348742) (lf 64324987412517) (lf 64324987412517)) (node (lf 122060287959238) (lf 7231862345302922264590) (lf 122060287959238) (lf 122060287959238)) (node (lf 2105597) (lf 1126034058268016676) (lf 2105597) (lf 2105597)) (lf 6862972508620426952734))))) (node (node (node (node (node (lf 2483101701) (lf 8043600158137004769310) (lf 2483101701) (lf 2483101701)) (node (lf 12685058213) (lf 130855172579398) (lf 12685058213) (lf 12685058213)) (node (lf 5973401685) (lf 1071946880797409294) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 91264968441894) (lf 3195139) (lf 3195139))) (node (node (lf 927837191354318991) (lf 9371900852629469298742) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228341791) (lf 74772293795848) (lf 4228341791) (lf 4228341791)) (node (lf 778321) (lf 5503139862) (lf 778321) (lf 778321)) (node (lf 3244331) (lf 130857453813810) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 1157552656710696968) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 9076842994153359736840) (lf 48933166964805) (lf 48933166964805)) (node (lf 138554573095084) (lf 137454523580438) (lf 138554573095084) (lf 138554573095084)) (node (lf 3309929) (lf 1108013065238921320) (lf 3309929) (lf 3309929))) (node (node (lf 128105521160357) (lf 91268122460186) (lf 128105521160357) (lf 128105521160357)) (node (lf 122609439695047) (lf 130851279355916) (lf 122609439695047) (lf 122609439695047)) (node (lf 135805995245751) (lf 1108013059601661978) (lf 135805995245751) (lf 135805995245751)) (lf 6862900447727854010392))) (node (node (node (lf 110511187435657) (lf 8855419026968287068190) (lf 110511187435657) (lf 110511187435657)) (node (lf 104465954168998) (lf 17249026250) (lf 104465954168998) (lf 104465954168998)) (node (lf 1794139) (lf 111060204273678) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 1071965574105972774) (lf 3178765) (lf 3178765))) (node (node (lf 7674638256168252850312) (lf 9371864833728054919240) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 516153) (lf 7305649318299359805448) (lf 516153) (lf 516153)) (node (lf 2105561) (lf 137449959620630) (lf 2105561) (lf 2105561)) (node (lf 3473729) (lf 1126008771647684676) (lf 3473729) (lf 3473729))) (node (node (lf 270365) (lf 111061480079372) (lf 270365) (lf 270365)) (node (lf 128106595147973) (lf 1071934786035105804) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577380161131920359472) (lf 1107975676205760538) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3277175) (lf 1099009166532313192) (lf 3277175) (lf 3277175))) (node (node (lf 3288703013) (lf 882795697723179044) (lf 3288703013) (lf 3288703013)) (node (lf 5436448785) (lf 9076689873965052117004) (lf 5436448785) (lf 5436448785)) (node (lf 9445854497302812360920) (lf 9076545771971115532324) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 7895918118056491204636))) (node (node (node (lf 24740152582155) (lf 9298059825442386935848) (lf 24740152582155) (lf 24740152582155)) (node (lf 12416622761) (lf 141304023285864) (lf 12416622761) (lf 12416622761)) (node (lf 6241820701) (lf 891790797048430606) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 1099009162103128102) (lf 3326231) (lf 3326231))) (node (node (lf 47832447049751) (lf 9372026969911710318676) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515697) (lf 1044909887320375304) (lf 1515697) (lf 1515697)) (node (lf 15369543845) (lf 15972319254) (lf 15369543845) (lf 15369543845)) (node (lf 3408201) (lf 1108016363371151428) (lf 3408201) (lf 3408201))) (node (node (lf 125356406538405) (lf 882794047180668942) (lf 125356406538405) (lf 125356406538405)) (node (lf 120410416455883) (lf 747674506507796492) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104933028083) (lf 127550328553498) (lf 139104933028083) (lf 139104933028083)) (lf 3539325)) (node (node (lf 131403384938639) (lf 141303217438758) (lf 131403384938639) (lf 131403384938639)) (node (lf 185823505596499) (lf 137454926528524) (lf 185823505596499) (lf 185823505596499)) (node (lf 1711438235534524476) (lf 9076680879959936892964) (lf 1711438235534524476) (lf 1711438235534524476)) (lf 7896026204447548293148))) (node (node (node (lf 112161730035853) (lf 9150485876150976970798) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094124085) (lf 1071933686255026184) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 1071984264193310734) (lf 8523604055) (lf 8523604055)) (node (lf 3473695) (lf 1044943972181000242) (lf 3473695) (lf 3473695))) (node (node (lf 32437673615371) (lf 88519813021704) (lf 32437673615371) (lf 32437673615371)) (node (lf 1026937276964864197) (lf 9002902895471056437256) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1117024664621449416) (lf 1098987168514752534) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3424597) (lf 9003056051943247773766) (lf 3424597) (lf 3424597))) (node (node (lf 26940786663433) (lf 141300398063638) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432133) (lf 1071946880663191564) (lf 14027432133) (lf 14027432133)) (node (lf 2023543) (lf 1098987168514752538) (lf 2023543) (lf 2023543)) (lf 7526983229984559317008)) (node (node (lf 11879686313) (lf 1098986069003108385) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587207) (lf 78068681228302) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310388959) (lf 1098968476817178660) (lf 140204310388959) (lf 140204310388959)) (lf 8043735265026314502172)))) (node (node (node (node (lf 4630814725) (lf 7822257243650597011486) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 1157560357452955718) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 747675606824828942) (lf 8120901717) (lf 8120901717)) (node (lf 3293443) (lf 1107976775717503014) (lf 3293443) (lf 3293443))) (node (node (lf 26939175854089) (lf 9371927874227233570870) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228243487) (lf 1107960283042856968) (lf 4228243487) (lf 4228243487)) (node (lf 1056849) (lf 135247849275414) (lf 1056849) (lf 1056849)) (node (lf 3162419) (lf 134156391448626) (lf 3162419) (lf 3162419))) (node (node (lf 34636696870927) (lf 1157559253780561928) (lf 34636696870927) (lf 34636696870927)) (node (lf 57730333745223) (lf 137454926495752) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203907735759) (lf 1108019656671526934) (lf 140203907735759) (lf 140203907735759)) (node (lf 3408241) (lf 16779165898) (lf 3408241) (lf 3408241))) (node (node (lf 8560118009301034123428) (lf 107762944606234) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439694991) (lf 7305793435686459179020) (lf 122609439694991) (lf 122609439694991)) (node (lf 1117028513516011702) (lf 16779165722) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 9371765728147973521432))) (node (node (node (lf 109961364504713) (lf 9372026940224896368670) (lf 109961364504713) (lf 109961364504713)) (node (lf 135252682399910) (lf 134148203888673) (lf 135252682399910) (lf 135252682399910)) (node (lf 1558297154291458074) (lf 1098956382189010958) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3293455) (lf 111061815148582) (lf 3293455) (lf 3293455))) (node (node (lf 1745049) (lf 8855401035659521736776) (lf 1745049) (lf 1745049)) (node (lf 466993) (lf 1071946880394756104) (lf 466993) (lf 466993)) (node (lf 9445732885817342951584) (lf 111061814788118) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178821) (lf 1098989372907094084) (lf 3178821) (lf 3178821))) (node (node (lf 1319069) (lf 130852689379340) (lf 1319069) (lf 1319069)) (node (lf 128107132035269) (lf 76967558955020) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577896691) (lf 891803990382395418) (lf 16577896691) (lf 16577896691)) (node (lf 3424633) (lf 137455464202358) (lf 3424633) (lf 3424633))) (node (node (lf 11879686285) (lf 1157552658589745188) (lf 11879686285) (lf 11879686285)) (node (lf 14027448525) (lf 130855440842764) (lf 14027448525) (lf 14027448525)) (node (lf 9445854496202495295672) (lf 111061680668708) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 9297870667660967264284))) (node (node (node (lf 42333143965709) (lf 9150512894450206359592) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622809) (lf 141304023384180) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 9076689875064563744782) (lf 14832853205) (lf 14832853205)) (node (lf 3473689) (lf 1126034058402234406) (lf 3473689) (lf 3473689))) (node (node (lf 1253401) (lf 9372026973210245202010) (lf 1253401) (lf 1253401)) (node (lf 2105521) (lf 137448080687112) (lf 2105521) (lf 2105521)) (node (lf 62129453998121) (lf 891820483057057814) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539277) (lf 1126035159927144516) (lf 3539277) (lf 3539277))) (node (node (lf 161631296618535) (lf 130852689395726) (lf 161631296618535) (lf 161631296618535)) (node (lf 14631420107) (lf 76971317084172) (lf 14631420107) (lf 14631420107)) (node (lf 139104933028069) (lf 16777625626) (lf 139104933028069) (lf 139104933028069)) (lf 3473791)) (node (node (lf 1071953480082833550) (lf 127554154201138) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 64327672045651) (lf 738668406630432782) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599029) (lf 1071965573971755044) (lf 16980599029) (lf 16980599029)) (lf 7527109337371195686940))) (node (node (node (lf 25840603766799) (lf 9371765743541136310324) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074909) (lf 639585915622244360) (lf 4094074909) (lf 4094074909)) (node (lf 14967070935) (lf 1099009160492515342) (lf 14967070935) (lf 14967070935)) (node (lf 3195173) (lf 137452241600562) (lf 3195173) (lf 3195173))) (node (node (lf 10404224882845128286218) (lf 1157515273314795528) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 125358554316997) (lf 1044946173352017928) (lf 125358554316997) (lf 125358554316997)) (node (lf 1117024664621220008) (lf 127556905664534) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3391835) (lf 1108016363505369158) (lf 3391835) (lf 3391835))) (node (node (lf 89462576903014139050622984) (lf 10805198870) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14832738445) (lf 7231871351402665394188) (lf 14832738445) (lf 14832738445)) (node (lf 69826975031351) (lf 127556905664538) (lf 69826975031351) (lf 69826975031351)) (lf 7896026197850478526480)) (node (node (lf 16174686377) (lf 1107993269130674244) (lf 16174686377) (lf 16174686377)) (node (lf 47834326425623) (lf 78070828711950) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445881518900173848766) (lf 9003056033251550101540) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 9298140883638609985564)))) (node (node (node (node (lf 40133852209157) (lf 9150422816960100646942) (lf 40133852209157) (lf 40133852209157)) (node (lf 34638307680279) (lf 127556906131560) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901657) (lf 747675608972312590) (lf 8120901657) (lf 8120901657)) (node (lf 3416479) (lf 882796791933206566) (lf 3416479) (lf 3416479))) (node (node (lf 82209907356971112272592904) (lf 8043681238323460374586) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12819325103) (lf 882780298318921736) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 882795691481792534) (lf 1827025) (lf 1827025)) (node (lf 3326259) (lf 137455328985138) (lf 3326259) (lf 3326259))) (node (node (lf 86441664369572614550798358) (lf 88520081457164) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 48933166948361) (lf 639588114645499916) (lf 48933166948361) (lf 48933166948361)) (node (lf 139654084813006) (lf 90163309215770) (lf 139654084813006) (lf 139654084813006)) (node (lf 3506545) (lf 130857453813842) (lf 3506545) (lf 3506545))) (node (node (lf 3959791627) (lf 13557047322) (lf 3959791627) (lf 3959791627)) (node (lf 131406606491791) (lf 1071964472849498124) (lf 131406606491791) (lf 131406606491791)) (node (lf 66528440393833) (lf 747687701452734500) (lf 66528440393833) (lf 66528440393833)) (lf 6198817663272125448220))) (node (node (node (lf 1006739467) (lf 7379508369780556333096) (lf 1006739467) (lf 1006739467)) (node (lf 8120639541) (lf 16778534994) (lf 8120639541) (lf 8120639541)) (node (lf 122060556427466) (lf 909834886398377998) (lf 122060556427466) (lf 122060556427466)) (node (lf 3440913) (lf 1107996570148585510) (lf 3440913) (lf 3440913))) (node (node (lf 12147990681) (lf 9371900864724097204300) (lf 12147990681) (lf 12147990681)) (node (lf 1564861) (lf 909818393321062408) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 1098969576328445974) (lf 16443580645) (lf 16443580645)) (node (lf 3293509) (lf 130855037714500) (lf 3293509) (lf 3293509))) (node (node (lf 29139809902597) (lf 1107974028415385612) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595131529) (lf 882782497342144524) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007157) (lf 130853024088090) (lf 2007157) (lf 2007157)) (lf 3187075)) (node (node (lf 846773498580074636) (lf 1107975679092113444) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432137) (lf 1044912086343893004) (lf 14027432137) (lf 14027432137)) (node (lf 140204578857179) (lf 1098968476816916516) (lf 140204578857179) (lf 140204578857179)) (lf 6862963500321660567580))) (node (node (node (lf 81000833945388945089052676) (lf 9372026945722454507560) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638576115739) (lf 6051162634893771505672) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832804045) (lf 1098989369283215374) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 107757643006002) (lf 3244315) (lf 3244315))) (node (node (lf 10330573028833030774792) (lf 10805583898) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 46734143692805) (lf 8560172030501967134728) (lf 46734143692805) (lf 46734143692805)) (node (lf 1621357445551554600) (lf 130855037599766) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3162451) (lf 1098989373041311814) (lf 3162451) (lf 3162451))) (node (node (lf 100067236446375) (lf 90170758299670) (lf 100067236446375) (lf 100067236446375)) (node (lf 12249052440094493409292) (lf 1107962482066145292) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 139104664461525) (lf 1044942872669356058) (lf 139104664461525) (lf 139104664461525)) (lf 6715299469142098378768)) (node (node (lf 3288719377) (lf 1157533969039278148) (lf 3288719377) (lf 3288719377)) (node (lf 12544308438262711230532) (lf 111060204044302) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445872513900345000124) (lf 111061680930852) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 8855274910680699322396))) (node (node (node (lf 43433863667727) (lf 9372026952319524274228) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107741) (lf 909805199181332488) (lf 8389107741) (lf 8389107741)) (node (lf 14967038159) (lf 1126034056791621646) (lf 14967038159) (lf 14967038159)) (node (lf 3162407) (lf 134153975529522) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 882780298318979080) (lf 1286173) (lf 1286173)) (node (lf 179226167279687) (lf 137452510576648) (lf 179226167279687) (lf 179226167279687)) (node (lf 16980517069) (lf 16778870806) (lf 16980517069) (lf 16980517069)) (node (lf 3440993) (lf 1126035160061362246) (lf 3440993) (lf 3440993))) (node (node (lf 128104447402149) (lf 17248927766) (lf 128104447402149) (lf 128104447402149)) (node (lf 52232104501263) (lf 9002758782482003574796) (lf 52232104501263) (lf 52232104501263)) (node (lf 1684415537855774774) (lf 16778870810) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 9371864802941729341456)) (node (node (lf 168229171806259) (lf 137452107866180) (lf 168229171806259) (lf 168229171806259)) (node (lf 135804250415303) (lf 137448483143694) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056889) (lf 1108016361223667748) (lf 1056889) (lf 1056889)) (lf 8043537107742221467678)))) (node (node (node (node (lf 40134926082057) (lf 7896125284738862252062) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424633258007) (lf 135253487526006) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368585) (lf 9076545759876487626766) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 9076680881059448520742) (lf 3547567) (lf 3547567))) (node (node (lf 79724190736521) (lf 8855419042361449857082) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819226783) (lf 137448080490504) (lf 12819226783) (lf 12819226783)) (node (lf 1810641) (lf 1044925280483049494) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 8560181070686570725444) (lf 3350935) (lf 3350935))) (node (node (lf 122058542678175) (lf 747686058225090572) (lf 122058542678175) (lf 122058542678175)) (node (lf 99135754527527676485877828) (lf 7305550241306580729868) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 139654017433774) (lf 90165456699418) (lf 139654017433774) (lf 139654017433774)) (node (lf 3309941) (lf 135255903092818) (lf 3309941) (lf 3309941))) (node (node (lf 385035) (lf 134151224066074) (lf 385035) (lf 385035)) (node (lf 5436465229) (lf 909835985775804428) (lf 5436465229) (lf 5436465229)) (node (lf 113643749955258445950812216) (lf 747687703600218148) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 6862900449926877265948))) (node (node (node (lf 122891) (lf 7600959370658021179432) (lf 122891) (lf 122891)) (node (lf 12416639157) (lf 1157559260223012968) (lf 12416639157) (lf 12416639157)) (node (lf 8389369947) (lf 9002893891570336563214) (lf 8389369947) (lf 8389369947)) (node (lf 3211543) (lf 1107976775717765158) (lf 3211543) (lf 3211543))) (node (node (lf 116560313417880) (lf 9150666037728258162766) (lf 116560313417880) (lf 116560313417880)) (node (lf 2105535) (lf 882780298319118344) (lf 2105535) (lf 2105535)) (node (lf 1876165) (lf 108856349179926) (lf 1876165) (lf 1876165)) (node (lf 3227975) (lf 1071984267817189444) (lf 3227975) (lf 3227975))) (node (node (lf 1315079681179164676) (lf 141296773808142) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8560226109437932765320) (lf 1098955282677153804) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1675407239156768852) (lf 107756703334426) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3416479)) (node (node (lf 131403519221927) (lf 882796795087323174) (lf 131403519221927) (lf 131403519221927)) (node (lf 50033618231379) (lf 137448349384716) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135045111048782010) (lf 909834887874773028) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 8043564128240474112028))) (node (node (node (lf 112711552966797) (lf 9372026947921477763116) (lf 112711552966797) (lf 112711552966797)) (node (lf 12752224443) (lf 7305541231908302716936) (lf 12752224443) (lf 12752224443)) (node (lf 6376087639) (lf 130851413835790) (lf 6376087639) (lf 6376087639)) (node (lf 3391773) (lf 1107993268392067122) (lf 3391773) (lf 3391773))) (node (node (lf 32437673631771) (lf 16778535041) (lf 32437673631771) (lf 32437673631771)) (node (lf 1459212463588810756) (lf 1126007668109508616) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 136905372803273) (lf 111063962533910) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293523) (lf 130855171932230) (lf 3293523) (lf 3293523))) (node (node (lf 1384489) (lf 10804936726) (lf 1384489) (lf 1384489)) (node (lf 13758980293) (lf 7231862344203410636812) (lf 13758980293) (lf 13758980293)) (node (lf 9298276040563618382004) (lf 137452107366426) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 6862891436130552741904)) (node (node (lf 7583703057) (lf 107762944720964) (lf 7583703057) (lf 7583703057)) (node (lf 14832804037) (lf 1098956382188781582) (lf 14832804037) (lf 14832804037)) (node (lf 140204578889967) (lf 1107996570014367780) (lf 140204578889967) (lf 140204578889967)) (lf 8043681221830785957916))) (node (node (node (lf 9961593105864873598986) (lf 9371846809433940754486) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16980091061) (lf 747672307484508168) (lf 16980091061) (lf 16980091061)) (node (lf 14966972575) (lf 3355656214) (lf 14966972575) (lf 14966972575)) (node (lf 3309863) (lf 15972581426) (lf 3309863) (lf 3309863))) (node (node (lf 10478164998020239958028) (lf 1157533965012746248) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13826064583) (lf 1107960283043348488) (lf 13826064583) (lf 13826064583)) (node (lf 16980418733) (lf 135247849734166) (lf 16980418733) (lf 16980418733)) (node (lf 3539297) (lf 135253487173714) (lf 3539297) (lf 3539297))) (node (node (lf 128105521160359) (lf 141303753916438) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300615) (lf 891789696731332620) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204444672215) (lf 135247849734170) (lf 140204444672215) (lf 140204444672215)) (lf 6715317487938654404632)) (node (node (lf 64325255864357) (lf 108860308865094) (lf 64325255864357) (lf 64325255864357)) (node (lf 135254830153943) (lf 7305649321597894688782) (lf 135254830153943) (lf 135254830153943)) (node (lf 2105593) (lf 1126035157779660836) (lf 2105593) (lf 2105593)) (lf 8043591150937750011934))))))
set_option maxRecDepth 524288 in
private def p30004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb140db456591fe23ec18489068abf1594258855e8b33130c17745278c6a104e30b86cb06a9102604e83a98c6e186432680d6863f0b7c05bcf430d75017e2fd85ff112617f444a85f100be02dc25884b5097a163446c8a41147e166c29c853b0b32221c43780bd01761f2c3c7844d04ee0c7c06b83a90c950c7e2fd85fd112a17fc44980b7096a017c25e8a3f0a72221c29d886f097e129c05d878f098212ac16782cb00223ff205bc5fb0bfe224c30085fd094e128424c8505016e10242078413082e2234443887f0f1e0b8c1f180bb0aba14bc1ff40b78c0217f4282805f0bf617fc44988950be2129c25080b70a6e14e429d888710de0f8c05d80bd05aa0b8c3c787cb10fe113413b831f0753185c39e85ca863f17ec3008891075217fc449823d025217c425384990c961b1c39680d3063e16841fa856707fe223205bc05f0bf617fc4498601112217f444a85f109560b4416780b70f96049c22682771f1a1734157823b047a1cf43a288390f1e185c30e870f0cca149c07f83a9075a010c43f8771005602a205bc6010bfa1414283805f0bf617fc44988910be23ffc2d1872d0e5e1ccc30b86190c3a1cf43888651016e1e3c09480d700221b943b880b983be0eb429340b78bfa17ec44a85f1017202dc443886f088a400613885cc9fff08f411b878f016e21ba7c6c277089a168c2e6888f8e5a1c8639f873c8dcb12ac16882cf00ba02a235bc5ff0c0213a2357cf8d02a1194e33983d38de21ada02fc3d30bf6180444885ff1126132c43f84cd107213242fe88950be212ac25384a105960b1402f84bf09820f8c1a2820d110e0044015886f0a72103c222878f04e208dc46d85cd0e8e035c21ac61f0ca5017e1e985fb0c0222442ff8893099621fc26688390bfa22542f882cb0a0e14147db886f0a7609c402f82d505c6221c20784450b9a1d0430c86e707ad017e2fd85ff1126180444884cb10fe133441c84c90956129c25083e3068a00ac05f805f1ff50f4e30085fd097a14141a883d3096617ec2ff88930c022244265887f099a20e425584c9094e0d14015878f082e08f401487710256004429b85fd112a17c421a854d10de09c406b864b0c2e1cf42e344358bf617fc4498417047a180444883ad03be04ac29b84cb0bfa22542f88887088a035c325864d0ca2185c30c861d0dca18dc37b873307ae0f5404e84910b3e003416e83eb0aee1abc39b872087a718042fe84bd0a0a141c2fd88910bfe224c265887f099a20e426485f1094e128424c82cf05960b541af82e30ab61594443852f0a62050c21a8193111e00a4194877107f604ac1d683d311193ff61a2819310fe007c41c4ffb89420b4416281049ff30f1c36ec0030dba1c2c3064f83804619dc311c7370c451a063408f8305ed3fde10d8f7e9feb17ec23e84ae9fe713842d747bb9fe609b413487ba9fe71edc13a87da9fcf0edc7f34fd39fa603fa7f8c43b1fdd3f467e884909fdf12447e883d69fbf04bc22a8fde9fdb17ec30085189fd712ec0a34fe98a6212ca7f3c2e306793f7e23884ae9fb70ec42388fdf1fb612bc1a38fe5883e0bba7f1c49909360b4a7f0c2e308ae0dc27efc44f08a20bba351c6a305693f6e1d88fdb095d3f2e7e582b49fbb050c0c9411d825a04727edc32507353f6630f86fe9faf05541134fd58c321cba7e9c4910cbe1cfc37a43d38876117c1e9445d825e117402f810487a7101c1df849107a63f4637a8fcf8e7e1b9237dc61d0df612427e6c49507353f2e35087498e961d2231fc7390c7d1a6639f86989f9303d436d86578e4a195a7e3c4b905d93f161f0820c9f8713942d74fc1898e052248ec91d12360b4a7dfc1e704fa050c0db4fbd896e12ca7ddc13101b6129c16944dd89ba12ca7dcc53309653ede0a1827d04193ed625e84b29f6712d42594fb18bc614627d7c29504bd3eb61018173028d3dbe7b7863e9f5712fc25940db8262036a7d4c1a503453e9e7d186be9f4b19ec7d1c7250c593e862ef85928bbb17cc2ee4f9f8e7e197a7cec525056a1c4c38a86a69f371b2c39f870e9f33131425946d18e961b427cbc533098e12ca7cac20b02913e4e33e86438e16190a7c8c4ab05a20b3c02e80a49f1f1bc4361460b8c16000a7c6cf490ced3e2e1fa888891973d1432b468b8c0217fc46546158c2a1a2a7c4c0030c1f18443074f878c2a1a027c2c68105f23e0e30a86c48c13182435e82f89f03042407a807f0caa18ae39c862a9eff19e40a94f7d8c0217fc27384e9060a057c17a814f1ef71b0c378867e9197133c26888ca9ef318042fd85169eef0fb47bac2f91ee70f1c7b8c6bd1edf1ce436c4f6d85c23dae35786050c07180c0014f69801e05027b3ca2d149217fc2fd84a709420f8c4f283d1078622142b488868ceb185433a4f658c0217f47ac4f6386c20bba7b0cf430dad3ce60018f3902813d7e0fa8f5507891b7e37886de9ebb1c2c36e4f5b864e139a7acc35f0a093d5e1e381f71eab1b7c37886948cf319e4304869103ed3d4e79a86909ea307cc7a7c6910c1219e40a84f4d843a07da7a5c68f1e931cdc3364f4783fa07d2313c7370c4d1a4e38586929e8b1c943054f438e6e1aba7a0c25b03ed3cfe04f80849e7b04fc79dc0031e7319b439b86029e6f1ce435e46878e4a1a1a79ac7390cf13cce1f283c09e630b3c1658155031d) (ReplayFast.packedGroup 6 0xb3c29c840f0b921cf43a087450c2e186430e864b0dea1b9c332849107ae23fc1a986c7068e23041d183a10ef622cc054878f004e004442b87950476035a0b7c6010bf617f4469827702de185c39e844d0be2172a0ecc4c705d9075609380fe82df17ec30081270bfe2344325816f0f2a105c11e80d282df17ec300816f015a21da0b7c5fb0bfe1804468864b02de1e542fe85fb0c02234c2ff88d10a7607e44bd80af0abd05be11b8127082e034a04bc5fd0bf6180446985ff11a2010c46d87950252105c11e816f11d205bc2fe85fb0c02234c2ff88d1012e21dc29d887f12f505be2fe85fb0c02234c2ff88d1012e21dc29d851d105e236c3ca823d082e010c2f882cb057e030402f822b0ace167c39686170cbe07540b787f283ab04a422688fe82df17ec2ff860111a2236c3ca823d082e17c42fe88d3012e21dc29d851d105e030402f82cb057e08ac2b3859f0e5a185c39e82710166231c22285c8812f025c30085ff05960b140ea816f0eee21bc106416f83aa0b2c16281d902de08342638275836605120b7c0970c0217ec0ea84ab04ea129c0b7834302b6076428e882f0bfe234446d8795047a105c09485fd11a617c416582bf0a6e130c11585670a5e162c2cf855b05f61cbc17188c10c321b1c235839f0dee40220b7c1d903aa236c008802d02de027c43684c303aa05147c885990a9a12ca0ecc1d504ea025c25584a7068a00440ad816f0a6e0762277c129117107662fd85ff0c02234446d8795082e04a42f882cb057e24fc7e2416f8bf618040ea8857012e052c2ff88d111b61e5411e841702520b2c162820d026a035c32781b30c36217c34181d902dd09d646d803309dd07562fd8601059609d47db885f0a3a20bc46d87950bfa234c2ff88d1016a231c222853920060754308427582be07e42fd86010a3a20bc2ff88d111b61e5411e8417025217f446985f1059e0b2c15f8537041621b413a80c100be08ac2b3852f0b3e3f1439680110c2e064c25b855d0d4909d62fd85ff0c02234411e8417025217c4069896112b2259c328800f0c3a04fc399866d0b3e18142b3868f04ea07ca436c5fb0c02147441788db0f2a17fc2fe82cb057e130c425855b0a5e08ac02f80c104e91a963f9844d04ee3f7213ac5fb0bfe180446884a7093225fc1ff888c83ab17f42fd860111a609d428e882f012e17fc46888db0f2a08f420b81290be20b2c15f815510da0a3c0ea82b50d4a1864397859f127f159c1154731856a0354352864d8e621932474c7f3089a23fc3b880d28d871a9415a451d89320b4415f811e812f17ec30088db0f2a025c30085fb09320b4416582bf023e1472308c0c100bd147641780c1044e017a04bc09712ba18042fd8611127e1b0c4bb83950a391b0e4ae8611127e17ec30082cf057e07341ca85168c2318042fd82cf057e01ac308409792ba18042fd82cf057e025c49f86118396402a04bc95d12d6236c80681b911d201ac2fd85ff0c02234446d8795047a105c09480430022027c06a877b005a00bc326815f060a18640a786370cfe025c30883a30d860bd2474c2bf059e07340dc895d12d618042fd900511d212ec7be83730a2d40362fd86010a3225da474c8e912ba18042fd82cf059606344ac816310ad402e0dd886ca0131124248440982521022803c64d0e6218da802c4ab094e0b3c1658191068613ba375c61d0dd5400e2fd85ff0c02234446d8795047a105c09480430bfa234c4bd80d30a7214ec32588c710ee185c05e865f11fe1fca800c5fd0bf6180446985ff11a214e429d88c7017621da34dc74b0d35236e02185fd0bf6180446985ff11a217c405780ad0156231c43b855f0fe6111429c827111b63ffe47f8ffd8cca18743a285c89fbb17c439e85cc9f8b08f42cf80d70e663e5637e865091ff09dc07f48878a7640022b2c8870aca275c18989e2912718042fe84bd0a0d212630085fb1092132c44948498c0217ec42488b291f70b3c1658fdc91b3124445ec64d0e621bda31cc61b0c7122ee25f82ee9173035c3b880fe916f1a44391c7390e45229e1e18f5503e5225636e83c28c1b183400148878aca0c64443489389a2215a448c4c5028d21262668848911b15b4466455d8bfe17f42ae80bd0ab5221e1858a0489df18042ff84ef0bf623443ca88571166134400f890690ff17fc2fe80b30162157a439c3e10b3121be25b84e890970b2c1628fc490730cdc17547e385c2194e329813e8c7b187c31e4699817a019a100c2010d32192a3c9c4c51f291e3e25582d1059e00a40544777897618042ff817709d11b1e36385fd0c021ddc26085048eef17f4300859b0a151b96329813c8d8f18042fd85ff117622e402186c700221e3c37287e310e608dc3898a3f11b6132c26688a7109600a401587770f26077c1d6841708111c4e30085fd0e251f8e2fe86010e2617f4300850b03661f2e16582c504191e3e2ff85fb117617f445e853b0a7221cc45b80bd01761f8c3c98127089a09dc07f8417047a035c3b8c65f0e7e192a363c5ff0bf622ec2fe88bd0ee214ec36388728ee317f4300850b036617fc2fd88bb11720b3c16586e50326212c2668a3f0e2712f428246e58bfa180425a85048d97186c38946c78bf617f445e85ff117614e445b80bd0fc609dc22685f1024e010c07f86650c3a1d142e5459b859e)) (q (ReplayFast.packedGroup 6 0x3f4a32fc3ab0cbd185e09486168e0717d47c6463b8bea18ea37ec5f7110d1bc62ff8ff28d9309047eb45db8bfe3f0a2d1c5f70b4516862fb85a081fb049c07e45c78be6176a2cfc5f70b3d04ae2fa85c6813b04ac04e40998256026206bc12901ad034e09480d281a304a406840d5825203522e6c5f50b9917162fa85c48b9717d42e545238bf2148a34fc6fd0d9119a637e866880071a7c00146978d3e1a5a323c69f0c8d196e378865a8c8b1bc432246d58e2a1b52366c7150d991a3638a868c8ddf1cfc377469d8e7e1a72376c74b0dd91c06385871c8cb31c2c32c46298e4a18a237fc7390e05189639c86248df31cdc38d46f78e6e1c02248c6ff09211bd637c84908de71bdc24846a98dea1242353c6f309210ad635482b48c271a9c15a40038c26000a303c6070005045e09281168233049408c409b8256026a08dc125023515662fe8558868304cc1a043bd82660ef22ccc12b0b3102e62fc80b89093107c7f345ef848e3eda051c1330145029e09980a6814b04cc0524105825e041208fc12d023d14b6300852c8b5f17fc2d745ed8bf617ba2d6c5ff0b5916ae2ff85aa8b5317fc2d445a78bfe169a090c12d024117ae2fd85ec8baf17ec2f5445d8bfa175a140c28108b91aae15a84911fb21aaa336c66d0ced2106357813c8d431a8415a46ad856a1ab4355483f813e01920e9c3950605073e0e782bb03a518b601e862c90733cdc33746bd81ea195635e87390ca918462fe85fb0c2120d679b8690906707f409d4831841e0f9434146318d3e18c2317c6f10c5d20be1fa82f8905b165c2ba46c78c021b1c41684d1099a22a2416c6010bfe22fc26788aa90371a447a647f385f21f762ba86c10e4f1c2c393468b8d16292a397c5ff0e5d1b1e30085ff0d8d1a9650986a514a11cf65028a4107da28aa397c72f0e7a20d426588308cd717fc33587dc8d4b0fb451c468b94120fb4516466b8bfe1a94345866a8fe31a4439c86bd05e91f7635288b1099a2102336c7370cda04f23d8cf350d611cbe30085ff0e5d1e564e389d1043625da3c7c1530c1f000c307867e8ee31dc43ca8a0e8ee31e3c3b8479594020fc44b5478f87da0fd44b846a58c021a923bdc3ef0e251dc651a83ef12fd1a96429868b115d017e2ff85fb00be212435284cf11691cf626684cf10cd1cbe435883309a22192389c2f90dcf000c35e87390c0d1b1e426884f099620fa352c5ff0bf6212442c46839f0a054a335c4cb10a919964e38175121518b6084807f00063d14316465f8036076c02684088aaf15242ab84b2868307a4052433f867e12941a0465d876e114425745258bf214921dec3bd014915662ac84590bad19462fe82490aa616aa31dc2770b95188625c88388c3f12fc175461d883611dc1d884ae81ff04ac027844b01fd186e0938273009a03fa30cc003119603ba30bc23d082e124445e80d28c2314cc2dd43a98d02054211dc12b047a105c1d4809a82df05bc11d46058dca0b7a2f8c36100c5172637e863a8b33077c1d680988abb0f84176454d8a5e3ef228ec127089a3ffa207c32905d50fce37e8664873f14bc2594353858a0afc12f42d18a623ed2138c4c30965025e04b87f10fba03ac3d84097812e206c07088a4847717f42fd85bc82df128424c84368153187c335409781ca037c416405f8c0217ec04b805f1ff61fca049c329005d017e04b85fd0bf6180446985ff11a212ac16882cf05960b1415f827101523eec3bd879500be1b1c02788e30032215c38989350a7621dc7df850a80bf17ec2ff860111a20b3c15f82c5059609c47dd8795047a105c25582d1012e02a43bd805f0bfa234c13b844d012614e4463839f1fc222cc00d823a8127024c255809700be17ec2ff860111a20b3c15f82c5059609c47dd8795047a105c16880a90ef603dc2fe88d30be2243c7c6893500360064264804d1166215c42f8fe111f602fa049c4ab012e17ec2ff860111a20b3c15f82c5059605bc1388fbb0f2a08f420b82d101521dec2fe88d304ee113409385f1094e126429b85cd0e7a185c37a872d0b3e159c1ff88cd07e20fcc495890301261242138c5fd0bf618044698277089a17fc4688011073e09c43ca841706a508ee093823a84e30e7c2fe85fb0c02234c13b844d024e17c4138439f80be18042fd84a109320b4415f811f105e038421b88ce86a7049c11e823b81ae1dc407e405f8c0217ec02f88cf0bf6180415f849905a2047c417846501c217f44698277089a049c07e865d0c421bb4217405f8bfa17ec30088d304ee113409385f10476017c3ca8271a0023ff407e405f8bf6180415f849902de0b4408f882f0bfa129c25080c30182233402f827108720ffc2c385ba84e305bc2fd8601057e1264168811f105e030406185ff11a2105c11d84270bfa234c13b844d024e094413888c70a7203f4330898d0c323d5c37383d484e317ec30082bf093205bc168811f105e17f446985ff11a217c425384a1082e08f406180c1119a017c1ff85670b0e12cc13885370a760f8c43b84c7109509c613b844d0b92223c2cf423b8bf6180415f849902de0b4408f882f021a17f44698277089a17fc46885f1094e08ec46380b5015e21dc3ca853b046e105c06185c9119a1cf41ff86170ace1cb42cf423b8bfa17ec30088d304ee113409380970bfe23442f884ab05a2) (ReplayFast.packedGroup 6 0xe244a8853b141600fc51f830905ea1aec35f8f430d0e157c2858505034a12c40d182510b75157e41b89eb06a20d9416e800d1269149e4b586b480bf3fb4498805f097a292202fc527106e157c7f685ff0bf624fc02f89e5149619942c58a2d07ca0f441e186d71e923d0c421893f1fda149c41b89e5001e18042fe82cf05960b1415f81a50356142c1a8836505c20f44495405f8a4e20dc7f689e5127e24c425a8527106e157c02f8fed147619942cb800f0a6e17fc2fe85fb094e128452685b9084e28b41f183d110d223cc0ca8673027924fe2af86b71fda26ca498c55f0965241e01e8f8891e71b7c1e983d111de3ff416f48ef87a20f0242fc3e3017d1ade26084b28ccb3fb40af86650d6d211e39086a8908b28ac1e88a3e9087003c09e4795806e217a2afcfed096217f430085050a0e286441b89e506ca24c40068795108a052c4e881a506a20b2c15f8847149608a451689e50bfe17f447783c907a229242af820b03f2210a477c9e505c21ad45268f5d0a623d9a422c9c702ba211452588478a662932422c2cb057e24fa421c85713651ade35b8a3a8f2b3fb4107815d0f2920f63a485c68e9f183c0a8472f800a3e22372c6cb0e9d1b1e32680d68b23284c4fc8309148d017e02f85279fda286202fcfed0c0217f416782c5106e14ec293805f098215b40db850b06a228ec4d985910ccb05940af8159138d16464f28a09147626cc49881ab001e0c24372456d86ca0d2a02fc53b0a4e20dc7f686010bfa141c28281a506a20d942b684a709560cec4f28a09147624c401d8309001a0b74397805f0d8e1acc23482910c5201641d180730b8e0dec36a874e8adb0b1416781b70ada1594498883d13c915b6498801102be17fc2fd89e5141228ec3328309001a0b743588f371e6a1bfc17b815109b20f94107856d0b22292a29dc8370c0217fc2fe84ab094e0b3c16284b509ce141c28284e9067a0d940c481b68a4f3fb41b988370a4e14ec0af88430962130425e85ff0bf627945048a3b13662924184800f05ba1ac479b86ff05e613641f285970b16292a421c8370a4e3fb430085fd0a0a0d944f28a09147624c4184883d807600347cc4837897e3d9229dc5271fda0dcc29d84a709560cec4f28a0914760c2417a883d0d760d947a18931001a0b7229dc4a709560cec29384991fda0e741b9853b06ca24c44f28a091476003418482dd0f9702dc17a453b9fda18042fe82cf058a142c28284c10a7606da293c49909563fb41ce86010bfa129c16782c506a2142c28284c1097e06dc19d8527108614ee3e58159136600c429d47cb813e056429d88ef134a05ac4d7453b8a76241c0b288f28a77058c0b689c48a4f129c255833b0c0217f41a8850b0bfe0b3c16283910a0a130425e81b71086149c04f85650f96211442388370a762922293c043094e12ac19d806b0a4e00c42b24843859e0b2c0c9809f005e1db605580628a4f18042fe8843108e1db41d284490a4e166235bc4b50d6d40e628a85eca06f09142d650358dce0bd2819c59709a940c618284ea90d706e4435502f87da0be241ac83503e540b60bb900102b6051c11f8299045540ae39086a2a0530fc41e15027841e056a812c17702b5408e10e8150a04308840a8501f82ea056280ec6932037087c0fb501984fa0784169492b925624a4169499b933626641694fb1838a3ec280bc59709b1405610e81f2a027057c0a7501183f2051a807c21d201b05447c8c15f1f21402e0c48146a0131c9c33e4f919f22051a539cc23061629ca7a2c3f11e8940161f682f6a0070ecc17f500182ee05627e5cfcb0b8d0ee621383c486830ee41a04fff87863ff618283e506013fee1f28576954300245504ff3866e3f1a7f3c21f1e813f86349860c9fbb0e145284fd9853207427ebc43b05c13f4e12285aa8dcb1b9416e4fc592fe19ca117c329060108b611782b904593f0e12d8f4c9f7f05ac0a84fbd89720c9c1754fbb849a16aa0c5c18b0b553ede7a4886c9f333dac16e4f9183f207ca7c6c0090c150b9e18282e6837f06fc0bd81589efb14c47de4f4b843e236a7a2c221019929f619482ec94a30c8c17f4a41864e0bfa436c16310d928e67ae83c2931b0c14179497f800e3e224bdc1bb12ef08840a949718c7e03324b5cf5d078d259e33482b492c303344aec373020e02224acc73f0e51243e0dd815292170c9c180490383fa050247fc41d0b5523ee21383c691d312e425948e3801e001c55a48db83fa07ca469c30507920bb2468c57509a20542455c30511560bb2467c30905ed23362ba8571051b17cc14687518ea2171a465c31305ed231e10788c182be056a45fc5970a8522f617582ef060a0f2445cc2f7116b3dc41e148b380123e22457cf890d2a07ca455c3c9078522a6120822a840b08140b98890914b081c0a4488f8b6212ca446c1bf02e20562443c5430df21a3a43fc30b05ed21de53e8009192d21be0b6886d800e04f2435c20f02b9219e0e3815890cb0dcc17f485f811a0014305862900b121660fe885783e621567a5814084e314c4138485383f206940a4484f87a20f0a3a8c6fb0ea1213610f853103ee212e128870a8e97131c177473f8dbe0f0a39cc6070e6f3cdc17b47258a623e6238ec5d90ae11c6e29187158d961bd2385c577078e176421385c088a3114421c4127824e))) (q (q (ReplayFast.packedGroup 6 0x3d9282ec3ef04363d5a82dc133025a020a82cc133025a0e2c0415057860a00ba82ac133025a04bc03183470105414e0008854a0a304cc097806290ab21540fa504f91ce058c4ab504d81a61934361504b88da0a4c08c50499fc207da823c3730105411601f8914a0870f2405f504186320c2447e424795aa2be41848ae2847f091c11f815aa0230c642cb82df2022136281fc1b3029140f619682fe8eb31da40608758a00f0c2417a4405847a105c06a9007013510062028495080140ee12081e302aa0642240c2d7078504862408120a073107c20c8300a06f0d341bf8387014e115421c5019836206b41324f61878615667b082de84ff09fc2ac454986be0bac3a586b70a0a1424192832308b215240d882d308ba0e1c2d98348a0230f4c38350038162019a7fec38b0695293e17d8a4f05d6115c0ec4fed9476400c2964fdf85fe0c0c20d83449fb707944d98a3b05fd3f161c8834a9f6f0fbc1e140a3911a028a0b7c175094e407c4468147038a05bc02f4f8188e20e727bcc15b053208fc02f4243898e051a0b7c16f0486056a0b7c02d077a05ba7b3c177048a056a16ec30905b93d961e889e29e63108c21081d8949f187423b81d908320b4a526c4c70e960d34175841f08e2113c1d882d294970bfc181865d88de1972524c8470b99291e0a482470289061610181848e3f0f1438f88be830b06140a34a3f811a008a51dc3bb0a5909f60ba827c946b071c0ae4a2d9cce0c2c72c427d828a09f40a34a2b8b1a164c20e85ae944f0c2c16e4a1988fa40e24d7c597135e1362509c30905bd283e0c0815894171c9c382465d88361972504c245206e16bc2be8fb4940b0d7419282d2940311fc240851e93f305dc27649f185f60e6a4f5c95711ce2796099813102ea00b24f1c9d305c1278637083c293af00fc00149d39ec20f124e8c3ef1ee9271e0b1814f1f6e19da4e2c133026200b24dcc27f09ee15643a5445b88b611724d9c3b30a26079429649af9f1e1c1a4d2c0cd05f2191c362496b88ee0b4a4a8c5df0b15181600786048e9f086c3a7493f848a3f4c2d7857d1f6524ee2c18fd28bb709342ed4231850a08c43514935889a24c639085ca92070d7c1a543fb82d613641fd815091e710942d748ef81b20cd401748c986da0baa463c52903d20a8428b41e98a52146a053c06700c607a405348c58a52142202fc05f2031197602f865c8c3b017c30e48c380be3f6a257c05f1fbd0b4e02f84ae84cb017c169426384c60adc13248b187da0bca018c4a702ea017401848ad884e224e1b9834e910b0d44434c37306951b96372882a8fb703843ed4851806e3e2238fc6df0e3d211634b81f48ca7003c32982de8ff70d84310479d82be051a2b5c2930b8d15a62b4856b11011e0e3d380c10f051dfe3ce80c30efd1fe63f0882101be22623ccc7990ff603943fc4837813e00ba3f7c6ff0e46136446385748ee3086c0f9473d9f8a21b2372c8a301be1fba2c3c03d0b0d1a96315807c839b06040e6468b801e0b72335c3d105bd199e34981f28c233cec421460186a217fe21383488bfb00fc03e45fb820e06e4044459b807a3e02062c811100203143c3456f86c20d2a2b2c5670bb90d4e29983fe82df05d4019405f80be289c1a9816e8abf0874341453b801e0b82267c6390ccd12ae0b2814e894f05d40a244a19eba0f1224ccf6107850fee7c3870885970fc441642c582be404215fc35105b9017e162859b094e12ac41b82cb0a760cec2af85370942126402f82bf07c60fec39e884511590b3e3728522857f017c16282cb094e12ac41b853b0676157c29b84a109320f8c1fd82bf0ee222b215fc499058a129c16583fb106e157c29d859b00be12ac19d85ff07a228d42cb87711161017e162805f05960afc2cd853b0abe14dc41b86010bfe17ec25384a1093215941f183fb059e28145008a0f07a2165c46288c91186133c2b78851110a05d479842cf906e157c165853b0b360b14167853706e60c2439e8a2b108a164645a82f8859f129c255833b1ef20b3c51d830914110b3e7bc8537094e128424c83e307f628b4345866a858b0b2c29d8837058a16442fe8f79059d17f61b982cb058a166c4e98a1305ea1aec7a48f430bfa0d441b282dd001a24ea2fec55f0b3618042fe850b0a0a069426089b9001e240a167c2c514990afe30085fb059e0afc0e681cb0722145a162c2c5057e1842335c3d11159184612f86108b3720dc335859b096217f42fd82c5057e27e412f85ba8cd7157c41b82cb0a76278c4eb84a709560cec02f86010bfe17ec24c82cf057e1adc4f289f90a2e0e4429981cb13c20fec4f883ed0b2e19ac45881750ac90b2e41b86a5059627923bbc5970ae1161e084807e8597161c260855f00be1a9416782bf03a20e2c2b682ff06060d2c1a782cb060a0f941a8842705ba1ad47ae88ef1459161e02f86a5106e12ac2538499059e0afc2cd86b703a207341c5877705fe0c0c1a2817502b6161c1ff459b8c0217f4283850506ca166a165c2cf05960b1415f800f001a2472352c6010bf60e2428b46658456056a2afc8370c0217f42fd855f097a14141b282d113f224ec00686650a5e00ec526851706e60e2450986a50e2519962fe8601097a14141b28893059e0b1435b81b68abf293c41b89eb00be06e430085fd0bf6292428b839106e6) (ReplayFast.packedGroup 6 0x218c12484fb0a221b9444c8097089a17341d3846d108d14762fb87030b46228c39a84f90d5a076c42e448d84de075406e81330ee604c43c8899509520b2409190ab091a23742d784c91f3a227c37884df107600d400c890c891b2654855826f03aa0374099877302621e440968813024604bc25e9071104e025c2f9848d113e077c08986ad091210443a3889d0b9a1544451448d897a41c4450426f83aa0374099877302621e440968813132a048c09782b1046608f411a87c50fda21c42c0809708da09bc2a985550dca227422684110b9a14743a2804d009e1bec42e87f9075a13ec44f426f82621e4411e87ed04661f14254893e83ab04c43c884a90a6e0754119823d0f8a24fc3f641d582661dcc0ea885d03b603740988791132a048c137848d0912105c30d87ed07e642ac15a426f894614dc099877303aa21740988791132a12a4096812f0cbe225c137844b088e1fe444e82e307c509be099877302621e440ea885d0cbe225c02681db0a6e03740968813132a12a4091861b09de19841f980190c9a20ec06985db02161fb42fb82b483ab14dc06e81330ee604c43c8812d1026265425482c904921b942fa844d01f20abc0ee81df1076227c37884fb0fda226420b83a7009e07540938661021a193406940f984921b9422681330ee609bc44f84fb11320e9c02780f902661dcc12486e504de227c27d889901ba198c07f426f889a17d406e81330ee604c43c8812d1026265425482c9024604bc82683ad0fda16bc85584c901721c5c38c86cb0b921ab44ce823310761f142ed8581112e025c20a846d0de9092606e81330ee613e4281889f1132013c22582490cc60752124c1330ee60eb407cc6cd06a903764ca812d10260374099877302621e4415582ad04e603e4137827710ba21c445184f9113e092400c854b107614dc2f7424982661dcc1d681310f2212a404e84090b92104420b8717113a1fb429284c90491152e42e887102661dcc098879105920b3400880190036004c41d88971f12050c3398193027613742a589b4a18717341d388469f3b077c1d68f9ca18304bc09987610faa26540ed81df0f7213e43f5482789360af41cf85d68e2b0eb438a80b888270e9c02784130d5117164ca90bf20e214dc096812f026221ec04b909b025a04bc3cf829308ca1f6c21f88270b8942fe8388537132a04b409780e501d621ec04b846305121fdc3d7826d0256209e41e873a8fef04c4097909a8fd704b409787eb01be209a3bac99509520b242d6878d026604c427084df006a1fdc4898019003e1dd23fbc12d025e1ed406f87f691430e7c450499d803208e404e80f90d59228625482c90b5a04cc3b981310f22138426f883b006a0064489487b89360af47da85d68fdb26543f688a08dcb2654096812f0dc9200614485dc8fdb04b409787ec8f8b2654096812f10f6200407087c4932b267448c90b3132926764ce89948fdf165c3f749a387da22f24cec99d0699267e19d802e933b268c838899f05920b0c16682bd06a20d7c4c7800d217e0b8435a8f5d111e14cc4cd89a1069e0f0c1f6899c911f16fc2e084fd89fa223a4cec99d0712264285fc2c905860b3415e83d1133542ee25a90baa17b14142d88516a17714a47d990b90b62141285cc5290a3142de1c8834ea16b077c291471b83be0eb438d50b386ca0d32858c18902891bce1f6855e8d8f1b1c37950ad8bda425c2f54a17825e04b4098877d0816105c3d3857f0f59166621a80d6899704b417d83891012132c50b456b88da15aa089c113075a077c35582b501f617247ca85990212034a089c1df022541360ef8417047a09dc85681138226043482650af9f2a034a856c277089a0eb40ef8417047a1aac0858616a15704b4409812f05260a2c04b858110f542a67ca8415213d429e22685cca14312a40968239046a1fdc3ff85550bb5421625482c9025a1d4c3a385dd0ace16ac29b8551214115fe254849b05920af42bf85ad210a16aa852c581012d428e09680df02661dac13584a9059219442d68fd3211e20ac26485370b9a1d0c36580b88b0312a424d82c9057a16042d690851fa542862e6882aa13f006c06b5043825e04c4821509d87de0f1a84dc5530aa202fa84cc0110685425e29985bea12b15543f35093826604b43b181df10294246096812f102e03843ec47db825a04bc3ed4829826604b43b183ad07462054287880c8f0304b409781310f0203843c347ed8fda037c414508f81be1134415478d825a04bc098878d01be1e124b3c6390c252066060823312ce046a3edc7db103142361b0856f069a3ff446182eaa1171b1417a4f6185fe0c0c18283e51ec142260d5813c825311bc1fe4125825204941f780c8a10f195c078410588aa0412842cf7d0bad11ee23d811e849309242aa85aea10700f400143d987b20f74169508186be0d3283fc041000541f618083b106053ed62978fb4a0f70a0c83cc1e1036d41de29985c0a0eb195c07a5073869a0ebc1a750718a62173c2df506f876614b24dcc1b3098240fc1b6850913721432836c0e503e9289e0048a26a0d7240c238834ca0d30c9c25c84ea89430bd425086c08c13182436c506785f23dc41e050658bbe145a822c133025a020c8225063826604c401750458ada4112830c3f11ead411601d9044a0bf083405f4f658002)) (q (ReplayFast.packedGroup 6 0x1ee40988785059212b416680110036024404787df09c6064c0c8852d0366071c48a406f825a04bc06e87a902621e1409987610faa265407f80f900d6042403780710f7e1f9409581130556099c3e180fb0fda105c069812f01ba03e4035812d0f5204cc3b0806f0f7e01c43f2812b0faa265404b8111050e20f43244113825a04bc4ca80dd01fe03e403587a902661d8403787bf00e21f9409580970be6044408487d5050e04c43c284a90592048c08d81d50fda044c35086c30e9219342ee80d50ace10442d585510fcd075620b823d0e6104ae16682bd0a2a074208dc12f01ba04b43d481330ec203e44ca811101fe1f5414381310f0a0b2409182cd0022006400d87b50fbe046c3f685f7047a1a843a481d50b8e08a404b40f9825e03743ea899504aa04c409780dd0f0a03fc099876101f200643da801b0fbe046c3f6823d0bee1f5409687a900220a1c1648123059a1a843a481d5025608a62d884dd0d6e064a095c12f01ba1f5409687a9050e04c43c289950592048c15e809720ee11b440c812a83ab04bc06e87d5025a1ea414389950586128c22e84bd104e025c23685c6823704c409784a92136176a07cc0ff01f204bc06e87d5025a1ea414381330ec212a416481230136172408d81d50fda16ac089865120e21f0c46f826705690756097813301ba1d8407c812d0f5204c43c282c9057a1014060812b84561f2208dc12f026603743b080f9013618cc3a485c90faa04b43d4828702621e144ca856702361fb420280c1018604343e487e90bba162404b411b81fe04bc06e87d5025a1ea414381230226046c15a826904ce1ee43e184ff01f615e4259411b825e03743ea8995025a17e42f988df0fd6025c2d884f10965044e098812f01ba1e1411982350f921f0c2c080fa81ff03e409780dd0faa265409687a901ce0a1c09987610dca03fc2418449088a1fe43f38113012e16f408d81d5013618cc09587490ac90756098812f0f0a04cc3b0801b00261f7c7cc81bd85c627d2095c12f01ba1f54372826d0bea04b43d4828702621e1425482c9024618d42e48721056a04ac11e85370b561fb208dc12d025e03743d481330ec20b3415e806b00de1efc0e880dd025e04b43d481330ec201c43f2806f0f7e2654089809701f21f54289856b059e1faa089c12f025a265437280ff08921fe406e87a902661d8424d82bd02261f9408d806f0f7e145450c85eb0a66223a08dc0dd025e044c3f286e501fe11143f3812d132a11243fc84830faa09b42fa80f90f520a1c098878502661d8409188190f9216043f6823d0c260ad431c86690136046c008801b01861f7c3f482fb1091044e09780dd0dca03fc22287e7025a265422487f909061f5413685f501f21ea414381310f0a04cc3b0812300e220643e485810fda08f430986390daa026c008801b0fbe2124178837881ff1b9409780dd0faa09b42fa80f9025a1ea414381310f0a265425482c90246172c39d87450e8e1d243568233047a08d43e487ed0f86160404b846d0bba1bec2b38411212a16aa07cc12f01ba1f5409687a9050e04c43c281330ec226542548123091e122c1d383ad0ff21fac27d84f70dca1eec2e587470d5a08e4119823d0f6a1f243f684e1141103764ca80dd01fe044c12c80f8822704cc096899501ba037c3b5812f0bf217d43f5882b09ee13e44108069009e235207fc133025a265406e80df0ed6077c3f5812f03b61e6427d882109f2423c372826b0c761d141f980fe81f304b44ca80dd01be09ac3c68123025e03e424284890816104420b8415104a208c3f6881d0afe428404b86ad210903e6096899501ba037c3c6812f01f208cc11e8235100e1fb43ff8581012e03ec372908f0b7a18ec3a2873b0e92044c23388250b061dd485187ea822704cc096899501ba037c3b581230df60eb42ee87eb0ace1dd207dc4a90586128c328855320ee117207cc133025a265406e80df0ed609ac3c684a9024604bc25686130d5a1a8c15a86cb0e8e3e7c7ca90a9103a03e407d86ab211e112c22387f901ae208c27b801105c61fac1a284c91f3903ee4ca80dd04d6120c29187eb01f604cc096899501ba037c3b5812f09f2186c3cc40fb8b961b9207cc133025a265406e80df0ed609ac09783a7075a1fe43f584f7126a1b9206ec995059204cc0968123025e0af409888130f221dcc06e81d504de12343f685f7082e03e425e9071104e025c149846d0226227c28e84c901f6226c4d988631f6a075c037861310321a343e281bd029608a207dc123132a04b440981330ee604c43c8848d0fda17dc20b826f01ba04bc07c84bd20e2209c04b82930226227c23681d5074601c407d81db10ba13e4372844d149103ee30986ab0c7203ec04c40f982621e4424687ed082e17dc13780dd02661dcc0968813132a048c09782c3094603e444f904d03be0eb408988a30526043c085828f0516117404b840510c61f142d880110032006c41d889709ba40ea07cc12d1026265424d812f095a0b3415e80f905260a3c04b88630a2214b42a5c5eb0bda09262998fb281f304c43c8848d0fda105c2fb826f03aa03740998773024604bc25682cd0a3a132429682490d5a03e43a3885d009a24cc03484f7214e1b92124c1310f2212343f684170bee075406e81330ee604b44098995024604bc0ed81d710ba) (ReplayFast.packedGroup 6 0x11940388781082e17dc06e40c1825e01bc4ca80e102661d7c07480710f0208f416482cd0022004c0c8903b1f12052c3e28695018207d4111409b825e01bc4ca807301c211940388781082e17dc09180c501361ecc06884910dea1bec31e84350d9a1d1408887b701fe03e43e74111818a04cc097875f0f0208f420b82c9059a13e43ed86fd0f82050c06b80110036064c27187cc81ff04cc097875f095212b40ed8051013a0d5c008801b05aa1f34271834481f3031409784fb09ee1eec2e587da81a301bc4ca807301c204bc04d87b302661d7c0388781047a17dc09683a707460eac3e787d10f9a13ec27187b701a2076c04b82930171026e4ca806f00e21e0411e84170bee038409781330ebe048c3c08465018a026c1d387cf09ee1f6c27d87bb0032077405c85cb02161d0432680d4818b04bc21f843d0fb613dc3e7409b80320774047c08f092218f404d40b9826604bc3af812309160e9c3e784fb09ee1eec3ed86ad0e8e172a039c071132a01bc3c0823d082e04cc096812f0ec61e7c22080730fea006405c80c5074e0eb44058815009b13ec3cc8273009a13ba05cc12d00e61fd4099876300e201bc4ca849b057a02e41d383ad1052202c40a85ed0bd613dc84b40b98f0204b40998763003204bc3cf8441047a105c2fb81230586128c2cc87470e321244230863b101a1f6c22e85b1017220547d980d08173133405c4073825a04cc3b18995025e12b416680732126076c0eb87990ffa13ec40583a7018a03e4288852c80e701bc096812f0f3e1104099876300e226543c0823d082e17dc0918073012e118c048880901f603141d383ad0746202c40a880d09f613dc4d987990fb61ff413985cb052240aa062c99500de04b4097809708c61e7c22080710f02105c2fb84a909360b2409182c309460af409886fb0e8a18ec3ed845d20ee185c11583ff018903ee09681330ec6048c26484e301f5024600d83ab0d8d01ce037812d025e1e7c22081330ec601c44ca8781047a105c2fb8123012201cc26480f901f71c5440a40f989360af4294854a80e704b409987630952048c25682cd01ba205429680d11052144440686a709221ff436884350b3201cc1be909f00220bc41a1880881bb048c38d4091825a2654037878100e2126c15e84870856118422f880d10220244068881501ba17b42f58a150b0a16fc27e834c81bb04b40998763047a105c25484ad099642d438b87192152166484c880881a312b4166850f0a590246096845f1022121c24d82bd0992024429288150a5217b42c28fb2812313240968461101a04bc3cf84410f0208f420b849b0586128c15e870f0e221c847ea863b0b421f6c2b3845d09fa286485d85ec80e301bc4ca84a9059204cc0968123025e04c403880e1088203943b18787102e037404885db0b5e1bc440484c901a2205420a85f901721c5c85486fb0466118c85287c4812301bc4ca807101c204b40728817088204bc29b84bd20e2209c3fb80970fb6118c13b85cd0e761d2404882a90b8d024629b8071132a01bc07280e1025a205c3fb87db04ee11042e687430d961cec3a4812f097a41c4413809708c60374099876309520b2404882a70bba159c2d684c909c203442928814812314dc038899500de0394070812d102e1fdc3ed8277088217343a280dd097a04b4098878702661d8c25482c921522024272809081bb01bc4ca807101c204b407281310f0e04cc3b187f50032037483889c5122503764ca806f00e20394098812d01c2205c25482c90b5616bc7d9857d0af614cc062898081a30eb41d5881509be2022038c06f132a12a41648133025e03e42e285af00e203743c0875f01a203ec1d683ab0fae137c3e640fb826604bc3af87b30032077407d809a81a304cc097875f0f66006411c812d0f3e0b2425485af0992042407f87d701721c5c7ca80d081ff04cc09884df006a239a07dc133025e1d7c3d9801903ba08e416484a90b5e132431b85c90c9a1c5c29287d709be1f3420a80d681bb0b24254806f0b8a16bc26480dd0ace2654099812d025e04c4075875b0efa03ec3cb801901fe1eac26f8529006a242207fc12d026204bc4ca806f01d61df4099875b003202e438687170e9203fc50b8801012d03fe7ca823901ad01c64ca806f01f20b2425485c50b5e132403885db01fe04cc0968123025e1e043af879f0fae1f3407484650bf2077c1d680b9082a006c38b85c90d3e1bec04e8321087a10ec0068f6c81ff0b24254806f0b8a16bc2648995026604b4091812f026203b4075875b0efa1eac3d085f903be0eb405c841500361c5c36585c90d3e0274190800d00061ae407d86f5087a3f5a07dc06f132a04b4097846308be025c2bf87a681f304b4097909101d61eb206ec06f09520b242e285aa80e301bc25482c9025e01c43ec85c50de101c6037899509520b24096812f01d61eb485f86f080df265425482c9026604bc06e87d50ec201bc0ed81dd03be1ee43da87eb09ea01c43f686f109c202461cf85ac80e303740378995025e1f54099876103be1fac03881dd0f6a075c3df82af025a1ea40988785057a105c04880d501821b243e4409181ba01bc86086e5025e04cc3b081db0f7226543ea81df0fd613ec3f08449055a24c4325408f8212044446c80d480e304bc099876103ba1ed40eb87bf03b6)))) (q (q (q (ReplayFast.packedGroup 6 0x2e20b4c4b5180a0c2413a86bb1e861bdc37c82db09b2134c29f8169074a148c2248f9b06a908e611c84051801104e255840b832a04f2202c4b5182a31541f9c165001e0eac0ca819f0c210eae0b284ab0cfe19dc7c48f49033604f21d3c13f07473d241bec68f1e8d0de6196830086af18fc065432183fa1dc2167c13f0a7a1362157cc5502ca0c2415781950c090abe007830909561ec416f4239847231846018c29001e2fbc145c04104b63f847a34275896a15b46028373200d08e611c90b3084e09d414583d104de3132145c28b078a1b5c3708f430d2e14ec1a8834b071231345f582ad84b63d1a145c00f185e30941c4834b069e0d44213853b1eca3daa11cc2ad055e42cc213823907a230bc6048bf5001e010412d8f891ff21a541f281f7041e044a11cd0b3084e0b3c0078239078a0f9436c86e102263cd4001820f05150bee0209034859f12d42b690b3180a0dcc213830909410abe5fc8c1d181e0f440fe90b3084e3d7c12d8be4855b0ab41e88c76855b0d941a6834b084e0dcc1e286d9096a3cdc17a830918d90aae1a8853a85530dcc0dc851e854f0d8c16942a388720062149c3ef04710a4632e834e851f01045f7428b833e054a13acbff04df0e242b6426d979e30241f783d107861b6479b82f904d70dcc2b64269892a10e212ac42704a909661f7907f13c109561a8834c84770d441828f9884730f0c36c86d71e6e3d0c170888505f108c60049010812b104404a4229898e1522051c0a302df27940b74223898e293a0eec2670461075e1918a0483ab29341a541bd80164222095c35f20d5024625f80908243130c2ae411b897627e2089c5331f410446299895081ff130413a40fb853611ea07cc4c1207d038e151812081bb093c47940d5883a24ea068c4bf1191031626382ea81830d441a540b987a2026e80283ed1169025e004831905bd02461af840e80e714a4274407186121a2a037c3f505ed0136229845c803707840e54019893604b409782bd132a01bc00c80e501d6013404b801b0906121c23087a500e21ebc13685cb0e861b2c856812f026604b43ad850f216a1eaa038c12d025e2654026809700de006407580e50036121c241807102621df411e81330eb617dc09180730b6213f425987a309fe1e6402883550d9e096404840738586128c43d845c8037265400c8259025a04bc4ca807100de0064072813101d61df420b81330eb617dc039871901361e6413481db0036122c21f843d0f5e1e8c27b85230f55006e3a3812d024604bc24885cb00361eba04dc12f026604b43ad8123013612441d383ad0f4613ec3d5409b825a04bc04d407380e22654037801901ca04b4098812f01d61df411e81330eb617dc09180910f3201cc04dc43f087a1ebc28187a280e72654097812d00de0064075812300e217dc07281330eb604c43be823d01221e6420b80730f5e13e438d87aa812309a40ed86ac80e701c44ca806f003203940968131025e03ac3be823d082e04cc3ad85f7024609b42e586ad0e8a077c0ed86fb0f561e641d384fb0f450136038899500de0064072812d026204bc075877d047a105c099875b0bee048c2318289009a1ebc21f826d0b961d143a386fb0d5a0e9c1d681db0f461eac27d8798809b0064144806f08c601c44ca80e5025a04c409780eb0efa08f4099875b0bee048c026843d0f4613dc28187ab0f32077c1348fca809b2654037801901ca03ac00d828908c601c40968131025e1df420b85f702461d4200dc12f026604b43ad83a7075a1e8c27b87aa803301c42fb806f132a04cc0968123025e1e0420b823d00e612f4838801b01c211043b18827012e118c048806f025a04bc4ca8073097a41c400d80e1104e025c23181330ec611040388781082e17dc091841300de265400d80e1025a04bc03984bd20e2209c04b846302661d8c07184410a6e01c43c0823d082e17dc4058019009a04b40998763024620541d686c6812b035c1eb808f9f9e192a00cc12d101620240998763082e17dc25484ad0022006400987f51f123e6407d809b068a1cb41718fcf07ae203a00dc07320e226540378781026604b4097875f0f3e03a4047801b00261f3404a843d08761f3c7cc81bd0fa502560378995025a04bc3cf81330ebe1e04047801301d23e2400d801900e612f48388827012e0a4c232853700e208f420b85f70246025404d87330e6a1bec35683a7075a1f3c3eb84fb09ee1eea04dc707047a105c2fb81230b461c6c26b4095825e04cc3af899500de1e04047801b0f9a00643d9812d0f3e01cc25e9071104e025c149846500e2105c2fb812303be076c0eb80950fae1edc3de86a70df6138c27c869b0e8a1f6c37e80c0811f04b4097899500e612f48388827012e01bc3cf846502661d7c29b80710f0208f420b85f70246026c06287d7011e0ab40ed87b709f613e43e790c30fb5023e09781230f0204cc3af812d0f3e119406287d7052602e404740c583be0eb4047409b932a01cc838806f085228da039c12f00de265403980e101d21e04062843d087610a43e980dd132a01bc03980e1025e04cc3af809b0fae0eb40ef80710f0208f420b80d10212035432786cb0a45037609787cf02661d7c00d80130f9a3e6417189de81a304cc097875f075a077c11d40c5826604bc037899500e603843af809b0fae) (ReplayFast.packedGroup 6 0x2843b685da804f009c04f8365069a0d2c41f8063080a4154238838307220694055810305a620dc01688ef060a057c76f8dcf1dda17247504405813e0d341a5883f00c641541b98383072206940558103095e20dc01688ef060a108c30e815f080a379475b855d108510161a68427080a17742f588430b4117ae33986df078e0fbc68445dd8962172472d81fd106619bc33986711e6e1b7c34988b1078e07cc1f7820f0b1e336a2e4c3d10c0910166fa840507a23712202c4051941009e02185cd129209b461a856f06c21724013834d0bb611c4169843118a117361b285cc804f02ac05785f1004e0ba22e4c3db0b91176e05083b1005d17361a5834d084e0dcc25f80430b9609b44e88bd28b97010c0b48c388b930cd417440b786160f4405b45c586160bd22e1cd7915f241fc185908a8b7f027c14f8475010516b61f782f880cb069404580648b4315b41b98cd92166119e1f784668b330fbc3048fb68b130f4414945839ed6025a247c3d3091d0a7e04f8f3f01060a7c08f4581869e0d2c213835113c515ee1f7856f06c20dcc233834c880b0fbc20245538dba3eda27fc37301823e6205bc2df016e122e1f782f688bf3cdc22f412987fa04a423b834e847309947f184a907f905a60b4826d091608e21bec4ef04b60df2245c48b09fe15ec161855289ff13fc00781f90af602c40da806706a214ec3f186b902be1a5c0ad820f03e6309a27fc365016215ec0da80668917132c600423982d209b411c82af02d209b411c848b182a12d40fc8c5718a631540b284ef0ca61b5c7ff448b82d209b4600823984de122c1378c072166109c11c86d7078a13fa2bfc2a705a60dfc1a54559869e0d2c23784508a930e1c15344f7865a00ca136c26d02d113d6097813300c109b62a4826c889311c421c426d84da112462244ef801e13d2224c26d180213bc629426d83f212d4859842704da2ffc6268c471892003c27b83c484db42cc213856d06e612d4224826d180511260078559089115ee11f820c8acb04fc2aec83905e9138625884e08ab30a4c27e830917b5152e7aa83c28473003c0fc8f491e86050429d81a506a2400a0b4c169208615242a58c57208615242a582388aa7152c157436986d20284032436f86de040c033454b888a122a2a4c4b504ea10542a482af06ca15b41b9855318c231a45ef830907de152a2a9c3d103fa2fbc62e825b06121fc40fa455186163e622a5c34d0696109c1b983c71ee20bca2a4cc2907a230ba0bdc2bb058e05ec33242a786b60a9a2a2c15d115205622a1c18102b50a5e14a82968a4b05b4118451d84b607d2289c34f20e625aa14bc29702b90a760e2815d053a147a287c5df0b7105f60be815a89e312c428b84f10b71142e020850384b63f840fa4491870a14ac28d444b827e199c33840a9a09602a439a41af836a06bc132416982d2112c2488c5309ff252c2228c5e8923124462b826f18dd1246248800f096a13fc61381fd0a061ae433a8697099913fe13783650ada42cc21383c50dae13fc0fe8c2c8a07003c29d82df06a20c1418082ff07ca13fc36b83c289ff3d2437c813f028215140af81a50b8605644d9850a89a307f4266444b892213446298c47001e112a268c491001e13446268c5705262f7a268c4d1188a1344277c4ff09de2f5a27fc4c90919134600784ff096a42cc6248427078a1b5c7a48f430df20b7c61281fd09a204fa27fc00f052612d48598bdb084e0c2427ec9d305bd13be0078fb709de315227bc6d709eb3d247a186f9027e0b7c268c4d10a8513be184855889cb09541e244e18bbe163226fc6730d2a133609f815f204e07ca248cc010922132e4a18445180d12860c080328923300c1368bfe891f0954170427584ea3022245cc6f07a2317a0b4c1691836301c0b484b507e6319a1e0c44f08ae0d320b4c3c1055e05a2244c165090d0abe62b823987a2314a0b4c23902d20f041578c450912316460a8c5707ca003c180830505be1ac437f848b091b12d462a448b82ca405a244cc59182a315c62984b5001e31540b2859707861b6436b86ff1e923d0c37c9033027a14ec29f8521034a0d442e1850a890f08840a88483a01220b21e0c2af078210541c4834f0696410c5254415989a0f4462343c1855e05a411c83c107ca1054241848587120c0a241cc4707e22f52236c1fd202910561378c4e878311b41e08415188e252c2224415882a0f0c36b8f430a760d441a5838917a9105600783c30db21b8479a8003033e25da1e0cc4f18c60e241a7834b084e0d4420a83c088db2514609844587120e961a78a4b06950abe0b48239055e0e942368c5308da31842368c63088a0fd45ec444588da318c25a856d06e60be435d86f7088a317223dc38106b60d2a236c3d118ea315c1f6856d21660dcc233c4271ee9118e7c7845f8dbe113617c844186e623ec1a743a5983a0f4460b42af801e0e94220844b096a0aba225c4b50ada0dcc224c43d06123172220c4b5001e110462c8c5506120b7c05b9004888b05941849016888312d41b2856d080a0dcc1f68c6b061210f63e582de882b1b5c7a1853a880b0d341a5842706e6419a1d2c00f183e307425a8c1906120b7c35a8701117e07f46074169847230240b48bff04de30020b4c16904eb0f446014169981612d4602859717f205a460040b98612)) (q (ReplayFast.packedGroup 6 0x197e09480ab097e2e4a25bc3e903fa003c25b864f807606ac79c44b787d2003c145812901562d3a1f4c12907d212f425f8eb887d304a400783e90076000c25a83e70c9d0fa60078129015612dc18483e9169d193e25e8f18896f2eec25b8bb688ab003c094864f07ce000c01c8d448253197c22a8129097e32f22e0c5df0b8119b60b281bc8cbf115409480ab098212fc6d58b7d001634fc1f780390bb916260b2866d0955115625a81290156162459a800d18fe331422a8bd1097a332419f8391198d162625a85888cbb003c12c4589825202ac25e8589170a19945c4463587a233222c4c00d097a0eac2c48e888c130f447db455d8072000a1d5c3090cbd04a6260812885e7122c7b88fb682530eac09482f3075604a417884410d2a172425f8d191b92096c80d81f70c6a371a179c4bf192d04a6094803b0756003432e8c7b0c12003422a84bd0aba16046508391179d04a61d580ab0d360eac34680ab05e22d14598825b05e61a5c80d81f716d2083c5b3812916d51a6e25f8b5e8d1b02ac5a2840b1661199e01f83b88ccb0c24330c3ef07a222d424543bd805a0ef401944ff89fe40d232fc48b0aca1aec2138f43057f0afc1a6425584aa3fe21dccf6d00060d4437083b906990eae05583ab001e002c25e865f0d2a110425f8b368cbf12fc5a582ad17310eae25a83ab08820f4c25e84bf0cc202ac32f8b370ca62cfa331c1fd04b606ac42a466180763e22060c39101810eae25a86950ce619840d5803b037a050432e815f03fa198c1d5866504b607dc107815b097a32da332c4bd1919198e25e8d028cc31a5433980ab0cbe0eac330804104b619747a384bd167d19865a384df097a07f45aa465f96a22cf4205c0410cb90eae1d58165081519761f785dc8ca70f44509463380723e22055c4bf01550d6e1908f530bdd040e315807a8157040c0558e570982040c055835b097a3ae40008dc10c6642cc2138d5519a6096c0848f470ca303d432d869486b702ac25e81031d7213046e0828b1aa902ae1ad81030ca619441ad84bd0206351483f86b9015639f418483e88157040c17884bb0156009c1a88a27158919461ad81030ca2194e00784c11b6119461ad81031a8a1154327c4b51cf9192e1c885be8c7b083c51a45bf8b7e0d3a1f4c04120fe0fa2240c2f5110a0b7221ec3f5043e26921adc4c1087902861ad80a1069510f61788481087918e610d890e890312f408186390902347c64e803f021218f2324c1bb1fed18f6081825b096a15b46f190b306e60c2421386bd05e9120600781fd090219cc34a863b828206647a346399bce35f467e800f007e096c084860b0cae03d421390b28c6f0fd4066461782c61abc09f4481807e3e2222ac309007a420c1f4cf990d8a0d4443482f487cf0c2436286b905ea221403843b586c60d3422a806684ef096c42241279abe096c730410389820bc409382770ade0d841a6810308e201ac1ce83b1076a0ba405985f084ef049c240846719ad049e178843d097e185c240804308ce32f464b8965190200f425e856d216633641b9842703fa3ddc7ba8cdb07ca0f9c1f4825b1e8e3d7c34886950d1e0f3c79b865b0df2337417a80f302220c34093859504ee1502231c4630cfd18d610781298226138420e81288bdf05942f7424182ba09040ac444187de3e3c36f84410b5918ce178843c83db07b40c94617896a185a22fc69108be1a5230ec9710d21186e7c98f4480ef0fbc190821b0d223cdc31f8f350b5a033403b81528c2f12042b6836506e60d3421389d1097e33522e6c1090b99184e04f802c8c2305d443344fd86e61662240c4c109f90bce1f786c50dc2120417944fd86ca0d2c1b9834d084e13f423384bd0aba0f1436c8f3705ea0c24304c4b5193d13f623384bd001e0d941a58373069a109c178843d09fa00f430380031e6e1b8417a8309078a0f44302c4b51a0513f60078c8d07a212d427e8309191117e62ef851888cf0d941a5837308ce0d322f7c21b02a117b64568ff88933126429d45eb83f204fa2e6c62b0c7e17322eec0030bb71b14370844c85e7110417945cd80fe21ac06645c3843a0ea22b2c3ef1ee6122a21ec36501550cfe1e8858084db3cdc802424782be00b2055c4bd0155064e0ac815d0482064a055c10304da0d2c1c88027048e0cfc21e85651e3a0d2c1c883731cfe07f40558f168acb0d2c1c884b91d6d10f61238405897e370219fc34b072212fc56c424786960dcc25a8405001e091c18582f50d8a0cfc18582f50d761bdc7a4800f087a170c167c16d059d091e202800f05aa12d41a583731536091c17d440586960dcc2b28aab00120bd4362907f1a3d0cfe83f8d7c820712f41368027097e0d2c202834d084e0dcc19f89d10b9a33641a6842706960dcc00389d1197a07f425a810319a9173625f8a808b432b6425c8b02867f27442e685db09920bd43608f5d078a168425f833e8b9b173418985db897e12d46e145cd897e2a922e4c4bf1b8916861e482e9192d10161a6842706960dcc1c88405001e27442d084fd07a234222d0c34d084e0d2c1b989d106160c2425a8a888acb0c2c18484b5155915761e88ca2880b37d455783d10616002427e426d897a1014021826d097e30d2202c4bd0b99039e36c8f570c7e039c066410382da0c4c2b240ab82da0c4c00385648143) (ReplayFast.packedGroup 6 0xabe32881f6842706ec255412987f2009e1c983028003130401382130002003c00482af02521af43468aa907a236bc68e864d1bbe13bc600857f1bb513be19589ab0212096c2fa84271bc2376c22ac4b10bbe13c42dc8393070a174416942af823e003400782af163212f40b442af801a003c00084ef07a20abc084826f08a903c600090b30ada0d942138373078a1b6436d862b0cae01ec078808b01ee018a22acdb516ce096c85984270be909be137891b08890abe4c182ad888a348a109c02704260ab415786bd07a2123483f8d1c855f009c10982ad055e12f432f8f61091a0e5433a8f870d2e115473a81fd0c7517de0cc814088ab115473b85ef0bee38d232fc3d108aa17dc1f98e348bef03ec2fb42af984e12f41578c57091a07f433a8697027e07cc190815f041e056c60a42ad823e132c08f84bd0cbe16041bd83890d2a31bc5f982ad1859197e08f83c907a20cfc2228c6e8b43033c05f4213804e084c2d086bd0c330f4436545a18d960f4401f869b0212181c31f860b0cae0f4434d8f8908aa0f241f984bd1cee38d412d84df0c3203d40fc80f7077e02fc06780c88427009c10986cb07a213be25e89b5088a37d2109c0270d960f441e48027097a12d419f84451d1e11141e8806b04260f442d083f31c8d0cfe09882c3025e0b2482f4213947a1114793402780ee084c19f800f001a00246e58b61154e12f4013433f842601dc19f8dcb1cc601dc25e8ed707a212d476981fd09de1a3c7a3825b1ac10cfe3338077097a1b5419f865f184a0e44734465f8cce12f436a833f00ee197c5ff83911b9d197e1bd81fd0ce61a5432f81408dab01dc626858107223bb2333c07707a21b5425e84b5082a39ac6e88ee70082096c03b8f8907e61a5471481f7041e28d47764213842601dc000800f001a36b46e58b611a3612f4859810904b6374421383d10be9084e03b82131b96398c25e84b5007e3b5c769860307a207f427742138cce01dc1e886d5097a12d47358ee7042638a41f98dd08dab12f46b346d380722c82368c6e10d723db416f8351060a0d3418084271e651b3e33f81508d97275c24646b187ca109c180834d060a0d4416d457f83a60e541fc829e813f027c03145498a9210cc218857e83db00f47cc4085872a071c43386ab03da0212355c395038e219c042802905fd1a9e07a80c703ed19e632c80f48ccb0e5479f464d87e2087c4ac882c8a930d3c2a4834c86570fdc19583008c930a640e545f59f920f122f6c3d30dbe139627282e0823f416408f45a198de084c6c545418712111425689e51fbd123637086b907733ffc16f437b87a61b7c159c4e50a7503ee0e981c7146a0e5407d80888563096c324429183763dfa109c10904b601041dc86070c16084c1df9074842700f42f685cc832f0fdc180411f9ffa0e2c17f8291060502ae500811e80ef065c03b80ab1981065e1098196842f12d4739421380ee02ac25e84bf096a39dc72a86651ce5065e03b80ab1ce101de055819700ee069e25f84c11b7d01de0cb8077015612fc6684125897a336203bc197015601dc25f8ea880ef02ac0cb85f507de0acc12d8f470d223cdc31f81250cf20d6c10d8f7f00ee16b4066848d03722572092c0ab032e17d41f782b304b63d1c34a86df078e10ac7db83cd079e1a4431f81251e6e0a2c00381a7019a032c08482130b5a0bdc186837b0da61b4432686a70562035a109cf470d2218fc1f780cb019e3cdc0fe80ab032e193c109848d05ee071c18285a1106e2eba109cf470d2218fc1f780cd020e3cdc055848d0b5a0dcc04441a7841e085c109815b02be07f41f7825b1e8e1a4434a868f1e6e18fc36f8f490df204947db83c710660f3c1e6842b0352069c2d682f7074215043554679897e3852159c0ab032e17d422a825b05661b54291c21b0cf217ba159c0ab032e115435885f50bee096c1f782b30d9e28d40e3820f03ee1a4479b863f12c216b2159c25b07de0424364819704b6083c10f821302ba056c0dc815f05661a5c29181f485670fbc36285ad05ee0e841bb830f0565148e12d80410c2a420c09c81a285670fbc37087091f6e0f1c21d83d70dd21bac7e786cb0e661aa42cf82b30a46135236ace3509863852367c4bd18ad1b2630e81f68bef12f478545f5897e354a2a0c5f50bee1502363c3c7019a03ac0fb46b193ba130c50e4197832e1ac405584c119351af626086bc8d87130425e8ca28d6313043588309032e02ac36186611bad1b0e0cb80ab0d7b12f46ee46b1832e02ac3464605897a1812357c4bd1df9065e0cb800f097a02ac6b686ad85163bf232fc19903e9065e25e80ab032e197c67983d103fa13bc3478f4704b632120cbc00f0156065c35683090d3e010434d4197801e0f440fe85531f6e1b5c3708f490d2e05040cb81f48d5b02ac22a46a38612122a346c4c10d191a8625e8cf28d3f1b9c245469b897a35ca346c4b51bb1197e25a8cee8c6f12d46b74455896a12f478243e987aa28c45178fd08253003c0068b6281570fa409480ab08aa00ec31b4455898204a41f4840507d204a40558455001a18de2608b6488ab0fa40948455096a13046f144b7821218da22ac00308a912063ee806e88ab0c2436286b909010fa609483e908aa12fc72b445587d204a4055845517050fa61f481fd096e197c327c00b0c9d))) (q (q (ReplayFast.packedGroup 6 0xd4429346e5995e025c00084b319361c04246c00f07a2194424646bd9a162f742c5c25b0e2d025e2c586bd0dea047c15180010966025c10d86e50082096c32f8f7f001a06ec5938c7321660d940d985b30a191b960008d8d1b1e1bec3928714812f1c6412d80971c92306c350c21f07e2406c084861c812f096c02080010d961b9430a86e10d72025c1f8901b07861a541e888b316161c94587409780023cbc3508f290e4a025c1e88f2a8e3300046c68d371b1e1b943928d830dce362a37ac2a300020b542c2902d0a811af635e858b0d87052c00084b3023e0a8c361825b0dea342c5ee8717843a0a4237ac44507120af41668981069e072c2db851e8d7b162c15180010d7a161465a46bd80021b2c16a902d0a82322c6868a8b0c2a1c9400487191a111ac601d8b2c8d432c343658e488b171a8415180010b16086c35883f10df60f441e586bd1f86010434886f50c7e1c8c7a280cb0aea15dc2b58435847a10d235ecd730e4a35da358c21b1aea010412d865f1efe003400481b903762ecc57a86b11e7e31622c5c73b07e21af438b8e3904b61c9480d8e350b161a5238bc0010d960fc430a804104b61b8480d83c30d2a0f444598af30e4a2bda35ec0011a621b2c8168a991ade35dc00487250d7a1c5c6b9473b8002287c6ba8e37091e18543658f070d722bd478a80970e4a0f4478846a18d420a8c67a821d190a00042598fc30e0233c434886950d2e0f4479a86df091a243c1e1800d07ca05440e9815f01fe2c8230ac6970c2a010412d81f703ea083c0fc815d029206e47d446a1800232bc3658a850012321400084b30d421c0239ac6931f221d3a37dc3f10786086c37d46f5843a00040048f890cfe1a5437a4731886e006238dc03b16410a8e00084b30a660a8c38d83531e411c6e1518001096614cc78046fd807a314a2bfcd7b088a35b207ac10901e90a8e00084b30a660a8c1a9811f0afe1bf4006800f00121c6c1958bc700ce37e237ec6fd00020a8c1a9811f096614bc2998c731e5a0dbe841871885470004259852f0a660a8c37e8731001a003c0048de114462bdc5da8f0f065606cc094836e8e63010412d865f1e263c3c71c83d101f612348418c5a8e371c6c53646a187a21a82396c3d11e8e1c8634b848c8d4f3e343068ff90cae1a4c35346fd8dfa0024007800d000212cc2998d7706a62a7c1958b5300ce09da37ec001096614bc29986fd023e364c1e8848d13ae2fda37ecd9307a23d8424689d70df91c6e1b290368e330f44246471787a2160a38ac3d11b151af601f8d730dfa1af21dcc3d1077112be0af80fe86d30d4428440678ada06cc1b490b306ca12bc0334711996e328c3658a8c8e1f31ec53d86cb18f90a8e3868cf700020d4c6864261857a128c161826105451c360008fb88e07086c10f8e3e8de300f408486f10c191c06679853119ed095612a8f9881b7036c05f46fd9ae20e545f64679807a042433c860c8a4f0bfc181830507ca149c34545f38be61d4221ac0d7086a1d4a37dc6d90dc23cd434b86f582a20b1480a4633801a18ca378c64301991bae1e88d248dcf0f4432641d1891e400415e82cd20b20d4c0e846e5891e400415e82cd03a11b5600485828da30fc42a5901a8d9727940f045598a5e1562361cc8b0b0b0e24222830309660af4166849b095241640e583ff0b0a147a2acc5a50ac10d4e1c48445060612cc2ac849b09520d4a35ec3d11ec11ac6786839518b11abe2998e7a8d4341fc246469b9942255c222458b87a21cfa2bfc559060513de2d2858a815b06247f580ad09ed129e1c4857f05fe08ec1a5427d90a607d20f0c27d203e05d4253815b028e078414c823f04c9123e8008177028e3de40a2437d8f3a054202fc23f00bd0ab61ca81c70a3509be10d878e800301dc000826f19c212c46418cbf04b612d435b84bd19c63264673800f07a207f415681f51ebe123c34a42ad86fa12f476b426f800209bc63f826f0002330c25e86351982047c5e8803d055a003c00186d0855b000413784c1192909be000826f190e0ab400784b5097a322464683d103fa123433a8651027e059463e42ad84de00042608c7a84ef260c1568d1c84df000425886af0d420f4413b869b0d2e1adc12d8f47194209bc1c4800d1ec109de35786a107a2000425886b71936003c0fe827709191a8600082d50d8604d435084bd1a12111409884a3058604bc16484a907c6417a357c00109621adc64e800f051612f467e469b8dc21ae41e286b107851a364e184451c79199e0068b648cbf086c8244637837618b2277c00906323e621b7c36906de0b4a000c637098213bc000863b935a375c2228de48c6f000403b84ef09823732277c00109de01dc73285f59ce2172e4e684451cfd13be2e584ef0ba3003c14545cb89de174429b800f026a000416a85f506421a4434a8f351f1217bc01f85cb023e18da2fac4ef0002174431d803f0a6e04d416a85f48c7718ec27746518cea1a5c268463b83fa003c0008f8909be34ca2e8c00f051617422fac5cb023e35b22e5c03b0b962c8a2e8c00100ee358a2dcc3510d1515fe2228389208913be00084ef097a3a02277c57f0b72003c00086af09de00f4084860d0cb2096c07a8427069e0e2425e8f1c8b7301dc00084bd1dc115fe00084bd1af913be25e8efd023e3182229c453086d) (ReplayFast.packedGroup 6 0x6ec5f183910a3613ec1a5417f84d2019c12a825b008200046868cf70a4e05fc683836907a6119e48382dd01822f8a1b4c30900021a2434a870703ee083c0ae815b0372057c0d184d7034a3e64290836882ff260412d804102fe241c5f181c7037f0e440f4417f837e14a433986890d2a07dc107815d02b606e40e2815f02fe068c13281bd034a141c28485d506ca2f2a134c06719760104306828b0d263f0c6898fb51a2109560308ceb00cf18f42a0800d0012019c12a8dbb171a2b3c0ba80fe84ab019c2a08009001a18f412a800104b6129c34a81f503f209a40a3817501f229b2134cde108ce2daa033c5410012003431e85591b762e345678e7b00ce09a485945598a82003431e825504b6129c34a81f503ee07e410d8da901f22dea2a0c63d04aa000412c907f07a21b1435185590a823a5c6dd8e8d041605dc0a3454184aa0fbc83f86e1078e109c000825907a21b14351855900821834349863d04b61b940fa869f0e2607e418583730a820d3c0a3817515ed18f612a83ef0002003c12c907f07a21b1437083c7084e18f474b8e7b073e0d3c74c8373105d18f61f7907f0dc20f1c21380410dca1c4c1b9834f1e2616167da8f148ab30fbc83f86e1078e109c020860d0d2609641e485591cf6224c38945598082096c34d86e503ea393c7228e5103f2156212ac0611cde000412a800d001e00245d48dd515d615743658e2c8abb086c35e425580c239bc34d8e2d04b6284402080010aba375476d848f0d963bac12a8aea8abb0184737825b000215741e88ef5073e3bdc10f83f106a61bc42138edb18a242dc778455d80c23b6c0308e6f0d3638b412d82b31de21a5c4eb81f70c7a31422a0cdfd1be615346ff452787a2194415944a79f1e1b7c24582d71f6d0ace35c86e10565121e10d868c87e700342ae4269893a09a21a9c21f20c107460c480fe81e30fc4243406183a20d4c0308097000239d4749811f1f723fa46168e911d1e04241f883d107861b8483f800d01e22e1a1a9c061012e3522058cf6f07850186000809709660744253835300c21abc00780090a8236ba030c1d1094e00041a980970966149c37a8e0507e636bc357800d00122e0456181b301fe03e43c9815f016239dc030802906020f9424385851cf11abe83f86e10d861abc1f88e788deb07440008353012e12cc2c28e7907e21b0c370907f001e00246d786cb15851b0e00083c31cf60f447f48e768b0b0d4c35744a7812e161433284a71a85161604b80010b0a350a332c001001e002468b86cb152912461ca81d3038e1aac17f841b09220d120e8c1d1012e331a2a0c0ad1585149e4e784451ce5074604b81d10a4e33020e8c097000207442c28cc083a3025c00082d5198207442a045cd8a5213aa2bfc1a1033e3dfa151c15f206109de1b2850c81f706cc07c83652005025e1518097001e03ec020825b0e2e09da04bc097133215fa151c277054603ec10f80fb0296025c00085cd0cca096c7bf8efb0376047c62f46658296025c00085850cc91af607c80ff0d4f07e40af8f508d1b000439a860c8ccb096c34d8f7f001a00240dc81bb17562bb43328c528b9b35ec2c28d6c854709dc04b85cd1bca025c3538efb0d1a025c07d80010d96010412d901b05462bea353c0971af5173613b80970c7603ec04b80010dea35b4717804104b61b2c80d8aed054722cc34a4277812e0a8c0008f1f06a63bfa07dc097000233ec1a98cec812f09dc00780fb012e1a6c00080fb04ee025c2e683bf02961cec2c28d771fd235ca2e6c0fb012e09dc00785cd0d37010412d865e8b9b03ec0a582a3000236342c28d74812f09dc07d809705461a6c10e86a70b9a33c408f86bc8b9b1a9c00085270966096c2e687008d4f003c0008c911fd232342e6819910b11a6e07d82a30d8633d213bc0fb012e0a8c000869b0d4e09dc07d83f1012e0004259872d1bc214c4390472d84360d4c08f8c0704b60a42390cddd07a21c662a58fc284ef025c13b46a7829637dc2c28dde8d371a6c64d43bf87e20f442a58f4a84ab0c642c186a7077e0952372c3f1043e18347fc86430d260334075901a84eb087c1f888a681f71b9438c827501f6003c12d85cd0e42087c1f886f10e5a38e408f8c208e5b0004396811f1fd23072396cfe91c691c8613a871904b6173437280fb054600047268fe91ca11736007872c81f7123400780010082096c2e6821f07e2406c378869512fe03ec3908353023e31ca390caf71e1e1aac62d40fb800203ec1a984b3023e14c463740fb80021c8407d8fe91e151c867f48c568b9b123415185cd1e5e000425985311e551a867f48f108b9b0a8c00083531e223fa478a42758e321b9404b82a3000209d46d3825b07e2406c34a8da90dbe3fa41e183d11b4909d604b82a300021a8404b82a30002010412d8df7043e0fc480d8f570d221a5421386df07860f443908df9000212cc08f834f0a6209d41b985cc8e4337847f48ddc8d430d4c07d825b1bbe1a8460047198dca025c15180010e32345469d87211a723fa469e4721801e0f443908f4a8e33025c13b8719091a000439dcd8b1fd2363a38cc48d000212cc38c8d730a6235da38cc00f094d1c5e7f0901a8e2b0214156c52905591b9604b86e50a4e32d404b8527000234342598ca10a621234684452787121a6c1a7834b084e)) (q (ReplayFast.packedGroup 6 0xfbc054c57f0bb901d610f85770aea07cc066823700ea02a42d141e1806201846a080b5816a00c403380610002346c7dc81e10e4a359a0f0c061006235a400083d10dce1bec13440b580ce00047f4806700023ee405a417f9096406a05ac03100c235a41df8d66806302d40bf81e100620f440338daf0e4a39da05ac17f00620f4405a806700020c7c00682d70aca109c7f490b3171105fe0f0803107a202d4033800102fe095c07082db076e0df405a82d91e0d0ede01881e104ae038416d800100ce02d41e8817f063e0df600484b30a6237ec3658b10863f102c05a42db800202d41e8817f063e0b6c253867f0d2a377c2ea8e3685b70c7c05a83ef00020b6c6ef8e371e220c2410581470436057c1d4431f80ce02d420584a70d2a096c0fb821b1c9a1c946d342db8d3638c212bc0b5006205fc0f083d100ce00047dc8257205a3df46fd42578002019c7dc80b5006205fc0f083d104ae377c3928f1082ff0fbc0bf4257806202d41f7825702ff087c0bf82d7094e159424586950d82406c15fc64301d6033212bc067016a00047dc81e104ae109c1a783730b5a1b04362869307e6096c0fb81f5043607e46d380f916f1095e05a803107de0f1c2b286e105ae41fa0f0c03107a202d41f78067001e078412b82bf1ce60b6618480410d3d0afe05a83ef044b003c11242579efa39dc112c0410bb90786007803107a202d41f78067000205fc7dc80410bba1a820bfc3ef043e1b9407380ed01d2042e30e901a81cf0fbc07383c680630afc0048001021605fc05a8fb70db23cdc35180310a82003400080671f7240b46dc882f06e61562018c0b51f6e1b6479b86a30dc21a5c15f8009001a0004033810b1f7205fc12d81e103ee1664179820f06e60c141128f0717862c1c6f8803106950896816815b03022ac20f0cfb70db23cdc0378307001208920e8c88505b50436184831f0d45042e0bf80b500023edc36c8f370c7e1c8c3518257057e003400480e10b320bcc1b98307021a042c6cb81d11c11043673c856d1715042e1f782211e8a15dc2ba80cb021a042c0f042bf84b202d212bc0b504b202d47db86d91e6e1a8c370869702fe019c000800904b6406c0fb81f5043607e47dc851a844b16647db86d90e4618fc1f786d1043e095c2bb8575019611a40f0c4350b8d05fe32e80b580ce01840bf81e1016a0f446d687251cd502d60008067016a3ee40f0817f00c236b48168e670d96010436a8ac083c305fc0338061000208940008067016a3ee4007817f00c207847f48e6d1cd60fc424c83c306a21b6437087232106309451a81c72176083c4168e6683c305fc0308e68816b05fc05a80611c0505fe05a806700c20004070817f001e00240f082bf1fd2096c36883d108ce374215fc00100c2003c00481e1043e0fc4200806705aa08b46cd825b0da20f241e882d705b238a443e88810a623df410583b70676108c2b041e19c5628346e981e115d105fe070806700c200040bf83d11fd23bcc02086e482ff0afc03080b501c205fc000837d141a374c24786cb00823ba42c18ae8857f0184070806700020afc7f4855b07a23bcc12d83f1043e0d4c3788427082a42dc76b455b8002019c03080b501c205fc7f4837d00c23bcc2938ed8857f0384033806100020afc1e483d11dde0fc410f8eed0a62121e2e785630ab607e42ca81f3079722dc2ba42bf857e0df612d86d0857f01840708eee82ff38ac12d83f1043e0d4c37884271826388c85b8e2681c31c3403340b582fe003c006806101c236b4030800100ce3ee473682210802052c5bf822d016a08961e88224816b0fc444180b501f103860bf800f001a052c03380610002086c7dc8401045a096c0fb8ff70d22065431f8f350e4605440af82bf07e21b441a98f450aee15d442d82d901c215a414087c6857f2e9c07f8dd282ff05fc1e8806700c2000434d82259fd239aa0bfc04100061b847b6835100ce01840008fb907860f141f88427069a3b62033c06702fe3242100c22507861b643708f350d2e0df480a417f80ce353c033868d1a5218f41f78001057e0024253867f0d2a1ca42ea8d3d02fe0c24351866105e61b046c983cb0c860e7c6ca821f0aea406c06581f30b3a099c06bc20101ad0afe033868d1a5218f42438d3d0d7a0c2435185650d76109c7a182bf1aed1af603380011b1240b40bf854d016e364a243c0670d1a34a410d857f090d1a36033800f0c7a000434683d11b260e7c6ca821f07de363c6bb85dd034200fc7ab8bf7084e42da357c30902ca0ea2346c00f0c7a019c1498d7682ff1b2c489817e8c7b01840338d6a8bab086c806454b8a8e141a1bec1f903e20df2112c3ed0a963d320e1c225038605720e8d02d156607445b644af895e06e40f48ac9170e3cfc61644af92ee053c2578b8a8ab32d742b68dae8a832b1c3658db28a37369c55e900b1c85119e3658ae6876b0ed469d44499a2a34d48058a92876b361c8168d2686d3182432886e084d334bc8168d6482ff123c3658b0880cf019c666806702fe00340078ca7168633dc85981b30ada0ed4224425587da1c620bfc25500ce05fc134825b008200044c08ca71a1a33dc24786151a0e1ae4233836884d305fc033800104d10f4e1f683c284d3096c0208ca7197634343068f8919ee1a4c34481f503f205240d281a30372) (ReplayFast.packedGroup 6 0x94400c445d8062285222cc25f0031114e1ed83df05a5112612681e70321110625c84ec886b108c7e9442f82b6078c0ae441591760cea15ac4bb21610a4e35486ef085d094e2638144842b214436742118e463cd479b83ed043a234480241679f8601047f04117837600fc002808d1f12182c149867f0d123e8c487814f034617f403c8211042a059c12d825308d60ad43348116877f0fb42e140f5807a03d21dbd06d07890ed62608506875710041ff841b05fd0df60f986911e6e01ba033c4b500cd0dee25a852906d314242828283063f116422e430782223ee40898245097216ba170c31320690b6e227841908de0b4a16cc36105d50b5e1e88074857f082c44842b3843615fc1494169808605a2039c4b500e50a8e0dd803f04dd0a4e32f819d04dd09f60a486a70289042e1f8821f021509b622985ba84d30b44785425781ee168211bc3050b71016618c816d147d01460288022803b007402c40ab838e0e440558088844b059442040ed865a13b2074c3730691039e1f7821b044a039c07680e90d91089610d83ef0c1a3fe415f865e82af12ec247410d896a40f41bc832d030211dc276841d07fd039679d886c81c31a5c7a040758dc21ae4272406183123faa018c06100ea00c4642406180c200c403a8c7e8153087448740678a52139a030c06700ea00c403080011906038463d80a91f72323c387872507da21fc64686c107a228e2054c03100ea038463d80a9001a03ec59740e180ce01d40188001001e038463e8527096614c464640e1801e02a603a803100c2320c03380011f72323c10e83ed015101d603a805b0062330203ac07501c2019c020805b006200047dc8ccb07da177400680fb16690386033805b0062000464a80e11fd218d203ac061006232fc02dc22502ae04342b3807500b600c40008caf205a33bc07283d10e0212ca112c15700b604341f68075006232bc64d800f00620004259870107a219444f0415780b604341f680750062019c000821d02ae07441e483d119e61c042434157821a01d40188c9b00823f0c0078fe0821b01d4018806700023ee467a407580ce0894392807481cb0c2404d4075844a055c02d80e507da01d4018823704ae0c240868001196e185438886c510fd095e01880011a0632cc1e883c30c2a1b8211bc22502ae016c07283ed0ace00c40008237205a0004259803100ce32dc1e8852902ea09561b98590846f40b465a422580b6039403a803100ce00041128fe9194508961f6803100ce00041e883c30db2328479b84b30b220bdc1b9830902ea14a464f415780b6055c07242018d821b1434981e19f0e403a0e8c3ed0401055e1f6804104aa3f0c2ee82d704da1a42072c06700023fa4033803100b601d40ab81e100023ee46878d0507a20c2407281d1078a109c8598b4083a31b6436b8f371e86074417a41e180023ee40f0902d1971078612d80411f72342c259852902ea0dcc1c88be1037605fc342869104fa068a0bfcf371e6a0bd4151814e82eb0d3c2db851682af00047dc8ca4821b0f4445c40e5801a00e427f407580b601d41f6822480eb00c4033800104b603947f4807481cb0f447a3869705650386007907f056502d6107815680eb3ee4687405b80c200c466f8061006201d464c80670002016c65687250d96185467386e10d720f441e28427069a0d4417080091505016e030803101c233a47e18ce5043a1a4479a890f0d2a1b7c03a8c99016a0f14213834d069e42cc1a8839100b62c7a05ac061006201d464c806700020f241e88ce70a62173c105856280b700e400680010bda0b8434a86b30d6a40547a686291eba07e41e2814901ca069402d407580c200c466f800f0062019c030800100ea32b42938fe919cd01d60308031001e0384674806700023f0c34a868f06f63d241e483d119ce14c47be85cf19c6158c0b285ea806300c405a8d4300ea018401880b51a8203846a684a70cfe35240868d4706121594213834f07222f9c4bd86651a55043603a8031016a01846a080e11a9a129c33f800f1a2e00240068067000240b40868d2b07a208842cc890f06e612ba05ac0750012003c018800102ea02d4253867f0d2a078454c8d1d0d9634c20bac0750012003c006803100ce00040bf80e102ea0c2435186610aca129c36084270cfe1a543948f5d069e42cc1f78b450baa2d1c11b839102de1c9453442379b1a21346c5417581c205fc03a8009001e00340188001094e19fc34a81e1076a087c0f981f9089208dc690814701f205d45324237800200c403a800f02fe0384253867f0d2a078400483b5043e07cc0fc844900ce00348168f7d168a1bac27e856c83c3086c0a9819d03ed05fe03a800f001a00c40308b4d01f6346a03ac0750062350c03a81e10062019c14983ab07a2351c086cf7d1a9501d60f080e107de00c403382691aea087c03a83d11ae60b6429886a30d821a4c7ae872702fd01d6070803103c209a46ba82371a620fbc000859905e63edc2a9810d04ae0c1c36c86e1205a18fc39186971a3a0da403a426981c207841f7803100ce0a4c1d585dd08820f4434a82690342406a134cd871efa364211bc1e107de00c40338001043608dc13483d105b21a8c35786c10d8a34743498f870ba90b666b78f7d1ae509a610d857f0aa5095e0f08031021a35ba11bc1e10436))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ca037c0eb138218cc11086ce808b08e40e6836500c6010c0db813302620cec23480030d8a1ae4022811b056a415c0758043039a0d44345806f136d011611c81cd06ca018c183833b08d2021c2a684a901d6010c7c4869509360b24096812f057a100c022830b12220fd411588f5043e406c40280df0f8d021e0e6835104720d94031833b08d2021c0218f6d07920cfa08dc4b50a4d021e0318307047207341b2833b08d212d42358527095a12a419e80eb0086181c79a80030d8a0b24099812d0b56011408d830b11e224444bb822107ea20bc0dc86f106e6021c472446b808607340db879288d3073402181b7001e0034004891b056a238219dc0eb047207341b28043036e0cec007800d0012246c47084c113ca2484233891e8677073402183511f32010c25684a90676418c234437186123e62183c043047207341b28919001a0c1c4c88063069e109c23580eb07de2662183c1cd091e08e2031c04100c60b9e01d89188473128c25681cd06e2018e0318042808b010c2b481cc8087010c21384868087277c0e680eb095a128c11c804306e2011482c89d507de263c01c8ff9131e128c25681cd0472010c1b8804520b22754075800b000a0b9c4d389c911f2279482e89bc808b011428789c8808b03ac4a3898f021207341a88045034a08e43ca88f9006e17b400589a713922794157821b1379011625184ad039a08e402183710952126c099812d060e41644ea83fd0a06020c07583ef026604bc1a38ff90fd201143bc4503894612b40e6804306e2416425481330262002c00289a711f20ad44cf4307847203ac183800b000a269c4e488f913ca13044de8467843609f2183c98f0bda0b9e12d89c88473129c4918365039b073411c9051124508e616182bd0c6a03ac0e6898f0472251c08482c9025a0af44e48307001600144d388f913ca26f4113821b05ce200a183c1cd0472263c12d85ec8473073411c80eb20b2416c1a689d506e6109c4e889de81df03ac306865901dd08e64ed81cd839a003416482c3059a0af48288306839b03ac16182bd08ce073401b85030c16195c12f8019084e03d428782388a070b2416182cd057a00c44cd446b857a0b0c16482cd1ff2266a0e6c467094e03ac16482c3059a0af40e6894120b20d3401d8991084e167c4cd41cd88ce00e42538133025a0b3415e813106960dcc235894b20b23f144fe80030d8a0bd4182830b061224045148035039a0202235c4a7069611ac82c8389129d11ae25380eb08d60fbc4a48fc5140d11ae253834d084e119c01c8ff888cf129c828891901d60b2416182cd057a0104233891520b2416c49283730ef624aa233c34d084e11aa077c10901de119c281459f87de3fe2281c109210e182a280c3730e250c1e018892a85cf04cc097805300961d7211cc59f139104ee1e282f507920b9a075c0eb12c600c44b740eb81d614044bc411191564012075c0eb122e04cc09780630276258a075c96d01d624f482d839112e903ae11c8111006e03ac0fc896f00063e243708695078a109c00c825103ea257a11cc1110a6e04cc098800d000a002c4b188e713d6255c049895b12ea257c4b484c709520b2416182cd057a25bc11c826103a20c1c4be4111806e03ac0fc853709520b2409982c3059a0af409883c912de0f444b1895f041a04d40ec8261060a140c00288e713d63fcc049802d12b616bc4b4823902be0efc4ba811112f9140e28189548c2b002c79c40eb81d614dc30a463d860a0762075c12f05860af409880bf079225544b783b7122e03ac01c86dd078a18d6213845889eb096c0d140eb826203ac1db8917098e090c0af813512be25bc1308133000a239c4f58093005e256c4b48305077e3ee44be43b7826604bc09dc5f1094d03ae4af8131025e02fc4b789550792255c0fe863501d604ec09f81a5001613d448b40eb825a04bc33986710dbe1a4c1e283b703ea03ac3cd463592ae0b2409982bd0262057c01688e7209e05b44ad89730972056c30ec52704551856254812f094604c442f458f8a66163a2a7c54f0b5d17b64c789470cf2258a00bc133025a04c43b280170ea917ae4aa83f51341171e1f785da8047008c2e1c6230c0516ee0b18f8302a116e6492800b1351168e34081528b43183c0a7459f806227322cec33720c5166636087271059162600288508b07003c09f445d897e1432031c133025e1174031456986a23e622b2c7370d21156e1af861e8ab3001c0b18f3c8a833d1c0038fe08a4f3ee4130451b882e08f42cf90af0e65143e287803104b6263a287c25b13311406138826089ff0c9c7e3426189360982272c133026200b4017833709c913f629986b689cf0fbc1fa8a3287f7165c1fd44e5859204cc166813102be064482b83a8894f126c16184a3057a129a257c1bb0b11129e12f8730893314cc28741b785aa12b4251845d06e206dc247c347090f006416182bd04bd06de0db82c3059a11740d28351059204cc09682bd0062020c480894b0f2a24aa235c921122e246412d8678836f117428081b687c706ec0a741b7859a0b0c0db83e305aa12a409984ad0262082c805802f00620cec04b89cc87c70b3416181b705aa12a4099812f094604c401683e3028602fa234d041120a0c2c501445d86ca11721ccc49b026604b425680810106071c1cc4467884e) (ReplayFast.packedGroup 6 0xc0c2ec8ffa85430a842eb43178a0a41ec284431589723d6c834824d11fe242a183c1ef09c628ea143c3331f8d0466143811885fb136c2a7424f884a093c2d542e79f6616cc02642e582b2056c121825300270a6400942db8a52145a169c903097e420405b855a859b08841fa80ca859300240068a56858712d42e6405b95462aac552805b15210af651683130632394a153ccad19720fb46584273836e0bb2132c385010d09860b180070b41097e218834c848f2e3412d8b58847301dc25942298436089e0a982239f260332088c3ed00ee1a4434a8f370dbe04420f6c5330b81075e1d7832f05d507567c2814e839b0ec41dd906480bf11ec21880868027004c02f41b78026114a0d7c0130a25063e00982da82af004c0ab414380260e92099c01308a904c60098548825f004c153412d80261112091c013035d046e00983d8822b004c52540fd80264232077c013203103ae009822281bf004c11440c78026075a061c01303a902de00988c28127004c7fa408780260b4a041c01304c9018e00480b680af0f94416405386be22ea027cf450bf625da024c0af0941007612984bb018a13ec2754019835a07bc129401789860e7a00ac6952035004e0248015002e26442f5801d025e04cc25385f10032004c2ee8998809712fc1764049803a04bc09984a70be2006400a8017002603ac0248a33141a0fbc28089030039012600a84a7009203ac00e812f026617c400c8013025a012c27390470e25012e00b84a7003a04bc09985f1003203ac4fe83f113fa00740098ff9084e4202024c017094e007409781330be20064024804b01d6004c4fe86e51395012e075801d00260fd43898373120501260758049021200740978133094e17c400c80150952126c00b8403002604b4506893701de139c3b4804f06be207a024c0eb003a04bc09984a70be2006400a8017002625244a983f50006176c4a5404583f23f0200cc04105cd005e16182bd08b2126c251843704c2126c254801507fe121400e8017096216cc00c832705d60d1c17e4019803a12b4166852d1eb1005e130849b095200541ff8301003a09c425984c705ca0cfa00ac527097e0072009c01d076e004c00e8015002e002c002859d11d9005e00a801d1236001c2ce88e0802b0af4164801d05860b3400a892b124212e4075891904c2097c00c825b084e3ee41a98936802b005400e84b90a4e001448088f501d612a424d82c9057a08ac1ff891107e2087c0224015803a04cc0988337031200d2009c0570026005407584a909360b24099812d025e0af4098804904560ffc00b4049803a131c2934017802e0114061877f00921d5a022c133025e1f1c024876e802f03ac099812d025e04c4063878300921d6200ac015124a007402b84c70952126c259892f1272249c29983ff0909005600e805701d60b2416182cd057a248449583ef002a279448f821b09c9005649682f1003a03ac25484ad11c20d0c18981d907920bca009c057008a004c00e81d90792131c0759063120a0f8448088f5121a19342938910802704b40988017002600543c44045803a015c26380eb05920b0c16682bd008a012c49583f10a4e24da025c01d095212b4002804b05c6014c031834313ca04bc09880bf138a050c00e84c701d6020c1f789c308ce2732041c01d098e03ac4e084671395018e1f2801d01d612a41648133025e04c404980bf1202082c1f882610b5e163c4884053803a131c16482bd0c39012e099812d025e014c3ad804b0f45014e099812d00a601243b3404580ae018c041804480c7015c0318083803a131c254849b0a4e0ffa031c0eb059204cc09682bd02621da43c5801311c227944908227123e086c4024057803a03ac254849b059204cc09682c3059a0af409880570016001c49688e10126418c49583fd0b720c141f7848b0d761b0437b864300c61da4066878b0466091c037c4d709b20eb40ef84170811018e098801d0266015c005800711c2024c16482cd025a27140c7806301060e641c8892e80c703ac48a81091231015e00e80eb0952126c164813305860b3415e8131123a00144768093135a0ff42dc83ef008a0b2416689c500ae063c00e81310266024c096808307320e444d8405781d6250c0848982808b04cc096812f0ed201243d340438376168200ec043008a0074254849b02360ffc1804043847207341b2804508d2018c11d8042808b015c11c81cd06ca007482c804300de24b44a6800d008a021c1829062810f010c0e6835103d90116031804301d6015c11c801d20b201bc4a681cd06ca24b4006860b1f46042425484ad068a2414046804480df01bc1829063008607341a8806309de007404b88f480df08e40e6836500c6010c1a88f99001a00c44944057826604c402b88eb005e010c11c81cd06ca246400680630475015e031804301d608e400e9059128207341b28919001a182c7d1862911ae0d440918795011a015c1398f991eda0c1418a8317088e03f47cf86a9022a0116432807a803b073402181b7003a13040a2801d047207341b28045124a0c1c031804306a2057c04388fd09de280c08d817700de2832043c043124a003407589e513821d3c4e5401d808a0c1c03189a9047207341b2808702be010c492800d06a206ac4e288fd1f1a3e64314801c810f010c49281bd0c66)) (q (ReplayFast.packedGroup 6 0x12d446242af86ca3f1209fc3a3027d010e01f804285030bfc15c830081fb000407e427b80023d8c16c856f0782107c136c38f010d09361f884468483010401d8b4c84570d847e24223871a021a08eca01023900962e18024841b00fc6134197864a065a0c9c645056d050e0ae824103260aec1154001897e0002099c59707e2087c1e58f4a821706840cd9052810b13841268a2a80030a042718001010a042c03b8e131c3604b470a40858982000403b80851b7a333c1ad84bd1d4502162608001010a37140008cd706b6139a042c08509ca13042898001025a050c1368eb11aa604cc0b2821d20420fc4084822283db087426a4143825a1304000814304a207b47594143800209b42918133800201dc6678cd7025a3342085c4e3041a02142728001055e04cc75b8d590212096c0a1810b1d8d050e0008d591d5a096c04284e5007e139c2808ec9051615040058ad90a1e2e5a099c001026608341c48ea9041a04cc1c482af028600041818d530712021427280010962096c13d81f7041e05740ad81b90a2a166c2c9858d1d66109c1fb82fd093109ee04284e5021200fc00086910d2a18ac32d807f01ea06e42138eb302ba07b424c827b1f5d0c0e04284e50002354c758810904b6042a15bc3f1043e0332157c20d0266000466b838919a108362678077000208340dc814309c613dc04284e5000201dc6a8825b0c5a166c0058e9b084e42cc5c7420d89c601dc0008ccf02ba0904106808509ca0574107803f00ee00047508d510212096c1578e9b084e0d3475384f30bf108366678e9d099208ac7528401056e0fc426084bd09ee3a8c2d4820d03fa165c43a414386e604ce000807702663a840a18eac8267144c23c83030db6195c20d8143010a139400084e3026603d46a94133884e04cc759441b8db6195c00080770836109c1a78e9a88370214272800100ee138c6a880f584b603d2181c08509ca00fc000807708360f941f883031d4a11bc1a7842709c63544084825b055e083c0898ea688df000403b8e9a8837000403b83c7084e0d3c7598e9b02670bfc181841b08de04cc1d54479800201dc66780010a0511be23c846f09e1144e00080771d6e3a740968ea88a1f0cac098450382863342280c4c11b8913be30784aa810b13bc08f800109c602140d344ef800201dc27784f7898236f2277c4ef09c5021600084ef023e334414080851c2a0d6c25e8eae810b13240428eac89df000403b8e9b0502333c25e8ea306b6384c0558ea089d7001c54044e7897a3b12272c001186e01dc61a812d18790b2e10f82ca89c7000472a80770002394c26dc12d1cb507b625881ec89ab3d3c46d44a9843a12a2267c00100ee333a140c4b5050109b66e2812d1b7d07b609485df04da07b2140c0011d7e000403b8e9f025a3aaa05fc281017d12b661e81bb1c3504fe0fe813e8953001c30b447788ee27c2253cb230356300a09fc16d000e04fa052c4a5014901a62048068811f104404744a380121542081c005020509fe13f8fc0845f0ca4117405f8866017a0b7c61102dd128629784f68593003c16442fd849a0bf20ebc4b903ad126e25f8f5885bf003c16f448f872a0bfa167c007059d121e25985470a0905667ed815884ff131c45d827f0a19053e7c1814e89033cdc24082f6890b071c04444819e6a18fc065801f02a111ae23b84790a3d0e1e2ef8a2a850b0fdc0434119850a0462153c2a7070e38ac1f78e3e870f0fc41fa8e2486ff33fc10e8cc286e330dc0188c5283d707ac2964061801a0dc201ac3371fe601840c4803482570d7c25f8fe50ab502f625f835f120604ac05dc2ef05d60ec40db406981a20db407c81b301fe0cc419a8415005202f40344035817600d211ac4c701fe0db406881b3060e14220bcc189066e0072069c07705d9031e1c3837f036e0bb406382ee814b0cd447780d9014a05e4019408f846a0f5404780d288d336646d083091b3511260b18165160510be1ac8086823715bc16c8f630762046a14ec37f14a10a5e1058793057e11242b0427986121ce211fc279052e10bc11f40ab81560e4414e40858982021211fc23f0105119e1c1834a87fb12e41fe4459800e16ea132c39304c902c61f880b11e8908be11782b905fd11561f687f305f2164429e883483cb419428f81e50c91114e10f844782120d1641680cd0c8e1caa009c4b102b6051c0ac80130289016e004800f068a0b5402d4345806200245438447001200040ab8ac515f2025c1a28ae3088a2bfc7dc8b00888f111c22981b30f25114e004803115f9081e103808286fb087c1be4447801a00240188a62888b165c1fa821f090110c618490048847060c0a2425d894a3f32081c037011a040c30341dd860641f4238844f2072021a08cc26703e2077434e825c8133026426781188833108c2d5440f89720de47f9840f207a106422b847703ae021a212c4bb09650b8e26386ca8237046c17184330699012619b80491fe510261b6862088070adc16081ca87ff0f2431e43fd9216290419382b988ee0bb20f1c1fd001606ac42b418d83c6063415c81ca87f708747df43d984960642176c2eb05da0ebc0db40eb85fe0c041d780ea876f148426a43a5843a0fea1ccc1650b050d161848344870b3c740fe8de4868f37340fe8ee0868b0c64571433f80720014306433b8a3e) (ReplayFast.packedGroup 6 0xe8e5d186631ccd05061d1814088b339ac1598ce68733043c1cc82d105163b9c0ff8c4c886b07f430a435780023ee2087c249021e0d5c03243ff86c215bc1a684b9016e0baa1f5c00305ad0d5e7be8fb321660d9425a84330b66143c2868505034a14a47768e6903fa21640a0821d0cea0b5c752410f8492043a0efc2d707a219d42c08f69072207f4734410f9efa3ecc0ef810f02eb14a41c8817483bf3df403281df08820d441af8357186a3a942c58e5286af0fac1ff83d1086a0d5a220c529096a10fe18b90ba886b1a5c841846d189d0ffe779858b18990fae1208e6d1cd60f2c65f43b5817a394a1d6c58b16fd0e6673381ff18490e4e3fd80311d410df60078e56846339f45c184af185107fe0b2804283bf39a4777858b189506a674f8e531d460d6c667410f9cd22e947778eed043a078a035c1650e9d0196032806b025a047c62f84b51f723c7c2c58e7e80d73b7c0358c47216e0e4425a84b30b6e0b6a035c4b51f723b8c2c58e6480cb0df4035812d023e317c0b281bb095e12ac5dc867f0cee18bc7a483650ada0b4c1b98eb70bfa0194421409d84421bc2035c37d1dbe01ac25985311cca3b841ad8ce080d701ac77184bf1f6a3a74770800f05163992035c06b188e0e4404e856d174102760b2866d0cde3cd48108ce080d701044fd89ff02ca01ac0dd84af09562e8433f86770ada0b4c168862f1e921bdc1b98e9d1dc201fc03e8843073240cc118810f03be0eb404e81a903fe259a1becedd025a3c5a1abc6b90a750a06007828086770fb47fc43278b2e233218ec3cb1acd0b8e0fe800712fe137a08cc1f11316262408c428986e60c1419a40ed830203b2140c007152d08fe10f88ae846f057c30941db86da22ea0c5c3d105a234920b8c3050241055e7e3806705860f6c7dd41558586062c0334115858608dc15c4047860a13b200fc01f1aee13f46ba8115041e007c0238d6d06fa0b8c1388a991ae6055c6b781551ac20fb42cc88ca82ab35bc00f84c7022a083c02382e502be05546b88281060a0c9480b87050e4e0cec1c9826506d602ea08ac01f022a13f46bb41159aee007c0238d6d1aea0d5c6a982e304e22a646b981151ac2055c6b788c103b5055e00f8157008d045600f84c71aee011c172902502ba05cc0b88d71038a020c07785d31f8214341da823f1366144408a85bc803f0df46bb81d1051235cc00f8d6f1aea34746b68d430266321200fc37d0972007c7dc8d76803f34741be804700922a641448d731aea0ff46b08d43003e321218dc30505850a261688d76817f02fc7e040eb81d60312125c3050501090e1b688bc844b0fb443f4201858610d4039402b84161e4c090802b017d07662f390b8808f011c1be8d7703a312fc7dc404786fa34c46b68d75008e07442638d4300da358453e83c9190a40a413a86d903f23cd4273824283a3011c6ba837d1a6235b468e8d43190a07446b781330bde35cc33f84f702423e3c6b08305200907466b683371fe60f2413a81fd024235ca04cc9af2009011e6b68d751a620df44c989971532011c04c8d731a8608740368d6103a235bc1fd83a50b2e19fc33b867d060a0c6c18e86df0df21a4c39381d91e9a20b42b983c905120fac1e2853f087e1d42036c4c7040201b20edc3ed062626bc46541d187fa0df204cc37d098e34c454c8d43043a09f404c8d6f07f619f4349901503f2090c0f38191049602fe1f080bf0e9502661be8d311ada02640af90230cfe3e3c03683fd1ac102661be8d311ada090c0fc90150d223cdc0368d61064e13fc2aa844080db131c0e883ff2009011e54c8d1d000e34c40b18d6d1aea0df46a1821d204619fc33b867d0c8a1b7c7c486f70d2640547a681fd1ae6048418283bf08b235841938d6f190a089426b83f1056e076c02383ad078e1194036809886fb354c1abc0311ad9007e00381fd043e0fd47a5837d08961a4400f835685bf0c2c16f44ed8066093c276452f8bbe0b6a19ac06705b6165438e4331866a0cc218cc31306322e3a257c1ab001612ba296c21d043633d2293c21b1f0a0542291cf3b0cd9013e1f88f370c7e3cd417c8373009d14860d982b8873b09ec1ce856e8a2b0d24111c38104450ece1d98902809b12fc24d9081009a14221c1c4bf06d109b61c1826c850703143a582e302ae107c1a1404d85060132261d06f12050cce6b5825b1cdd0bb619982ec87f33f74043428587f20a12198c331010d046e261811a8a270884113442f86ba10ba074c42701d1063e029829d031e4202287c35f097e02ec2b6450386ce0cc430f450188760a4a27bc329024113c6006800914a5139e0af902089cb003c33344e384424084804857689a71c8c37f85970eee134c2ec85210a2d135626a800b000a2a9226acb5f000e2972267c03f00822fa2147c03f051d12c661181bb1c0112661e8889481cb001c072447982e205cc041446f8fde1b62223c48b11a63eda113c1090376089a20dc0311bad0fde0848b1e859f08841fa8599119d08c637b8f49063205b4167823087970f441f8889487831a5c7e143bd83323ce202bc72300ad0e26483867e858f0b1c1de43419e6e233a181cb8501520c0c12d8b50860719f43498f4d17090c061f685da85fb3e942c342bb821203361f780cc81cb06ac072405d80ba0d02155c4bd0ac614341e482aa8573))) (q (q (ReplayFast.packedGroup 6 0x2f4669413b851e3e2433f863703760dcc255856f1d690496007828f000603961f38e7c813b01fc02383ff1cae01fc032800f0002330c7dc8c29013a3a0a03fc04700ca0bc403f812501ca04ec0928031055e335a09cc3c106010496073821b07de176c7c3869702a204dc0f940e5817a01fc032813904b603940078cd517a605942c5829107c6336c1078cd71f0e044c1f285da81cb0a2c0b3803101ca04947dc41398272003c5e9858b0492336a09cc4c90516059c3028fb9027901fe0238065027215ec0328139008e01fc205800f000e2afc2df83911cb504e6023807f00ca0bc409c813b86c215bc1158467071e0e7203fc04700ca01fc1b0856f069a10cc03b80ba80ff011c032814b00fe04ec1f7840b001e3964258816504d6075209dc13b00fe019465e907f07ce331203fc04700ca04e4205814d0816003c2e382490c6201046208109037609ac03f414d801e0fbc2898c228277003c65e4139806232f2072cec103fe3102060c4bf06be4204481842706e604ea038d0811206014621383731eed011e05e804700a22e4c072804700a20194007907f0d722e0c145816700e22eec5de854d176d01c603880c117710146023806500622df412d8b3704360fbc22f81f6808f03940328139008e01440d5803900163e2433986890d2a08c2028c1ab0072002c7c480510ce61a2434a814d1589011e01c800b1f1219cc3448695008e06ac118ce57029b05340de40478072002c7c486950d1219cc0d5866d037a057c0a68e7d008e08c20a6c25b029908c61ab8e82808f159c0b38e7f1f8a3df41a88f990002011a09cc0650062002c01c8003060200047dc8cdb01ce397a028c00b0c0e18940b1830b0e7a014425140fd9f1e1b7c19540e581ca019407e8139046208ec592816516462c6c00083b506073ee4595423b8082002c7c4800b0ce619b4615823b0516005c6344231808230ec58e866d00163cea09cc0fd00820c0c0dd83a7176e0594255867b0cfa1a1c34981bb0082010c09c8230874f06ac257800b0376214434481a304b639f2181c0fd0082039403283a703760ee418184ab0cfa3e1c349800106023ee4218413984b6068c09c81f488632e2c12d82d11e8e2f22181c35706050ee60dd800b095e06ac42880030d121b1437081a304b612fc1958fb91d150ed68118f8706010e9e02083a70376002c25781ab10a2396434484f487470f7c0db84330a290c0e1818bc281d303a41e2432b87a6234c80240fd81ca0e8c1da80fd06562c9a07ec0e50746002c1da84b91f720cac07e43b5963a308c0058167051631042a68c3e87470e8c25c8fb90376010413083b5075a296c2c58a6a876b06ec02082610746002c0d588510d12068c12d83ad06562b221d6c35f0c410e8e02080e500ca0e8c5c9806501ca01041d181ab001606ec42886890346096c72b43a387460e9e5be858b06ae2e6a1d1c1bb001606ac42886890346096c25a82ab07273ee472f432b86be1102155c003060109be1e883d2813b0fd404e413d9efa343a072c06501ca043e299823881cb0394007810f1852059c631410f81ca06ec020800f1f1219fc487837f04de25dc74140e58082003c0328f89000619cc34486950d72039408782ab0a660cac0b2866d0ca604f4594432b98562c9412d81bd035605360fb814d03450aae020800f00061b147c48673047619b42188b2a847730ac0b38c6a821f0d5c07280650082003c00186e11f121a2433f83e30376059408783ed0b16213c1688e88821f3a2c5e1825b0356068a072c0e504923df4020800f01fa11041a88f6d07a231d40b38c2e81fb31c40b38c2c81cb0104032800f00061b847c4867f1f6614cc1f1815f01ca110411d82c281cb003c1d1828b07a20f4c7484065821e03940988065001e001c07e812d05fa2b6207ec12d06560aac07e8c3d1d8e162c72d4065821e047c1c9810f01ca0194096814b01fa00c425683a7008213bc61d43a78086059475f4393821e03940968065023e0ffc1c98f7d07690e4e83f8f7d05ae0e9a17ec361064a0f6c17442ab8716125414f40e5821e04b408f80e5001e002c00382ab05fa024453342fd8082052c17e42ab825a0aac0d4c4b9018e2902072c1a9021e047c020812d0726043c08f8041035204b47be80e518de0a2c61640e587460a2c5c380e5159106a60878091021e047c0208f890cfe04b40a583ad035212b42558ebe83530194087811f00823e24344867f20fe1ae4370812d07720b4463781bb09562f040d581a8875b0194087907f0d721b840968f7d075a0ed6762828b1cb50eb67be811f025a0ee41d3cc6f07473df40008fb91e56162c74743939f1219cc1c981650cda010c59343938892010c63342ab801e0aaa17ec4ad1d7e12ac33f8f890557002c5cb413d801e01047c480031e7a19cc35c81f9027a06942e782aa8353068c12d8e86821f043c003800b001e019417e83a70746000425985310726077c0d44393855e0e4a1d3c0bd171d0e8e05e8ad085fb043c00783a3074e0b4c2b68c351d3e333c1b981bb05fa12aa1d3c3ff186a333c1588e528747043c0058b1f075a00047dc8ba6873307f42ac41df86c2119c13d410f87320194168810f21660abc219850f1dda01041f58ea0821f0b441cc810f00ca11641d1816503be07f412d83a683bf2dfc0d581df0769) (ReplayFast.packedGroup 6 0x39e419581259cf239dc1378e548233420c36289070d2a19fc021890f02be083c1688119024a14a4161811320ca073423b41259cea0a2c7854119813a39d473c83ed06360bda04ecfc305163c42042c03d0da5011e10d86f08073011c01c809d010a0abc6f2409d808e00e468f80470072021460181310376096c7bf858b041e37a40d78de4810b00e402380851bc62d9408c8aab000a00ec04e8dcd05c204941b989031b81021601c80471a3e011c01c8085023e37345b2811915560014098803b02ce37a429988e903e6370208cc039008e04646f18b65007602746e68125017a3702092c00d051d046601c80471a3e011c01c8085024a04646e041258262011c01c8b65001a059c1ab8de8810b00e40238b65180606ec0928131010a2aac002808d02c2378c189818b82d6053a0b0c005008e00e425a8fb91bd2059c68f40858072011c68f8131024a011c01c8c0316ca00ec12d82910b16083c6f485331bca044c1f28fb31bc605440428dc082a3003413c4131808e00e46d84125808e00e4092407f800a0234189816b0045011e03f80470072054409880470072003c1598c8682a335546bd8391120504c602380391a8901fe023803917de00e40238d45007e0544007807f1ac604c47c485330cfe02a46bf415185a63552098c00f13ae0f9c7d98d7881bb002c0ea407f825a35ea03ac5cb1cc900e603a803900fe037468d80311a320d842b7834d06e6109c4e88c7a816f0d842b7834d000202da06ec03900fe01d409880311a3102de05b82d880ff01d403f8361069a10cc287407f807201d403f8031055e356203fc075007201fc0078be9190204e41f78d5908c6243c4bd820f035e357203fc03900ea01fc01884cf17d2181c0dd804302ca35646ab856d0a5212d41b9817e80ff037409c807f007e06ec4eb860705ae3cd405484ab05a205846c2407f97d604b45f9407580fe00e403a80bd1a3101d601c807f168a00ec0068003031601d208ccff30c42115c1ed826d085e10cc1a7407f817a00e403f8031169501fe03f80390016054401d803100063e242ed867307da19b46ac8d5d1aae0e4429740d984360fbc341407f81b201fc01c8b17023200fc0dd826114aa0eb45a884ab0cfe00047c786df1f720cac5ab4119807203645a5800f162e00fc7c4867f121e00047dc8b57043a2d2206cc0d9007204620b0c24905a2364208cc00b035600ec0ea8f890ce619b45f88f7d086a2fd206cc03917ce002c01d8f890d1219fc0d581bb0086243c0d181610232193a03fc03902a2036403f81df0016001c5978a55035213dc5a8835b16a9077e0ef8b2f05462c5a0efc07f025a2fcc0eac03b035621440dd867f0d12054c0d181f11e7101fe03f8b4c81b300e406c80391a81054601c8031027104ee33f80a880ff2fac03f84af03fa35947be8d66827335440968d5881bb350406cc12d1a9101fe3278b4c80cb00ec58b4039808e019401c807f027604e40a880dd01b221dc018821b07de2a942ed84810c8e1a5c36c86c681b316fc1b98031192e03641f782370a4d037606e838b0ad904e603281df00ff02f40ea807f0072011c09c835704bd075603f815120fe0a7a0a8c07f00720194023804104b6059c83f8f890d72176c34a83e503ee083c0a8822b0476038618481d505b901fe05e807e81bb00c46de406580ca00e41638047179e086c1f780e10bb5021629988e91f72177c00b808501b90b1e01c825b0522086c2c5804706ae329214fc6e10d8a030206ec5df0a66138451580dd058d06be7dc811309c2107402f834d06c606ba12fcdc7001a2da20a8c1510a66044c2a6825f05ae37d20a8cdc71efa0b5c6fd40658072019403f413185fa04c2032c04702a2011c2c584bf00c901fe02380311b7a04b46e2406580ca04b47dc8df680cb3ee46e94039808e01946d88039006236ac1b0856f069a0dcc21389d1192900e60238db100ca2d7401c80bd1b5500e601c807f001a36cc147c30903aa018213dc6df1f1e0fb4226422b9b8a08ac6e3426b800a2da212fc8e91b8908ee6f88ded04573ee42ef8fc5072213cc28b41ff801207ca0a8c4cb17fd05360968db480ff0fcc1808db90a9a01fc6db413d8a0612fc1af812b07460bba092cdcd013b04b46f2407f801a0fcc16b4065808e01940238db480cb04b46d6404782a2011c04e813b00fe0194092800f000e08ac023809d00ca01fc09d8151024a003c24a80bd053e0e4475b4125894a049413d823a824b049409e81ff04bd04f624a813d053e0c141b982fa824b04940a683db050d053614581671d72153475d4125829a07fc145816702490546023809d00fe0194135815084572b541158afa84d702f41be41518276054411d83610ade0f6c1b982e9060a0bea11dc2af1d6d05460a8823a84bf08c457c423b9cfa08c683f83e682a3054473f822b1cad05460a881ff808207ce18584a303ab221481a4151827605341578afa829b0ce409ec0d9106d04ee09d834b069e10cc097413b871e09b4097825e824b2bf42a68afe813b0194023807f013a0494007825b027602f461c413b8522086c09e4125824a0a3c7c486730cfe04ec62e8165082504ee1478003024a053409d813c829b0f9c1588cf8824b0ffc092800f18720ac4669412586ae0a2c0b38f7d1e45027603f8065013a049405e8e56827b)) (q (ReplayFast.packedGroup 6 0x375c0568ef91e02096c3928fb91dfa3bfc2c58f4d18a61a44247839503a60c141f284d287af0f8c1eb8e2e87c71b2c6eb800f0d561bf412d83e31dfe1c5c67643e3801e0a2c7da8efc87af011c78043b989823aa46eb800f1ce212f435641e18d2e07821bfc70306fe32c21dac3f108a50eb67628cd71d8e04cc75f43ab801e00345ad42c780120b1a1d4c7151d590df61be8eb2874f010400f40ed896a03b21d1c31708b6141a1cec12d1d250e66395882c871f0b8c578438b825a31ca1c4c12d1bf10e0e6e4800d16d50df60968ec886e3067438b436384b61c5a1b0cc15008e30021a9cc9b008e32ba1a5cc37001e30021a2ccdb001e329216ecc0b001e3102166c2dd05990cb65fd800f18450ca62758876864337240038ade86370b1c0028b4a862b0a3c55a800516dd0bf617e800f00122a8a17ecdab000e2afa13cc8e304f10bee17d8a71001e29d217dc00700122ff2174c4f1166e001454042e194fe001459942dd8012003452d42d9956600145b642cd957e00145be42c985922b7c0068a6c859300140048b9c858f2a5c0068a54854700140048b9a852f2a4c0028b46851f0024006805b14b109e65508d9884cf14a418a426184063faa127c1ab10dd08f61038148808b0694022423b897a121a0f2c5df03c901fe01b807e82af04840ab422986be0e0a026c35f009901660068058805700ac15f41ed86be117209ac2c909a9011e09a80468353131414b417b82f6150c7ec8a0e82cb074c28f846b0bbe0eaa08ecaab000a2d92057c0470072375c0578dcb0072011c0188dbf00023ee41688ddf1bba08bc5548c9b01af05ac07840af8072011c6eb800101ae02bc7dc8dde815f00c46df8001043a08441f686d906561b147c38c9b1f7e02ba06bc039008e36ba058c25b06a502be10886d90436000405881111e9a099c19586c10c861c9c166882d0aea08f420b80d6808f00e402380af1df20474057803919da0d6c1688efc823b02bc01c8e7081971b7c84e40af815e00e402380cb023a086c2f7867d0d2607dc0b0c25b003d032e0658007001602bc0188001008e00e47558cef0436007c12d81f70d221a547dc81611e6e1b7c1958f06819702bc023803905660472057c1a90062000401c8cc1024a059411083f12042138c05784890cfe15ac32286df0e9a032c1e183c71f9e104421d83d68353011c01c8e728327002c01d8522809f00047dc8cfe808f000401c804704f2011c0278039035235b40b3800b000e064a0d4c0470476011c0278f7d00723bf42e88ea8808f013c7be8039008e007c00080310352096c0208fb91e2207f42a0864f15ea10245d941a99f723ac2023c04f1efa011c01c81ed003e0ff410e81a902223f0a0d4ced70082078c1cc81a883db08742b380311d5e07f40f681e30952057c5c88ad30c263ab41278072809f000401c804f024b3ee473c404f807239c413083fd008e00e4731804f0452049400f404f9fe60f241e986d9009e3302130c0391ce2095e0188e54847700e46b64229800e2b0a0cfc64f14c1066e114819f0336271a114c73d032a09820a0c1fd0281049625c804100061b8436282711f720492113c3ed07de336a109c3f11509011e01c8047003d0736007800b1725064e5d5840915d905c61ba8377081a140209bc1b90de504c610e84830151046630780a881cf07e412b409d9f722b32035c4190585011e0238039013a01ac0738c5306e23154613816517ae086c1f7817081cf000407381191df23ee46768eff0436073208cc0e7001e0a3c113800119de05947dc8cf5026e408c7bd832a81cf00047398e7119823ee40b2810901cd0276035800f000e027408c8c4506e2315453b84f717ae0d6c62b4119801e001c08c8001023a04240988fb91fd2084c2f7835b0cfe064c788421395de08bc755413184763ee433f81931db104760008cef1f72059467a8fe903da33ca08ccef91da23aa457684f719da0d6c77e40e79cf202be30d9020813b00047318e55045e2b0a035c0af00d6000401e8f890d2a3ee47f4809c815f04c461340478072011c057837118a6084c61380e717ad02c60889014815f0464003800f016239c47548aed066e3fcc6768121015e086c77e80330642057c7a740b18232001c00782f10002052c058828f05463df47dc82c702120fbc10d8401045a08a440281b902390b1e6798cf5022211b2151c22719e10a3e668822787de086c11340b1800239545618cc11fe63ee408483c9016239e208cc001023239c40b382799f723bfa023c03904f2011c61b83fd1889011e13c8001007a011c0b1897f0cfe0a3c1fe8e6320463ee476c428f800239547dc90231d61011e13c8047001606a413c800115a63a6c72a832d1efa3ee47578eb109da057c0f64047807a3e2434a804707fa2b84731833719be04841908ed6808f2b4c74d8e5506f20f940238cd084f300c476880971ce109be1458c5680d701045eb8c5500d6309a12fd017141620b211dccdf0bde3b4a098c389026108de1fa8221068908ae0078eac82e30d6c1d4817118ad084e0058b2103e312fc1218fb907da31620efc109087907562d284a1106216320e6c5ef1f2612da09bc6e10d2e1b6479a9023026e40520d4c1a91f7a103c1b68a6083532e7c2048ae082c32eb47698eab15de0ca40684131842639ca092c1250972) (ReplayFast.packedGroup 6 0x146a125c03d067640bc80283d3085210ac1ba83111fdd025601e860d0c8604242cf855307de10a404a80c8847f30fc0188c60842f2bf41858eb881a730e41808c40810302040698dd501a602046fc81a3825a378206ac8730a69034e06980d501023b6a06ac08101a63b9416980311d4d016601b800b00b1034e06a80d3010239ea06ac081073a034e06980810716316a069c08101aa025c02b80d307fa3aca069c03f1e122bdc00382e301a63c4c0d58bb50812056604b8eb281ab020406a8097025a0ff476440d5812e04b40ac80d51d9105360b68023806e008a06ac4bf06be014c24d855706d1020604080d51b5a05346d7408181aa0204732808101aa068c0188e528347020406a82d31cc5050e1e283df084e1452040c2d101aa17d406a8143025a015c6138e77158600fc04081d11f72395410b83d10da90206096803f00ae2b0c0038e771cf2020473983fd1caa0f2c660408180ae2b0c0d180811ca9068e01f84bf00ae2b0c0b6897f0e0e092c80b414381aa39d406a81dd0062396a06ac0d50346050c6e54201830208042a141438346035462281a301aa0b447688143006208fc0248e9a847f00047698ed71f720a6c76c4143807e050c76b41a381aa068c05e8378834703540d18dcd00620b4c6de41a385a203540d180011f7202dc11f803f04d2003c74e423f807e00c47518ea5047e3a7c1718ad10302150c1008ea0847f00c40998cce8347035416980011f7208fc0d1803f04d300047dc8347072a3b8a11fc1a3007e00c47518ea503fa08fc667417d82fa14cc1c34023811a008a0d1c00f00162e3a05ac1ab0ce61a2434a81bd034607dc0af80b4849f42cc1b285b30a09078e294843e833f275c16b40d581aa067c60080d518a60b4406a800103c60ff47dc8c5918ae31540998bd6833f03540cf8dd7081603540cf83fd05a2375c0008ddd1f7237646ef8c9b076a007a0cfc0d5033e0b4404b803f00ae2b4c1718eae833f0b4406a83fd00ae09a47ee819f06da22ec05980a6833f00fc0cf82e312fe3c145d88673049d09a601f838f04d1035604b812d03ba30f40ee812d012e371475b80011fd23ee40ee812d012e035401f8fe9025a0fcc56c40d581aa0eb21f9c2e31d89067e57981fd033d0fae66483eb19790ea61a88316872b08fc6704379988e00c461a429b8266337a136c3951551078e62b8c37091a314a0a1c2e315c101662e18058827f003c0058b368223003c0058b9c820f003c0058b7c805300a408f81070e2a3bea083c0290e2a041c088811f1cea123413441118052047c38a8e750052041c08f8057022200a438a811f07fa007c12d826915e204fc78141118052047c1d4410780521c5408f8dda81a73cec43740cd8016001c530408187a21492014c029010203340558e70819b00a473f8081805202040558ed1005202040668001020e3ee4168886702be28d405581c706f2096c10781f70d1e3d2477f8efd19da20cc1fa81950802151414a8860819b02ac6eb408180520fcc77d80811af602f478e85d11d6d020616881068053041c08880ab019a398c43380011f7202ac51a81c7006239542a28fb10bc60a6c28f80810a520e5c0698029028503360838111019a219c0af8a35041e0b4405580311b96007c12d81f71d363b5c34781fd03c63d242258b9f1066001c1b681a5107e2b82066c001020e3ee41688a35041e02ac0e380310822007c1d3825b03ee1a4434a8f370c7e1c8c36f897f04da10bc0668cef19e6104c67a44118002041c7dc82d1146a083c055841106f2096c0fb88b7082d0de6055801e8223044473a8031017a396a088c3791daa0de408880311d59044600081071f7233c400f825b02223c321bcc03106f202f475043798002041c7dc8379006202f476382d11d8a10c47a58697060110c60188cd6885f3abc75584131d6109b685c8a0f0bb209b457a441d801e001c56944179bbe37646ee841387da20b2208c2c5146a083c0e38107217207a42ef837305a2377c22a8ddc84db0fb42bb41ed886609b20f5c1ed03d6126a1ffc3ed0e15041e08383ff1e0110261b6887287ff041c0558f20820f041c38a84088223044480d410787fe041c207c0311d65102e0188dbe820f0ffc76d840907fe007c73d8a35041e096c0fb86911e6e18fc34a86df19ee033651a820f07de03347db81070792121402583731319102678783ff815600c405e8ec887e70b146e64379858a373a076c4c101de142206ac0ed06f23df406a854282b305640f78fec83bb063c84081dd00a50eae1d58d9887c70f441688ddc87af0c141e4804a8773087c25b4395800a2d8a195c03706550b161628dc50062379205ac1b901690b161628dda84d709ac558407d9f4e01f2195c005011a1a9430342c585aa17246f280711bee3ee46fc426d84da0d3a12bc35f10e508de6d78d97007236ea117c6e1065508560848236821b0c4c39c405780ae007a06ec0dd1769015e02b8001045d015e1dc805704ad02b610a82c5115d015e000810d012e0df40238ead1b7e3ee439280ad1d623abc755821d0b163f0c61b869100ae074a086c0010772025c08641f5910e07d2134c2691e1d043670a839509660df429885331d5e3ac40868eab026633421cace150d9636fa0b2c39502c90ee61dc822f097e0ee67388ea91df60ee41f18e2f07ae)))) (q (q (q (ReplayFast.packedGroup 6 0x396c74980030d7204947da8fb9096a39fc74386531d1d0496092817b1d0d049618487391cfe0fb474840a1814202140408125029a00fc7c486730d2a13440188efd05a23c020a6cea9007e3e24339869509a23abc0a68fb51d6105364ee89d900061b843628f890e5201541f6902f200a0f4c7558ff906ee0dd41878ff0824b049405080311df5050e1f783ed19e9049605080851d5902d60858fb2814302d401080a1010200fc7c486950ce6000c26883e7024a0b4408d80311e35049600084b3021600c478c411b830214a41618073060a15a411d410b8302150c100857d00e502d60408085007e3e24339869509a2000c05a82d106223af205ac0b51d71028601f8081004202847c486950ce6042c0188f17099a05ec7da83848217000c1f340a18102021401082f102162e5c2b690b301423e02085c64f03fa3b241688ec4816b176c03b83ef044e0e7c66c4085810a02d461480810042021405a8c27097e140c0248c2b05e2156c095835f060a10541e48c3304e23ee46178c3101d30fb423783d2819b000c02c40b5810a020425f80b5019a39c4001805901cf049473d40cd8042012404082f10256140c1af855b082a0c1405a80cd010a039c1ef81b70a2a10cc74240e78792000c81a86e101d103360428081016a39d40668e7e812b07f42cb871f079e0f344664085812a00840428049016e007c62a84bf06da22ec1e4825b18b609c47dc8c5718b202960fe859703e9021604a808517de2c8c12d81ab028231941388c60810b025404082d3003e021425f8bd70aa6234c34f40658082019204ac09501020b4c05a8f890ce61a5405284d10235029605a8f890d2a19cc1b688bb07920b4c2a984d110e633ca04ac0810042029428180b51f1219cc34a80e709a20254085811b9dfa09c4780410b86be22ec43983df036e14542198f24812b02d400186e11f121a5433984bf014a0164080801f09a20b5400884cd03f6025467a8fb519e504061af88bb0792050a073c0e71df602d47c4869506be21cc6bd83850a39039e04080b5019a12fc00180591e1a3ee478740cd80060a7a060c5ff078902d601e80cc811f0db41bd88ba80b31b14117405587da40bc1449004804b2ecc7dc8bb480430094010800705fa0b4c5614021804a00845f38081003e2a5402c80551a7e00fc0f94055952a2f9c6a78f7d0236015202ccbe7007e020400186b91a96033469f80b51a8901565a4808f1a8d00860128055184e009402a80210102010461480030d8a016453990051f6a30c202cc0410006016202ac021004a01541688e7a80ab0084012808100aa03040738fb50102420c3628e611d0a089474c40e785a20082060d08300b31b84362827101823a1202ac2d1159d00860128021184e009402a80210102420c35c8ac31cee39c405a8e5480ab008401280811cf62b0c25f8fb9029a39c2010c041004a02041698021185e30a4539810b1845008601282d30102016472b8ac5061601048418f990d720d4473f82df079200845c190b308f608c40538e7d020214a425a82e70a09008630186270c4602340d5864f00aa039c010405980823e2484187290d8a1ae410b824b04d2016485984270b3e0faa02cc04121061ae402c8fb30a663a5c05a8e6080b30bc415e805902162df40478e5880b33a2472e8059171109a6178826907da40bc8028373060a0cd415e42699cbe02d474a424b9d1e396c11fc30b0215085e84186b90dc22b2c55f884f0ca60fb45638acf04922b320d7c36906f60ecc1a1414d807a420c36286e11cf20fb480283d3021a0c141e48fc71ce5042e7b5866a811f0c4c0a64025804a001c085808f14ee0b4c17d410b804a0a04066c2d3003d023e0128081011e001c066841d097e0db40858fb915ed042e57689a315e9023e047800f05a2095c190408f84b6001c00782d3026a2b6c8598f47084e1a5432d80f50651009601281af14de023c5fa82d117ed023e0fe810b011d06be01281af04de0b4462d41af835e009404082d120fe085c3628c65097a0e7c53c822518f1085e12b8c42835f009404081af05aa0a2c11f41af84b601040d7854102da31da0d7c2d314e905b61458c3f18c212fc0388fb918e900960b68081004a007c0d7821700623c0210bc2d102d906be1688f0121061b843628af70a6e2884512824b0b0905b6012801f02da0a2c0188efc82db0204012801f05163abc0b6828b1e2505b61458efd15e6420c37086c5143a286c25f824b1f723c42047c1fd077a1502012c08f004a2a6c13482d11b01009604082d3011e06bc018803f13ae1c2436282e31ab6085c6ab831302da401401242179efa357a0d7c03f0c063d24306869309a22a741688a9e816b0f4416f408f810200f43038625120e1a5484186b90d8a0b4c14d80b50516096c0d7821706160b7c25185c50e72110c1bb8375080e14741ea86e30dd21bb43668355011a00842168679011d085e1688ebc835f420c35c86c5007a085c75c8f9905be110c2e2873906ee0dd420383e8816b00f4483869521061b84362828b04b607dc10780b5035e00c4188c4bd073e176c1f682d11d9d06be01889e71d8a27a41258ecd173206bc765429b85360a2c57e82d116010a6e040908305a60a2c14d84bd073e0c042ed83ef151d0a6e0188ada84d335f401f82e2804b0c4c26c80250d3e) (ReplayFast.packedGroup 6 0x367c06a8dea802f01c41688017001636a200bc00b046e02dc01c80710a62005c6ef821d01520a4433f867d04a21b7c39383fe802f02dc01c800b00e206ec29882c50bbe005c6ec85a503aa16341b981e4802f02dc0388039002e36fc005830907c60bcc1a940b7801602dc07080e5046d039e2a5807281cb378407290b30ada109c1b98f771bfd039601f8383023237fa070cfb500e102de6f0825700e3002c05b80e100e202dc00580e51b3a00fc6cc8da507a2039c6d383ed0b2222541b9856d0755039e6d285331b320bc47d984690cc2324a072c0b70072102c038c0b7001601c4070cd9f01ab00e46eb4071801603540708da700e23672070c1d1016d03560058237016e00e41628ddd01a6377c1f680a902623e1c01e8dd881a700e416a81a71f71032e1f78f8f0c8a1b7c2d6848b05760f0c0b883c6816f37ac05b80311b9102de6f58de1097e0d7c45e83ef194d02d636f8446814b3e2433f80a506e60b6c0f485790372029e8098072814b181c2949035060a05fc03381b90af242e203ec0370b8a023403e40a1836e0a1c043404d8a52013204ac313074902066ea80778072372a02fc3191729015618783271fdd01461a183b306d100f6362872b00a9008624d83b303d5002e00580211b6200f40188daa807b002c01080bd1b5d008600580211802008400580bd17fa00c46014021801600f46f58031004101261fa856520350086005803d0042372201ec08100160084024803d1bae00c4040800b004201246df803d9efa0b140288031007a016c272818106ae017c03b833909d900f668f8f7d058a00f4483869504b607dc10785431556128c1a884b50a52078c15c8505216606d417340519b8234647be82c500a212d405a8fb30a52093c09a4051858a241c84187290d8a12d47dc80551b8d012600580210092106c6df40498102002c16880490062378c6f3830906ae32742228de880930124040800b0042370468c825b192e0b14168805103ee406c107817d1b8d01461f7845e8093020400582c505a2008401f804900b604d468c8dc3154a11ec85983650ada029c12d8313084e0dcc07b82f50caa03ca024c03f13ae3e243628695009201446f18aad047e37ba028c03f13ae1b147c4869500921ae40704049858a370468c8dc3154a096c189810d03ee40141f2820f0226371a010c0bd00a200840248081001609c425f8fb9017a375c6ee8dd91bbe326c32683d7088901460058de080430144010800b012a02dc6eb40958102008405b800b097e0db47dc89a31bbd0146010800b016e3782010c00b00420474028826d0102002c16282f1097e02161af855b025621cc0d782ee80a30084005826d0102002c25f80711f7209aa010c00b00a2378401f800b1bd60204005802080a3020400580511bae2d8c01b808503a2377a042c2d5034e0332028c08100160b14178803f1f121a54010805104b6347a028c2d503ee083c202835f03c6156c095834302ba0ecc18b40218c1a3d74162812b0201002e0288021010a0cb40058b1b016e309a028c021010a0204028834b001e310c0078bd306ae0b7406986971e960b4461f4051804202140408051016e314c0f88c5a80a3002c5908b2d00162c8c000807106050086042800f012a008472b8095010a003c0108e550102021400780950042041c0008e61216615b40288392804300840248095010a002c04080a1016e39c47398e7b04e212fc06881db1cee039c18283c901d102861698b80812b02840428095014a003c75940a5812a02847808095014202140058081176a12fc12183ef19ed02561ab8081010a028405280cb001e3aa475880d506ee0dd40408085001e3aa475883ed0042007c12d82d11d622764757820103fa3d1c75586910b2e1c8c3f781f50aea15c404a840d087608642f940d5a05e1b0434982d11d5e05847a340cb810a028411580a58142008404080cb04e20db445d83c9097e3ee4024801f04b6035477f8ef9014a3bf206ac4bf1f72050c12140cb804202840428271097e3ee4024800b175a2eac5d98bb102662ce2050c085001e020405080d501ca04448598fb5084e3af476681271e8e3374065869481cb02dc04280a101aa002c00b812b048e2efc5e58bc71e8e3d5408040d581420214007808101aa0444859856d084e0dcc75e8f771d9d0356050835f01aa3eaa050c081021e02140108081017a003c05090b30ada109c1b980e5068a274475d40e59eee35540ef8cd280bf017c1a6834f071a04ba050c00b001e07345cd8001172e12cc168810b17322e54099813e810b0214050808101ca30cc5f38c2905a230bc1e8825917a1039604280a101ca00c463240e5810a02840728c5300620212072c03117de096c1688c61028206942538169216612cc2d98276810b0284042808118462fa46218c3705a205b2050c12501420204042802101ca007c738803d1caa046c00186b90302150c50784b50a520b0c039811505320c141228f9902460ea208dc03d0006395435c86e10d8a39ec168811a81cb02840108125010203940a6411b82b605ea072c03f0236000c01880e482f733243298cc48237046c05a415b8d461824744414d8102028401f86070c7e3e2433980851cae34fc0a683730ada2df40de815f02b6083c15d8cbc829b1dec65e4125814202040428021007e)) (q (ReplayFast.packedGroup 6 0x1642f180ef028a05240c1820680db00dc25d8fb9096614a403f851905b60dcc09b800b00da086c66d407f8bc616c4077850680db002c62089ed13de243c33f80cb19b5006e29490b9003607a42f1839b075e03b202cc0592171017600680ac80b300dc25d81c9038203bc11e4035806a3b7c018800b1d4100d625d8019006a00c467d855d056600345dc403580163adc0058ead0057002c11385db1f0e1a5c0f085d519b5006625d8fb880170064005802b0072011c0578dd88057002c0238019007200d41fe8dca803302f400c814b001600ac02c805700ba13f47388e791cee330473980d7158501761fe8059803200d47314019803201641fe811f00ae052c05980190016016408f83fd00ae017400f8fc30d223cd412d821d023e059c7bf81b900da0594578406d87f600145d6405d8032047c02e40598032002c263805900a7031c14e805306be06dc219834880b3052c00c805900ae02cc036821d00320e9c005805700b2052c01584c700fe023c53b8af315da084c098408f8296002c01583fb02d619fc7c4800517622eac0788b3880ff315457780e5175901b600c805d80ae01fc036405987fa0066049801900160164047805d09260282047c09f00b201fc0a5800b0056131c0c285a9006a3b6410e8ed11dae3b4c2cb8401045a337c1f8888880b3027c03f8035017a3b6410e857f15c22e7c76983fb000a183a00cc059013e01fc005814b0182023c0e780191f55030603f80351db231142c5801e80b301fc04f814b006a0164059c4c701a1016626380b30ab60d7c0958241016a1d2c1a1805907920ec437080c0813f02f404f40b59dc6311c2c58d62813f00d400580b5013e3b5205ac02102f201fc01a80b39db2311406a813a80b307840018ae9000a2e9a01ac00b008e00d402c80a9829608da01ac0bd00b239c401a80bd00fe01640a5800b0056131c73c8e77028633041108e7501fa027c394882d1ce5028624a81ec8127076c1b681b30d3203e202cc00b04e20162036caf519ea2ecc00282b280b3002c023806d0072007c04984bf1bae377c1e08058813f01c405480a10bc20e5c16d40938016011c069406d817a01fc2638035003e01b477d8efd1dfe08747e1827d0d22024c39180b3105a0fd4676406d803e096c03f84c700da14b467a81f70d221a5479b80b4812700dc04981c901dd01161108888805714c4022802a80d3032c33f402b87c200ac0d440358016011c00b803505e201a40058047002e00d404f84c7029603461b681b301fe291c28481ef0321027e0058035008e005c010c23506da148200cc05d0866131c0c2835f00420d242e985b50b6211fc11682a501da0064041408f80ba10cc24a849306be145201ac0bd00690176263805c80ff3e5c0054035811e00d40058047002e131c00f8e73184e01fc0158e771f7239e410a8cc0811f002c0238017098e023c04f801f0b160ac467a40b39df201b4783408f98a63ee406c407f9ce62b0c5c0807f184d00d604f80b3060a0b4c1d3800b008e005c01a8037098e023c00f80b70832034462980d980da3162068c58b1e1a2ecc57a807302be008a05bce7115862e0403b8e788167002c0238017098e3ee40ab82d31cea002c0238017098e3ee40ab82d31df601b4786409f8016011c7cb8016811f14c4022c12109ba0afa021c19702520fe200dc1e908fa42e2005c0bd1e1e3c0400580431db626e425f8e7b00da3c545da8cf705660fbc10d8005117a09f457b84fb035a06c40c28083016e17a462d851703760dcc06c400b817a3c04787800b003603a403884bf01a2076c1b6840907b60da4022852b068602cc04f401b81c2023c204801a81770bcc67b408f81c2002c7898e7b1e120d6c67b400b9e1e002c1fe80a900e202840708529072e145c2f38157060a0cdc73d8f151db602ec57b400b8296002c787401b9cf6037462d400b815201c405084bf1f6614a404783e108123fcc00d847d2172100c00580730a8e41e4283401b8a52231c0f4801b0016039a047c5291f6612fc047853503b2100c83c83a281d303847848193176902ee0b183be816f131c07781c90bd2147c28c839709f602ea054c367065e187a03bc0050199010e021835f10e602a2021c3fd137201c4263814b00ae01dc0218f0f008b074c2598fdd050a14d2021c0b71cf6316c57b804502d6010c5da40459a0e2f145848a43148a086c0028117008a22ba072c0050159010e0028042812701c425f81e921720e5c0eb82ed0125038605e8de080ef1e4c15f807703ce0f6206acb9f0b122b8202ec05d018a0bbc1ef833080bb0d741ac833104e500d631082b500ba00d2011c005004502fe18d82d5058d002e005818c8147028c00540b7807e1c6a03bc20b017d00de0c38260805300a40054017806e005c0058bf900720d8201bcc0d002f005c01b863b1b9900de01b800b002e366c6ce812d1b4501c625f80b6806f005c0408071006e00e46ed40719bf200de01b82d1034500de00b803700ee01c201bc0710072377401b8dbf00ae2aa4004836f003d00de03880391bb601c406a803916c600dc0698daf00ae377c136811881ab01c401c8ddd1b5e015c0e880d11552377c1338305074a376205bc36b07be0bba054c12d00a6063c114890b09860084160831e80e337e400b8de1025a375200bc00b002e) (ReplayFast.packedGroup 6 0x130407d816f00b6011457c8a6500d62c141f6803b0931011626080fb02de016c39284fd061201340228afd088a2a1a026caff14d62c44329803b1ed5011618480b907da29a401d8738805b00040168b0f05a20004017802d161e13f4260804506be0bbc0ee855b07920c145868afb01362b92022c001005e00b458784fd01f62c345338b0b15b200ec0068afb07962a2a01bc12d0982013201ac4250a6600d2019c47901de2292017c001005e00b4014402f800200bc57b802915e22bd4576803515de00cc57082d115e600dc02a804514ed01867d680ef029101560e38164808b01140af805515a603ac18290170e0a1c9c1658a8480ab016c30c404585ca03fc569828f0c3100ce0198af0806b10940bb853100e63d9c01a403395da0fb42608aef00662b4c1388af3117a0d9c7d6804502be094c27d8fb101dd01162cb83ed01320c1402583c9036e0f0c2c885e10db20dcc37f83b70a2d00ce57780b905a22bca017c029005a13f457b402d89821b2a000c045000238e455b802d156e38bc71c802f00aa38e42998fab1c2a00cc01783c300ae1b641a08e2280ab38bc2998fab1c2a00cc2ef8ab71c62015c16d82551c4500ce1e88092805f015c71183ef195d00b67178e37005a0fc4657402d85a238d471b8e2f195e00b402b80671c463854304866107a201f2016ce2f195e38d471b8e310b2e015c702822d1c46100410f8133017222246ce8e151e62169a000c0011a66000401880bd1a5900060168031008a00b405e8e21000242dc2138cab06ae38040588e1e800300040968e131c423ee470f83ed1c0230444dd89bf013e1a4434a86971e6e1c8c36f803d05ee0be41e383d31c320c341bb842900a900b6022802d1c2e390409e8ab8805b01140968e25008a2ae40168fc506a201043258e4116e608e40ba80611c7500b660b8cb1025a01b402081090106003c006801700660d3c1b989a505f21aec35f86c10dee3e8c321807b0192022c0678233005a00bc0af8189060a01bc71d4033801e005c213803301221902019c1090192033c01986bf0123195c07a8e068067233c17b83050066062471d40838212010430387130e7218ac31f8373060a03241a780cf084e00bc33c808b033a01e2036ce4106ae0a9a033cff3066e019c2108154808b2aec71e80450062386a022ce3d1c6602441af84bf05d6389c177830507920bcc65a4027897e011410280eb1fba0c944468087004e11ac0e280ef00da020a056c00b1d91029e108881a8103006404040a18032011c01c8dd8813f096c80d8caa812b0fb479b8723205e40143bb882d06ea0c3c146409385a238d2047c00b1b7d02261f683d3013601f62c886d9060a0dcc391833480eb3ed45e6406d84123f02035cfb9160d019601f806480d3089c2ed405f807e1ac202ec05f14b9008601080b280a33ee46b4404d86be04ac026855b00a20bba027cfb3072242dc0df82db037211cc1508579014d01161b583dd05dd00ae1af80c28033013c022804f00560064742402b809e00ac00c8d010566003407d8bbe80b30acc680404f80560064005803106fa3b2407d84c11cc23a9c66e821b056609f416481ad03620614041804f1f8a42dc1c881c908a211d4044404f99ba086c4fb89f3188601a466e8639188500ae00c8f01006200aa022c01900163af2015c00b1d660066260802b0032011403a8019001600ac72b8e7f1f723a0c0278cc305a2016474082cf1cf9013e0158019008a39fc07d8c2903763ee4741800b1cae2e0c0278ac5030a017473e82d11d020b3c661405d9f723df4294818900d613a2027c00b1cae0034185807d011a0dcc0a7815f02d6051c0a28e7d0406231c077404580560064738403780ae2b0a015c031005500d6161841900e500ae01580190016136c72a402b8032002c1ab802b1ca6397c72a83ed05a2397465e82210bb609ec7c3872902a620b40dc8e5b037e3962015c01906ae002c0a584c11ca6397c72a84b118460fb407d8e5b0056061401a82d11cb216a472e8597197a08b42008044806b002c611803d1f0e25ec65e402b96fa394c55f82cd00560af4046818b1cb100ae16689d7007a396a00cc019012e00ac00c811f0016052c09682f1095a335c10d8f7f04b604e2015c01900ae002c04b8cd115a60acc002855d1721006e01f803b16390066005801b00323a740158ce08033006427e82d10036130400580311d3e3a8c7528ccf043a0fc401b402b856615740068ba08037130400c814b09fa0b44015804f006a0c241bf827d0afe06cc036801b00ba0fd4024807f833a168a02eccfb1676018402e83511f8a2f6200dcbbd003633fa036cced1dfe111477e40359df203ec01a404f8016052c75d8eb51d72087404a859715aa06142d48401045a3e2c669402b8062006427e82d10982002c0158eb1043a0784395842e806f07841cc403599f22edc00dc00d056500667be803500b2006425d8fb9016a002c0188c351d4a162c6a84019806a0164049806d006a00dc25d80191f7212cc29480fb00fe0b6c85c8373037205fc348801b0abe3f0c1fa8c8680372ef400682b3009d006601a80370016052c00c801b011e231c12e85ab00e6019c0c483b10679024e018806c811f12ec0778423039501b601a800b00da016425d8c391f723aec2c58d5480db01b402cc0370976))) (q (q (ReplayFast.packedGroup 6 0x2d4a01bc0fb048200ac07d84c10002004401b8c8300a202fc09c82d1063a358a01bc02b007a096c01c80ab1d4233940188036807300ac07d8001002200e45ea8ccf05d2420c1688ce105ae339a01ece69197e02ac01cc00101f600e46128b7f000a00b201cc00109fa03ec12d8037006200e480d86910d2618fc19f83f7056d00e677780471d4900de27e80fb006e1a5480d8ee2806f00047c480051741009600080110012001416682e90546017412d80488043001c01484c101f600f4012803f0042000401581ff1abd008607d803d0002008401581ff19b9008607d803d1f121a5401c80210982000400880ab1866096c80d8c79073e00dc63b8c6500c6310a01fc001002200141648085178d00e600080fb0022181c31f802d171a2f1c1dc8075006e2f2c5ce8063177d00b6303862b02120004046810300f20dcc0ca819d0f2a180433c4025805203ec260826300020ccc7788ceb175235ac055800501463144303808d021218ac3b1810300f2038c1544021800200ac0ff8ec8803b00640038001060a0c2c1898eb31e1205dc00e40198052001a00bc0011daa3ab477d800906161a7c678400f897e3ee40008143001e33045c080050d3d003e00084bf0e7200140128bb1167200bc5d6400d80160db425f805f0001002e0038029097e03143a583050792002c7dc800f1daa003477d400f818a1d2c20f84bf000200447d5803500ae0d0a006c4bf028622f2005cedb01763c02003c00f001a005c00380fb0982002c00080110032392c708802d1c5a2dec65d825b0e5e1a5480d8e51073e393c01b8e4100c6388200cc00f001a005c00380fb0982002c00080110032008401f8cad017a32ac1708fb9007100fe0058e3d000203ec260800b00223ee40238315007e3e2469780151c5500fe000800b00220c547c48695007234b47f38e1e8073002c000830b054e1ce2010c00b1c0d0066007800d002e001c07d84c10016000400880210032380c16c8fb90d3e383c18580cd1c0100860058001002232b405e8cab05c207ca00cc00f001a001c2608fb9001e003400b8007001608b415384010032392401880471c3d006600080fb0016004435b82d1003234bc4c28987052e34e47fc88950d3e1dec1e783cd08c20e841494019843e0004005825b20361b4443c86910d2616d4391833f111615d429c8b76802b096c00a4017800e03ec0058001025a392c5ba84fd000a34dc65a8e0b06c63922003c00b000e04b47258e3d0062013470d40078016000400b8cad1c06366c0038f890d2a34bc12d828b203638a47da8e2a802f005c00c8021005b002c69e40218002002c68a80071f1219cc1688d3903fa17dc2a04019801634aa00bc0010016005c6548e1105a2383400c8e0100c6381a00cc00b008e382a00bc0010016005c649825b197615041688cb6802f002c00b825b1b52002c000897f0d2a150480d8e4f1f6a394200bc25b0002002c00b82c50a820b447234017808e0004005801104f23e2434a901b03ee083c00b830b00621ce41f281130e05005e0058001002209e46cc8e1f05163ed470e400d801e002c7028e39002e3674168800c802f002c00f825b1c7238bc000800b195e00440188e15004213f45b88e37203a0cfa006c00b0002003471a81990a81003e1d3800b007e010401d8b47001615b469b839117c9002e0228019001600e41c480010022006400b800b007200b41578391120604d400782b3003202a2005c0190002326c0058dbf00120acc6d7400f8032329c0078c9a80cf0ab4248405f975e3c3403b8ed480b7142c738405981d600a202bc3bb076242f2029cc39186a0aac620404f800200240028b96809b12fc029404786be12fc177812b1f5601c428a8223086616dc0db83b30a2d003600080071c6a00340fe81a11e7101160cd8000807b00ec02f80ab178d00ce2608032805f0c4c222402d858a3752007c0190071003670281411c6900060008019001a00e4023800f1552375c01683c905a237747f983d11b7d00b602380190072376c6eb8057010202241248dde801f00040068047003200e4007808100ae2aa2007c001001a0064023814b046e00040068047003200e404780470032028401c810f1bbe087418480191bae029c1f6807e801b00040068f010016103a006c0010032003400780bd1b91003e00680ad001a002c007812d18863af4753802d0ada42cc1b9842713a23372016c03f02222e744eb81931d8612d47d9803d014a3b3a007c2af017a04445ce819300763b0c7c4867f009d003600c800d001e00c402c8e84801b00c46f54001800200a40178001098200b4259812d001a0d7c0958283093e125c1d983810a2a145c2db8438801b00bc016812d0002130407d816f001a2bac00084c1005e03ec016816f001a02ac02f8a6d15be29e4164804516260e7c5808b1507da275c0a8803d1611011601780fb001a0004260802d02de0b240558a7915be067c580400d805e00b40968001098203ec0b780350e4a003455f8ac5013a2b2c56080b9158d0036000802f09fa00b426080fb02de1c94096804515d2297c5738ae315a200ec00683cb15050116000802f09fa00b401a84c101f605bc39280ab008a2b5456b8adb15ba23dc53a8a9704b6013434886951e6e1b7c817837707a60f3c04a404da0362a02022c725006a) (ReplayFast.packedGroup 4 0x30f2002c007000600a4002812d1d26025c76482e50ab60c1c06f40058006001c01486b71e1e39ec0028535004e0562002c15900b20c14787802900020b944dc804302be05cc5da836b004609fc62d81c301dd000e00080030032007c0058edb19ee0074780803109163acc36289b9176a001483f400b802e0d5c0018019000e0004006803505a2002c1d380210012334474d8e551d623aac0178eae8017001c1ab800d05a2000c00c803509820004008800b06da0e9c00a800f1da233b477f8efd005e3be200ac0b71cc5003e00183a7000e0b4400c8035002e0d5c00f8001001e2e7c002850a801f000400783050626012c6778f07079209d2006c0031df600541d3800c802f0d5c0018019000e07e41d380251f82005c00584fb1f62003477d4025800e005400c84c1028e052400b81730362178c7d881c509f2147c01285bd052a0572012c003003203e4000801108e2041421b849d089e036a010c003003e0004285805b1982398c15e869e802f1304030401580060e9c00b4003800e0084014800101f613f4015803700060104012804f03fe3e2472d8cd7002a3b1a012c041005613f407d8001015600d401281f3008241fc029806900822e4c0168cd28007000401584fd01f6004405f803903fe000c6aa83011ab900e6032803b0156)) (q (ReplayFast.packedGroup 3 0x3ab40338cd11d623aa47578035186e087c755824d003d003e005800700060014008800f001a3bea008c003000e002c002800d19e1003e00180070022002c00282d1001e003478540118006001c014800b000a13f40068f0c801f000c0038059060a00a4172815f07fa002c002821f07e2097c781800d80b20c94191802905ca05cc0388033010e17940e282650a3d002e0038003000a0b4401484fd025a03ec0ee804f0016396c5c38e91198e39fc747803b0795002e0018097000e001400181dd023e00a407d801b025a013c27e86b70002004c0af800b060a0bfc1b98cd7172e3b1c61e83710655002e0008b970046) (ReplayFast.packedGroup 1 0x8007000600a400284fd05a2002c0078cc11cea39c473c8e7700aa08340068e5500120f2a007c003012e003c005800700060014168802909fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30004 : (runProg 6 (evenMask 217) (s30004,get4 s30004 0) p30004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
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
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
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
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h67 h73 h74 h85 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s30004 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5247,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1333 u10 10),(R Z6576 u105 105),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z7087 u37 37),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7578 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5674,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1559 96),(R Z6769 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2437 112),(R (R Z7297 u75 75) u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3506,(R (R Z7715 u89 89) u105 105),Z3506,Z3506⟩⟩,⟨⟨(R u74 Z714 74),(R Z6002 u105 105),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6868 u61 61) u105 105),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u118 Z2779 118),(R (R (R Z7382 u61 61) u75 75) u105 105),(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3793,(R (R (R Z7802 u37 37) u61 61) u105 105),Z3793,Z3793⟩⟩,⟨⟨Z1025,(R (R Z6290 u61 61) u75 75),Z1025,Z1025⟩,⟨Z2006,(R (R Z6984 u37 37) u89 89),Z2006,Z2006⟩,⟨Z3032,(R (R (R Z7473 u61 61) u77 77) u105 105),Z3032,Z3032⟩,Z4910⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5280,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1380,(R (R Z6625 u37 37) u61 61),Z1380,Z1380⟩,⟨(R u112 Z2280 112),(R Z7106 u61 61),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3341,(R Z7596 u61 61),Z3341,Z3341⟩⟩,⟨⟨Z392,Z5744,Z392,Z392⟩,⟨(R u96 Z1607 96),Z6793,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),(R (R Z7316 u55 55) u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3614,(R Z7737 u55 55),Z3614,Z3614⟩⟩,⟨⟨(R Z774 u77 77),(R Z6058 u89 89),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1844,(R Z6893 u37 37),Z1844,Z1844⟩,⟨Z2840,(R Z7405 u77 77),Z2840,Z2840⟩,⟨Z3850,(R (R (R Z7829 u55 55) u61 61) u105 105),Z3850,Z3850⟩⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),(R Z6342 u77 77),(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨(R u48 Z2035 48),(R Z7002 u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3077,Z7495,Z3077,Z3077⟩,Z5063⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5376,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1444 96),Z6668,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2352 48),Z7135,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3425,(R (R Z7617 u61 61) u105 105),Z3425,Z3425⟩⟩,⟨⟨Z518,Z5834,Z518,Z518⟩,⟨(R u96 Z1649 96),(R Z6830 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R (R Z7345 u37 37) u75 75) u89 89),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3647,Z7757,Z3647,Z3647⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6110 u77 77),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1868,(R Z6930 u75 75),Z1868,Z1868⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7435 u77 77) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3876⟩,⟨⟨Z1184,Z6414,Z1184,Z1184⟩,⟨(R (R Z2105 u9 9) u33 33),Z7024,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3157 u117 117),(R Z7524 u105 105),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z5116⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5536,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6723 u37 37),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2403 48),(R Z7155 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3454,(R (R Z7696 u61 61) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z622,Z5954,Z622,Z622⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6848 u37 37),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2672,(R (R Z7363 u75 75) u105 105),Z2672,Z2672⟩,⟨Z3706,(R Z7779 u105 105),Z3706,Z3706⟩⟩,⟨⟨Z990,(R (R Z6252 u75 75) u89 89),Z990,Z990⟩,⟨Z1957,Z6950,Z1957,Z1957⟩,⟨Z2996,(R (R Z7453 u37 37) u77 77),Z2996,Z2996⟩,Z4763⟩,⟨⟨(R u96 Z1229 96),(R Z6544 u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2182 74),(R Z7066 u75 75),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3251,(R (R Z7545 u37 37) u61 61),Z3251,Z3251⟩,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5258,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1351,(R Z6588 u55 55),Z1351,Z1351⟩,⟨(R u48 Z2248 48),Z7092,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3320,(R Z7582 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5695,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1576 32),(R Z6773 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2461 48),(R (R Z7301 u75 75) u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3524,(R Z7720 u89 89),Z3524,Z3524⟩⟩,⟨⟨Z735,(R Z6014 u55 55),Z735,Z735⟩,⟨Z1821,(R Z6873 u61 61),Z1821,Z1821⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z7392 u55 55) u75 75),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3800,(R (R Z7807 u37 37) u61 61),Z3800,Z3800⟩⟩,⟨⟨Z1031,(R (R Z6305 u77 77) u89 89),Z1031,Z1031⟩,⟨Z2015,(R Z6989 u89 89),Z2015,Z2015⟩,⟨Z3044,(R (R Z7478 u61 61) u77 77),Z3044,Z3044⟩,Z4927⟩⟩,⟨⟨⟨Z186,Z5304,Z186,Z186⟩,⟨(R Z1408 u89 89),(R Z6630 u105 105),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2302,(R (R Z7121 u89 89) u105 105),Z2302,Z2302⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩,⟨⟨Z405,Z5764,Z405,Z405⟩,⟨(R u32 Z1629 32),(R Z6798 u37 37),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2483 112),(R (R Z7321 u75 75) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3618,(R (R Z7741 u37 37) u105 105),Z3618,Z3618⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6074 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1848,Z6898,Z1848,Z1848⟩,⟨(R u118 Z2867 118),(R (R Z7410 u61 61) u77 77),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3856,(R Z7838 u55 55),Z3856,Z3856⟩⟩,⟨⟨(R u21 Z1100 21),Z6366,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u48 Z2047 48),(R Z7008 u61 61),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3100,(R Z7500 u61 61),Z3100,Z3100⟩,Z5068⟩⟩,⟨⟨⟨Z258,Z5381,Z258,Z258⟩,⟨(R u96 Z1452 96),(R Z6692 u55 55),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2362 48),Z7139,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3432,(R Z7628 u55 55),Z3432,Z3432⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5851,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1653 96),(R (R Z6835 u55 55) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2628,(R (R Z7350 u75 75) u89 89),Z2628,Z2628⟩,⟨Z3658,(R (R Z7765 u55 55) u61 61),Z3658,Z3658⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6134,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6935 u77 77) u89 89),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2978,(R (R (R Z7440 u55 55) u77 77) u89 89),Z2978,Z2978⟩,Z3880⟩,⟨⟨Z1194,(R Z6494 u89 89),Z1194,Z1194⟩,⟨Z2136,Z7034,Z2136,Z2136⟩,⟨(R Z3181 u61 61),(R Z7530 u61 61),(R Z3181 u61 61),(R Z3181 u61 61)⟩,Z5133⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5569,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1521 32),Z6728,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2409 48),Z7160,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3465,(R (R Z7701 u55 55) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z633,(R Z5968 u75 75),Z633,Z633⟩,⟨(R (R Z1760 u66 66) u97 97),Z6854,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R Z2676 u115 115),(R Z7368 u75 75),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3712,Z7785,Z3712,Z3712⟩⟩,⟨⟨Z996,(R Z6258 u75 75),Z996,Z996⟩,⟨(R u118 Z1966 118),Z6957,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z3005,(R Z7459 u77 77),Z3005,Z3005⟩,Z4778⟩,⟨⟨(R u96 Z1241 96),Z6559,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2200,(R Z7072 u77 77),Z2200,Z2200⟩,⟨Z3255,(R Z7550 u105 105),Z3255,Z3255⟩,Z5178⟩⟩⟩,⟨⟨⟨⟨Z141,Z5262,Z141,Z141⟩,⟨Z1362,(R Z6598 u61 61),Z1362,Z1362⟩,⟨(R u48 Z2255 48),Z7097,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3326,(R (R Z7587 u61 61) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z365,Z5704,Z365,Z365⟩,⟨(R u32 Z1581 32),(R Z6779 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7306 u61 61) u75 75) u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3555,(R (R Z7728 u55 55) u89 89),Z3555,Z3555⟩⟩,⟨⟨Z739,Z6022,Z739,Z739⟩,⟨Z1827,Z6881,Z1827,Z1827⟩,⟨Z2822,(R (R Z7396 u61 61) u75 75),Z2822,Z2822⟩,⟨Z3828,(R Z7815 u37 37),Z3828,Z3828⟩⟩,⟨⟨Z1040,(R Z6314 u77 77),Z1040,Z1040⟩,⟨Z2019,(R Z6993 u37 37),Z2019,Z2019⟩,⟨(R Z3050 u115 115),(R Z7486 u77 77),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5007⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5330,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1414 32),(R Z6643 u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2329,(R Z7126 u89 89),Z2329,Z2329⟩,⟨Z3390,(R Z7606 u37 37),Z3390,Z3390⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5776,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u32 Z1638 32),Z6804,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2508 113),(R (R Z7325 u75 75) u105 105),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,(R Z7746 u37 37),Z3633,Z3633⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6088 u55 55),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1857,(R Z6918 u75 75),Z1857,Z1857⟩,⟨(R u113 Z2924 113),(R (R Z7415 u37 37) u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3861⟩,⟨⟨(R u118 Z1139 118),(R Z6386 u55 55),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2061 112),(R Z7013 u37 37),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3132,(R (R Z7515 u89 89) u105 105),Z3132,Z3132⟩,Z5072⟩⟩,⟨⟨⟨Z263,Z5400,Z263,Z263⟩,⟨Z1466,(R Z6712 u61 61),Z1466,Z1466⟩,⟨(R u112 Z2376 112),(R Z7144 u61 61),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3437,(R Z7632 u61 61),Z3437,Z3437⟩⟩,⟨⟨(R Z586 u10 10),Z5870,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1657 96),Z6839,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2648,(R (R Z7354 u37 37) u75 75),Z2648,Z2648⟩,⟨Z3680,(R (R Z7769 u37 37) u105 105),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6160,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R Z6940 u77 77),Z1924,Z1924⟩,⟨Z2984,(R Z7444 u77 77),Z2984,Z2984⟩,Z3885⟩,⟨⟨(R Z1198 u85 85),(R (R Z6520 u55 55) u89 89),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2144,(R (R Z7057 u75 75) u89 89),Z2144,Z2144⟩,⟨(R u118 Z3192 118),Z7536,(R u118 Z3192 118),(R u118 Z3192 118)⟩,Z5140⟩⟩,⟨⟨⟨Z309,Z5603,Z309,Z309⟩,⟨(R u32 Z1532 32),Z6734,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2429 112),(R Z7168 u55 55),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3493,(R (R (R Z7705 u37 37) u89 89) u105 105),Z3493,Z3493⟩⟩,⟨⟨(R Z640 u9 9),Z5978,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1765,(R (R Z6859 u37 37) u55 55),Z1765,Z1765⟩,⟨(R u118 Z2771 118),(R (R (R Z7373 u37 37) u55 55) u75 75),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3756,(R (R Z7793 u55 55) u61 61),Z3756,Z3756⟩⟩,⟨⟨Z1016,(R (R Z6268 u75 75) u105 105),Z1016,Z1016⟩,⟨Z1972,(R Z6963 u37 37),Z1972,Z1972⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7464 u37 37) u55 55) u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4848⟩,⟨⟨Z1255,Z6564,Z1255,Z1255⟩,⟨Z2205,(R Z7076 u77 77),Z2205,Z2205⟩,⟨Z3264,Z7555,Z3264,Z3264⟩,Z5186⟩⟩⟩,⟨⟨⟨⟨Z158,Z5266,Z158,Z158⟩,⟨Z1373,(R (R Z6616 u37 37) u55 55),Z1373,Z1373⟩,⟨(R u112 Z2269 112),Z7101,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3333,Z7591,Z3333,Z3333⟩⟩,⟨⟨Z377,Z5720,Z377,Z377⟩,⟨(R u96 Z1603 96),(R (R Z6785 u37 37) u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),(R Z7311 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3564,(R (R Z7732 u61 61) u89 89),Z3564,Z3564⟩⟩,⟨⟨Z748,(R Z6042 u77 77),Z748,Z748⟩,⟨Z1834,Z6887,Z1834,Z1834⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7401 u77 77),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3832,(R Z7820 u105 105),Z3832,Z3832⟩⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),(R (R Z6322 u77 77) u105 105),(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨Z2024,Z6998,Z2024,Z2024⟩,⟨Z3055,Z7491,Z3055,Z3055⟩,Z5058⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5362,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1430 32),(R (R Z6652 u61 61) u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z7130 u105 105),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3395,(R (R Z7611 u37 37) u61 61),Z3395,Z3395⟩⟩,⟨⟨(R u74 Z498 74),Z5813,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1644 96),(R Z6811 u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2551 113),(R Z7330 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3641,(R Z7751 u105 105),Z3641,Z3641⟩⟩,⟨⟨Z900,(R Z6098 u61 61),Z900,Z900⟩,⟨Z1864,(R (R Z6924 u37 37) u75 75),Z1864,Z1864⟩,⟨Z2958,(R Z7420 u77 77),Z2958,Z2958⟩,Z3868⟩,⟨⟨Z1148,(R Z6400 u61 61),Z1148,Z1148⟩,⟨(R u112 Z2071 112),(R (R Z7018 u55 55) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3152 u117 117),(R Z7520 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z5097⟩⟩,⟨⟨⟨Z270,Z5416,Z270,Z270⟩,⟨(R u21 Z1480 21),Z6718,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2386 112),(R Z7150 u37 37),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3446,(R Z7691 u89 89),Z3446,Z3446⟩⟩,⟨⟨(R u74 Z606 74),Z5930,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1730,(R Z6844 u55 55),Z1730,Z1730⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7359 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3699,(R Z7774 u37 37),Z3699,Z3699⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6240 u75 75),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1951,(R (R Z6945 u61 61) u77 77),Z1951,Z1951⟩,⟨Z2991,(R (R Z7449 u55 55) u77 77),Z2991,Z2991⟩,Z4745⟩,⟨⟨(R u32 Z1212 32),(R Z6537 u37 37),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2176,(R (R Z7061 u75 75) u105 105),Z2176,Z2176⟩,⟨Z3211,(R Z7540 u37 37),Z3211,Z3211⟩,Z5145⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5657,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1546 96),(R Z6747 u61 61),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2433 112),(R Z7172 u61 61),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3500,(R (R Z7710 u37 37) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z679,Z5990,Z679,Z679⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6863 u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u118 Z2775 118),(R (R Z7377 u75 75) u105 105),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3761,(R (R Z7797 u37 37) u105 105),Z3761,Z3761⟩⟩,⟨⟨Z1021,(R Z6282 u75 75),Z1021,Z1021⟩,⟨(R Z1999 u37 37),Z6969,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z3026,(R (R Z7468 u77 77) u105 105),Z3026,Z3026⟩,Z4889⟩,⟨⟨Z1307,(R Z6568 u61 61),Z1307,Z1307⟩,⟨Z2232,Z7082,Z2232,Z2232⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7563 u55 55) u61 61),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z5249,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u74 Z1347 74),Z6578,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2240 u75 75),(R Z7088 u105 105),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3317,(R Z7579 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5687,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1560 96),(R Z6770 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2456 48),(R (R Z7298 u75 75) u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3512,(R (R Z7716 u89 89) u105 105),Z3512,Z3512⟩⟩,⟨⟨(R u74 Z715 74),(R Z6004 u105 105),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6870 u55 55),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u118 Z2780 118),(R Z7385 u75 75),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3794,(R (R Z7804 u37 37) u55 55),Z3794,Z3794⟩⟩,⟨⟨Z1028,(R Z6294 u77 77),Z1028,Z1028⟩,⟨Z2007,(R (R Z6985 u89 89) u105 105),Z2007,Z2007⟩,⟨Z3035,(R (R Z7475 u55 55) u77 77),Z3035,Z3035⟩,Z4915⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5293,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1381,(R (R Z6626 u37 37) u61 61),Z1381,Z1381⟩,⟨(R u112 Z2285 112),(R Z7118 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3351,(R Z7597 u37 37),Z3351,Z3351⟩⟩,⟨⟨Z400,Z5745,Z400,Z400⟩,⟨(R u96 Z1608 96),(R Z6795 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),(R Z7317 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3615,Z7738,Z3615,Z3615⟩⟩,⟨⟨Z777,Z6062,Z777,Z777⟩,⟨Z1845,(R Z6894 u105 105),Z1845,Z1845⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R Z7407 u55 55) u77 77),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,⟨Z3852,(R Z7830 u105 105),Z3852,Z3852⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R (R Z6346 u61 61) u77 77),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2039 48),Z7003,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3078,(R Z7497 u55 55),Z3078,Z3078⟩,Z5064⟩⟩,⟨⟨⟨Z247,Z5378,Z247,Z247⟩,⟨(R u96 Z1445 96),(R Z6669 u61 61),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2359 48),(R Z7136 u61 61),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3427,Z7621,Z3427,Z3427⟩⟩,⟨⟨Z519,Z5840,Z519,Z519⟩,⟨(R u96 Z1650 96),(R (R Z6831 u37 37) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2556 113),(R (R (R Z7346 u75 75) u89 89) u105 105),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3649,(R Z7758 u61 61),Z3649,Z3649⟩⟩,⟨⟨Z920,Z6114,Z920,Z920⟩,⟨Z1869,(R (R Z6931 u61 61) u75 75),Z1869,Z1869⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7436 u37 37) u77 77) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3877⟩,⟨⟨Z1191,(R Z6422 u105 105),Z1191,Z1191⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7025,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3158,Z7525,Z3158,Z3158⟩,Z5122⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5537,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z6724 u105 105),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2404 48),(R Z7156 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3455,(R (R Z7697 u37 37) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z627,Z5956,Z627,Z627⟩,⟨Z1749,(R Z6849 u105 105),Z1749,Z1749⟩,⟨Z2673,(R Z7364 u75 75),Z2673,Z2673⟩,⟨Z3707,(R Z7780 u105 105),Z3707,Z3707⟩⟩,⟨⟨Z992,(R Z6254 u75 75),Z992,Z992⟩,⟨Z1959,(R Z6951 u37 37),Z1959,Z1959⟩,⟨Z2997,(R (R Z7454 u77 77) u105 105),Z2997,Z2997⟩,Z4773⟩,⟨⟨(R u96 Z1232 96),Z6548,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2183 u105 105),(R (R Z7067 u61 61) u75 75),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3252,(R Z7546 u105 105),Z3252,Z3252⟩,Z5164⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5259,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u74 Z1353 74),Z6592,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2249 48),Z7093,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3321,(R (R Z7584 u55 55) u89 89),Z3321,Z3321⟩⟩,⟨⟨Z353,Z5696,Z353,Z353⟩,⟨(R u32 Z1578 32),(R (R Z6775 u55 55) u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2462 48),(R (R (R Z7303 u55 55) u75 75) u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3525,(R Z7721 u89 89),Z3525,Z3525⟩⟩,⟨⟨Z736,(R Z6016 u55 55),Z736,Z736⟩,⟨Z1822,(R Z6878 u55 55),Z1822,Z1822⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z7393 u55 55) u75 75),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3823,(R (R Z7812 u37 37) u55 55),Z3823,Z3823⟩⟩,⟨⟨Z1035,(R (R Z6307 u77 77) u89 89),Z1035,Z1035⟩,⟨Z2016,(R Z6990 u89 89),Z2016,Z2016⟩,⟨(R Z3046 u115 115),(R (R Z7483 u55 55) u77 77),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4931⟩⟩,⟨⟨⟨Z187,Z5305,Z187,Z187⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6632 u105 105),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2308,(R Z7122 u89 89),Z2308,Z2308⟩,⟨Z3384,Z7603,Z3384,Z3384⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5765,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u32 Z1632 32),(R Z6799 u105 105),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2484 112),(R Z7322 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3619,(R Z7742 u37 37),Z3619,Z3619⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6076 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1853,Z6899,Z1853,Z1853⟩,⟨(R u118 Z2869 118),(R (R Z7412 u77 77) u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3857,(R Z7849 u55 55),Z3857,Z3857⟩⟩,⟨⟨(R u21 Z1101 21),(R Z6370 u37 37),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2048 48),(R (R Z7009 u37 37) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3101,(R Z7512 u89 89),Z3101,Z3101⟩,Z5069⟩⟩,⟨⟨⟨Z260,Z5389,Z260,Z260⟩,⟨(R u96 Z1456 96),(R Z6696 u55 55),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2363 48),(R Z7141 u55 55),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,(R (R Z7629 u55 55) u61 61),Z3433,Z3433⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5857,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1654 96),(R Z6836 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2645,(R (R Z7351 u75 75) u89 89),Z2645,Z2645⟩,⟨Z3672,Z7766,Z3672,Z3672⟩⟩,⟨⟨Z936,(R Z6142 u105 105),Z936,Z936⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6936 u77 77),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2979,(R (R Z7441 u77 77) u89 89),Z2979,Z2979⟩,Z3881⟩,⟨⟨(R Z1195 u85 85),(R Z6498 u89 89),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2138,(R Z7035 u61 61),Z2138,Z2138⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7531 u37 37),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩,Z5137⟩⟩,⟨⟨⟨Z300,Z5581,Z300,Z300⟩,⟨(R u32 Z1522 32),Z6729,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2410 48),Z7161,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3467,(R Z7702 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z634,(R Z5970 u77 77),Z634,Z634⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6855 u61 61),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R Z2677 u115 115),(R (R Z7369 u61 61) u75 75),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3713,(R Z7786 u61 61),Z3713,Z3713⟩⟩,⟨⟨Z999,(R Z6260 u75 75),Z999,Z999⟩,⟨(R u118 Z1967 118),(R Z6958 u61 61),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z3006,(R (R Z7460 u61 61) u77 77),Z3006,Z3006⟩,Z4779⟩,⟨⟨(R u96 Z1242 96),Z6560,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2201,(R Z7073 u77 77),Z2201,Z2201⟩,⟨Z3260,(R (R Z7551 u61 61) u105 105),Z3260,Z3260⟩,Z5183⟩⟩⟩,⟨⟨⟨⟨Z152,Z5263,Z152,Z152⟩,⟨Z1363,(R Z6600 u61 61),Z1363,Z1363⟩,⟨(R u48 Z2259 48),Z7098,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3327,Z7588,Z3327,Z3327⟩⟩,⟨⟨Z366,Z5706,Z366,Z366⟩,⟨(R u32 Z1582 32),(R Z6780 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2472 112),(R Z7307 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3559,(R (R (R Z7729 u55 55) u61 61) u89 89),Z3559,Z3559⟩⟩,⟨⟨Z740,(R Z6026 u61 61),Z740,Z740⟩,⟨Z1828,(R Z6882 u61 61),Z1828,Z1828⟩,⟨Z2823,(R (R Z7397 u61 61) u75 75),Z2823,Z2823⟩,⟨Z3829,(R (R Z7816 u37 37) u61 61),Z3829,Z3829⟩⟩,⟨⟨Z1041,(R (R Z6317 u37 37) u77 77),Z1041,Z1041⟩,⟨Z2020,(R Z6994 u105 105),Z2020,Z2020⟩,⟨(R Z3051 u115 115),(R (R Z7487 u61 61) u77 77),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5028⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5336,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),(R Z6646 u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2335,(R (R Z7127 u61 61) u89 89),Z2335,Z2335⟩,⟨Z3392,(R (R Z7608 u37 37) u55 55),Z3392,Z3392⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5785,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u32 Z1639 32),(R Z6807 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z7326 u75 75),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3635,(R (R Z7747 u37 37) u61 61),Z3635,Z3635⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6090,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1858,(R Z6919 u75 75),Z1858,Z1858⟩,⟨(R u113 Z2930 113),(R (R Z7416 u77 77) u105 105),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3863⟩,⟨⟨(R u118 Z1140 118),(R Z6388 u55 55),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2064 112),(R Z7014 u37 37),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3137,(R Z7516 u89 89),Z3137,Z3137⟩,Z5077⟩⟩,⟨⟨⟨Z265,Z5404,Z265,Z265⟩,⟨(R u21 Z1471 21),(R Z6715 u75 75),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2377 112),(R (R Z7145 u37 37) u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3439,(R Z7688 u89 89),Z3439,Z3439⟩⟩,⟨⟨(R Z588 u10 10),Z5871,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1658 96),(R Z6840 u37 37),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7355 u75 75) u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3683,(R Z7770 u37 37),Z3683,Z3683⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6162,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1937,(R (R Z6942 u55 55) u77 77),Z1937,Z1937⟩,⟨Z2985,(R (R Z7445 u37 37) u77 77),Z2985,Z2985⟩,Z3886⟩,⟨⟨(R Z1200 u85 85),(R (R Z6532 u61 61) u89 89),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2158 u10 10),(R Z7058 u75 75),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u118 Z3193 118),Z7537,(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z5141⟩⟩,⟨⟨⟨Z310,Z5624,Z310,Z310⟩,⟨(R u32 Z1533 32),(R Z6737 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2430 112),(R (R Z7169 u55 55) u61 61),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3495,(R (R Z7706 u37 37) u89 89),Z3495,Z3495⟩⟩,⟨⟨(R Z643 u9 9),Z5980,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6860 u37 37),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u118 Z2772 118),(R (R Z7374 u37 37) u75 75),(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3758,Z7794,Z3758,Z3758⟩⟩,⟨⟨Z1017,(R Z6270 u75 75),Z1017,Z1017⟩,⟨Z1977,(R Z6964 u105 105),Z1977,Z1977⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7465 u37 37) u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4854⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6565 u61 61),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2208,(R (R Z7078 u55 55) u77 77),Z2208,Z2208⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7556 u61 61),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5189⟩⟩⟩,⟨⟨⟨⟨Z159,Z5267,Z159,Z159⟩,⟨Z1374,(R Z6617 u37 37),Z1374,Z1374⟩,⟨(R u112 Z2273 112),(R Z7103 u55 55),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3335,(R Z7593 u55 55),Z3335,Z3335⟩⟩,⟨⟨Z378,Z5727,Z378,Z378⟩,⟨(R u96 Z1604 96),(R (R Z6786 u77 77) u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),(R (R Z7312 u37 37) u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3572,(R Z7733 u37 37),Z3572,Z3572⟩⟩,⟨⟨Z749,Z6046,Z749,Z749⟩,⟨Z1837,(R Z6890 u89 89),Z1837,Z1837⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7402 u77 77),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3842,(R (R Z7822 u61 61) u105 105),Z3842,Z3842⟩⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),(R (R Z6324 u77 77) u105 105),(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨Z2025,Z6999,Z2025,Z2025⟩,⟨Z3056,Z7492,Z3056,Z3056⟩,Z5060⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5368,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1431 32),(R Z6660 u55 55),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2349 48),Z7131,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,(R Z7612 u105 105),Z3397,Z3397⟩⟩,⟨⟨(R u74 Z501 74),Z5815,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1645 96),(R Z6814 u55 55),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2552 113),(R (R Z7331 u61 61) u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3642,(R Z7752 u105 105),Z3642,Z3642⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6100 u61 61),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1865,(R (R Z6925 u75 75) u105 105),Z1865,Z1865⟩,⟨Z2959,(R Z7421 u77 77),Z2959,Z2959⟩,Z3873⟩,⟨⟨(R u21 Z1160 21),Z6409,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2073 112),(R Z7019 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3153 u117 117),(R (R Z7521 u61 61) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z5100⟩⟩,⟨⟨⟨Z272,Z5448,Z272,Z272⟩,⟨(R u21 Z1483 21),(R Z6720 u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2388 112),(R (R Z7151 u37 37) u61 61),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3447,(R (R Z7693 u55 55) u89 89),Z3447,Z3447⟩⟩,⟨⟨(R Z616 u75 75),Z5942,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6845,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2669,(R Z7360 u75 75),Z2669,Z2669⟩,⟨Z3701,(R (R Z7775 u37 37) u61 61),Z3701,Z3701⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6242 u75 75),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1954,Z6946,Z1954,Z1954⟩,⟨Z2993,(R Z7450 u77 77),Z2993,Z2993⟩,Z4751⟩,⟨⟨(R u32 Z1215 32),(R Z6538 u37 37),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u74 Z2177 74),(R Z7062 u75 75),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3235 u55 55) u61 61),(R (R Z7542 u37 37) u55 55),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩,Z5146⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5658,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1549 96),(R (R Z6764 u75 75) u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2434 112),(R (R Z7293 u75 75) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3501,(R (R (R Z7711 u37 37) u61 61) u89 89),Z3501,Z3501⟩⟩,⟨⟨Z680,Z5992,Z680,Z680⟩,⟨Z1796,(R (R Z6865 u55 55) u105 105),Z1796,Z1796⟩,⟨(R u118 Z2776 118),(R (R (R Z7379 u55 55) u75 75) u105 105),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3762,(R (R (R Z7799 u37 37) u55 55) u105 105),Z3762,Z3762⟩⟩,⟨⟨Z1022,(R Z6284 u75 75),Z1022,Z1022⟩,⟨(R (R Z2001 u37 37) u55 55),(R Z6970 u61 61),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z3028,(R (R (R Z7470 u55 55) u77 77) u105 105),Z3028,Z3028⟩,Z4900⟩,⟨⟨Z1309,(R Z6573 u105 105),Z1309,Z1309⟩,⟨(R Z2236 u105 105),(R Z7084 u89 89),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7564,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5217⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5252,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1348,Z6580,Z1348,Z1348⟩,⟨(R (R Z2241 u75 75) u105 105),Z7089,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3318,(R (R Z7580 u37 37) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5690,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1573 32),(R (R Z6771 u37 37) u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2457 48),(R (R (R Z7299 u37 37) u75 75) u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3519,(R (R (R Z7717 u61 61) u89 89) u105 105),Z3519,Z3519⟩⟩,⟨⟨(R Z721 u77 77),Z6006,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1818,Z6871,Z1818,Z1818⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7386 u75 75),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3797,(R Z7805 u37 37),Z3797,Z3797⟩⟩,⟨⟨Z1029,(R Z6297 u77 77),Z1029,Z1029⟩,⟨Z2009,(R Z6986 u89 89),Z2009,Z2009⟩,⟨Z3037,(R Z7476 u77 77),Z3037,Z3037⟩,Z4916⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5298,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1404,(R (R Z6627 u37 37) u61 61),Z1404,Z1404⟩,⟨(R u112 Z2287 112),(R Z7119 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,(R Z7598 u105 105),Z3352,Z3352⟩⟩,⟨⟨Z403,Z5746,Z403,Z403⟩,⟨Z1624,Z6796,Z1624,Z1624⟩,⟨(R u112 Z2481 112),(R Z7318 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,Z7739,Z3616,Z3616⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6066,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1846,Z6895,Z1846,Z1846⟩,⟨(R Z2865 u55 55),(R Z7408 u77 77),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3854,(R (R Z7831 u61 61) u105 105),Z3854,Z3854⟩⟩,⟨⟨Z1095,Z6352,Z1095,Z1095⟩,⟨(R u48 Z2044 48),(R Z7005 u55 55),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3080,Z7498,Z3080,Z3080⟩,Z5065⟩⟩,⟨⟨⟨Z249,Z5379,Z249,Z249⟩,⟨(R u96 Z1446 96),(R Z6671 u61 61),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2360 48),(R Z7137 u37 37),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3428,(R Z7622 u61 61),Z3428,Z3428⟩⟩,⟨⟨Z522,Z5847,Z522,Z522⟩,⟨(R u96 Z1651 96),(R (R Z6832 u89 89) u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2557 113),(R (R Z7347 u75 75) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3651,(R Z7763 u55 55),Z3651,Z3651⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6118,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1870,(R Z6932 u77 77),Z1870,Z1870⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7437 u77 77) u89 89) u105 105),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3878⟩,⟨⟨Z1192,Z6428,Z1192,Z1192⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7026 u61 61),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3179 u54 54) u61 61),(R Z7527 u55 55),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩,Z5127⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5547,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6725,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2405 48),(R (R Z7157 u61 61) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3456,(R (R Z7698 u89 89) u105 105),Z3456,Z3456⟩⟩,⟨⟨Z628,Z5958,Z628,Z628⟩,⟨Z1752,(R Z6852 u55 55),Z1752,Z1752⟩,⟨Z2674,(R (R Z7366 u55 55) u75 75),Z2674,Z2674⟩,⟨Z3708,(R (R Z7781 u61 61) u105 105),Z3708,Z3708⟩⟩,⟨⟨Z993,(R Z6255 u75 75),Z993,Z993⟩,⟨(R u118 Z1960 118),(R Z6952 u105 105),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2998,(R Z7455 u77 77),Z2998,Z2998⟩,Z4774⟩,⟨⟨(R u96 Z1236 96),(R Z6556 u55 55),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2189,(R Z7069 u77 77),Z2189,Z2189⟩,⟨Z3253,(R (R Z7548 u55 55) u105 105),Z3253,Z3253⟩,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5260,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1355 u89 89),Z6594,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2253 48),(R Z7094 u61 61),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3323,(R Z7585 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z354,Z5697,Z354,Z354⟩,⟨(R u32 Z1579 32),(R Z6776 u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2466 48),(R (R Z7304 u75 75) u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3540,(R (R Z7722 u61 61) u89 89),Z3540,Z3540⟩⟩,⟨⟨Z737,Z6018,Z737,Z737⟩,⟨Z1824,(R Z6879 u55 55),Z1824,Z1824⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R (R Z7394 u55 55) u61 61) u75 75),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,⟨Z3826,(R (R Z7813 u37 37) u55 55),Z3826,Z3826⟩⟩,⟨⟨Z1036,(R (R Z6308 u77 77) u89 89),Z1036,Z1036⟩,⟨Z2017,(R (R Z6991 u61 61) u89 89),Z2017,Z2017⟩,⟨(R Z3047 u115 115),(R (R Z7484 u55 55) u77 77),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4932⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5306,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R Z6640 u55 55) u105 105),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R (R Z2316 u37 37) u61 61),(R (R Z7124 u55 55) u89 89),(R (R Z2316 u37 37) u61 61),(R (R Z2316 u37 37) u61 61)⟩,⟨Z3385,(R Z7604 u61 61),Z3385,Z3385⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5768,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u32 Z1633 32),Z6800,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2485 112),(R Z7323 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3620,(R (R Z7744 u37 37) u55 55),Z3620,Z3620⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6078,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1854,(R Z6900 u61 61),Z1854,Z1854⟩,⟨Z2891,(R Z7413 u77 77),Z2891,Z2891⟩,⟨Z3859,(R (R Z7850 u55 55) u61 61),Z3859,Z3859⟩⟩,⟨⟨(R u118 Z1134 118),(R Z6374 u105 105),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2050 48),(R Z7010 u37 37),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3103,(R Z7513 u89 89),Z3103,Z3103⟩,Z5070⟩⟩,⟨⟨⟨Z261,Z5393,Z261,Z261⟩,⟨(R u96 Z1457 96),(R (R Z6700 u55 55) u61 61),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2364 48),Z7142,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,Z7630,Z3434,Z3434⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5859,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1655 96),(R Z6837 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2646,(R (R (R Z7352 u61 61) u75 75) u89 89),Z2646,Z2646⟩,⟨Z3675,(R Z7767 u61 61),Z3675,Z3675⟩⟩,⟨⟨Z941,Z6146,Z941,Z941⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6937 u77 77),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2982,(R (R Z7442 u77 77) u89 89),Z2982,Z2982⟩,Z3882⟩,⟨⟨(R Z1196 u85 85),(R (R Z6506 u89 89) u105 105),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2139,(R Z7036 u61 61),Z2139,Z2139⟩,⟨(R Z3184 u54 54),(R Z7532 u105 105),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z5138⟩⟩,⟨⟨⟨Z302,Z5583,Z302,Z302⟩,⟨(R u32 Z1523 32),(R Z6730 u61 61),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2411 48),(R Z7162 u61 61),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3488,(R Z7703 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z638,Z5974,Z638,Z638⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6856 u37 37) u105 105),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R Z2678 u115 115),(R (R (R Z7370 u37 37) u75 75) u105 105),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3733,(R Z7791 u55 55),Z3733,Z3733⟩⟩,⟨⟨Z1005,(R (R Z6262 u37 37) u75 75),Z1005,Z1005⟩,⟨(R u118 Z1969 118),(R Z6960 u89 89),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3009,(R (R (R Z7461 u37 37) u77 77) u105 105),Z3009,Z3009⟩,Z4789⟩,⟨⟨(R u96 Z1244 96),Z6561,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2203,(R (R Z7074 u37 37) u77 77),Z2203,Z2203⟩,⟨Z3261,(R Z7553 u55 55),Z3261,Z3261⟩,Z5184⟩⟩⟩,⟨⟨⟨⟨Z154,Z5264,Z154,Z154⟩,⟨Z1371,(R (R Z6602 u37 37) u105 105),Z1371,Z1371⟩,⟨(R u48 Z2260 48),(R Z7099 u37 37),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3328,(R Z7589 u37 37),Z3328,Z3328⟩⟩,⟨⟨Z372,Z5707,Z372,Z372⟩,⟨(R u96 Z1599 96),(R (R Z6782 u77 77) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),(R (R Z7309 u75 75) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3560,(R Z7730 u89 89),Z3560,Z3560⟩⟩,⟨⟨Z742,Z6030,Z742,Z742⟩,⟨Z1831,(R Z6883 u61 61),Z1831,Z1831⟩,⟨Z2833,(R Z7398 u77 77),Z2833,Z2833⟩,⟨Z3830,(R (R Z7817 u37 37) u61 61),Z3830,Z3830⟩⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),(R (R Z6318 u37 37) u77 77),(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z2022,Z6995,Z2022,Z2022⟩,⟨Z3052,(R (R Z7488 u61 61) u77 77),Z3052,Z3052⟩,Z5053⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5337,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1425 32),(R Z6648 u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2342 u105 105),Z7128,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3393,(R Z7609 u37 37),Z3393,Z3393⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5787,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u32 Z1642 32),Z6808,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z7328 u55 55) u75 75),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3637,(R Z7748 u105 105),Z3637,Z3637⟩⟩,⟨⟨Z883,Z6092,Z883,Z883⟩,⟨Z1859,(R (R Z6921 u75 75) u89 89),Z1859,Z1859⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7417 u77 77),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,Z3864⟩,⟨⟨(R u118 Z1141 118),Z6390,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2065 112),(R (R Z7015 u37 37) u61 61),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3138,(R (R Z7518 u55 55) u89 89),Z3138,Z3138⟩,Z5083⟩⟩,⟨⟨⟨Z268,Z5405,Z268,Z268⟩,⟨(R u21 Z1474 21),(R Z6716 u77 77),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2378 112),(R Z7146 u37 37),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3443,(R (R Z7689 u37 37) u89 89),Z3443,Z3443⟩⟩,⟨⟨Z590,Z5879,Z590,Z590⟩,⟨Z1712,(R Z6841 u105 105),Z1712,Z1712⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7356 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3684,(R (R Z7772 u37 37) u55 55),Z3684,Z3684⟩⟩,⟨⟨Z967,(R (R Z6234 u75 75) u77 77),Z967,Z967⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z6943 u77 77),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2988,(R (R Z7446 u77 77) u105 105),Z2988,Z2988⟩,Z4734⟩,⟨⟨(R u32 Z1203 32),Z6534,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2159 u10 10),(R Z7059 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u118 Z3202 118),(R Z7538 u61 61),(R u118 Z3202 118),(R u118 Z3202 118)⟩,Z5143⟩⟩,⟨⟨⟨Z315,Z5640,Z315,Z315⟩,⟨(R u32 Z1534 32),Z6738,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2431 112),Z7170,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3496,(R (R (R Z7708 u37 37) u55 55) u89 89),Z3496,Z3496⟩⟩,⟨⟨(R Z644 u9 9),(R Z5986 u89 89),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6861 u37 37),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u118 Z2773 118),(R (R Z7375 u37 37) u75 75),(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3759,(R Z7795 u61 61),Z3759,Z3759⟩⟩,⟨⟨Z1018,(R (R Z6278 u55 55) u75 75),Z1018,Z1018⟩,⟨Z1984,(R Z6967 u55 55),Z1984,Z1984⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7466 u37 37) u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4863⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6566 u61 61),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2209,(R Z7079 u77 77),Z2209,Z2209⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7561 u55 55),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5197⟩⟩⟩,⟨⟨⟨⟨Z160,Z5272,Z160,Z160⟩,⟨Z1375,(R Z6619 u37 37),Z1375,Z1375⟩,⟨(R u112 Z2274 112),Z7104,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3337,Z7594,Z3337,Z3337⟩⟩,⟨⟨Z379,Z5733,Z379,Z379⟩,⟨(R u96 Z1605 96),(R Z6790 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),(R (R Z7313 u75 75) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3591,(R Z7734 u105 105),Z3591,Z3591⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z6048,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1838,Z6891,Z1838,Z1838⟩,⟨(R Z2837 u117 117),(R (R Z7403 u37 37) u77 77),(R Z2837 u117 117),(R Z2837 u117 117)⟩,⟨Z3847,(R (R Z7827 u55 55) u105 105),Z3847,Z3847⟩⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),(R (R Z6334 u55 55) u77 77),(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z2028,(R Z7000 u61 61),Z2028,Z2028⟩,⟨Z3061,(R Z7493 u37 37),Z3061,Z3061⟩,Z5061⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5373,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1432 32),Z6662,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2350 48),(R Z7133 u55 55),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3399,(R (R Z7614 u55 55) u105 105),Z3399,Z3399⟩⟩,⟨⟨(R u74 Z504 74),Z5816,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1646 96),Z6816,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7343 u75 75) u89 89),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3644,(R (R Z7753 u61 61) u105 105),Z3644,Z3644⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6106 u75 75),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1866,(R Z6926 u75 75),Z1866,Z1866⟩,⟨Z2962,(R (R Z7422 u61 61) u77 77),Z2962,Z2962⟩,Z3874⟩,⟨⟨(R Z1173 u55 55),Z6410,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2074 112),(R Z7020 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3155 u117 117),Z7522,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5104⟩⟩,⟨⟨⟨Z289,Z5459,Z289,Z289⟩,⟨(R Z1489 u61 61),Z6721,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2389 112),(R Z7152 u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,(R Z7694 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z620,Z5943,Z620,Z620⟩,⟨(R (R Z1735 u33 33) u50 50),Z6846,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2670,(R (R Z7361 u61 61) u75 75),Z2670,Z2670⟩,⟨Z3703,(R Z7776 u105 105),Z3703,Z3703⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6244 u75 75),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1955,(R Z6948 u89 89),Z1955,Z1955⟩,⟨Z2994,(R Z7451 u77 77),Z2994,Z2994⟩,Z4756⟩,⟨⟨(R u32 Z1218 32),(R Z6539 u37 37),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2179,(R (R Z7064 u55 55) u75 75),Z2179,Z2179⟩,⟨(R Z3236 u55 55),(R Z7543 u37 37),(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z5147⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5666,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1556 96),(R Z6765 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2435 112),(R (R Z7294 u75 75) u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3503,(R (R Z7712 u89 89) u105 105),Z3503,Z3503⟩⟩,⟨⟨(R Z694 u10 10),Z5994,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6866 u105 105),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u118 Z2777 118),(R (R Z7380 u75 75) u105 105),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3763,(R (R Z7800 u37 37) u105 105),Z3763,Z3763⟩⟩,⟨⟨Z1023,(R Z6286 u75 75),Z1023,Z1023⟩,⟨(R Z2002 u55 55),(R Z6982 u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3029,(R (R Z7471 u77 77) u105 105),Z3029,Z3029⟩,Z4904⟩,⟨⟨Z1316,(R Z6574 u105 105),Z1316,Z1316⟩,⟨(R (R Z2237 u75 75) u105 105),Z7085,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7565 u61 61),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5253,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u74 Z1350 74),(R Z6586 u55 55),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2243 48),(R Z7091 u55 55),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3319,(R (R Z7581 u89 89) u105 105),Z3319,Z3319⟩⟩,⟨⟨(R Z351 u67 67),Z5692,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1575 32),(R (R Z6772 u75 75) u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2458 48),(R (R (R Z7300 u75 75) u77 77) u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3521,(R (R Z7719 u55 55) u89 89),Z3521,Z3521⟩⟩,⟨⟨Z724,Z6008,Z724,Z724⟩,⟨Z1820,Z6872,Z1820,Z1820⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z7387 u61 61) u75 75),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3799,(R Z7806 u37 37),Z3799,Z3799⟩⟩,⟨⟨Z1030,(R Z6299 u77 77),Z1030,Z1030⟩,⟨Z2014,(R (R Z6988 u55 55) u89 89),Z2014,Z2014⟩,⟨Z3041,(R Z7477 u77 77),Z3041,Z3041⟩,Z4926⟩⟩,⟨⟨⟨Z185,Z5303,Z185,Z185⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R Z6628 u37 37) u61 61),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2295,(R (R Z7120 u37 37) u89 89),Z2295,Z2295⟩,⟨Z3372,(R Z7601 u55 55),Z3372,Z3372⟩⟩,⟨⟨Z404,Z5760,Z404,Z404⟩,⟨(R u32 Z1628 32),Z6797,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2482 112),(R (R Z7319 u61 61) u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3617,(R Z7740 u61 61),Z3617,Z3617⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6070 u37 37),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1847,(R Z6897 u55 55),Z1847,Z1847⟩,⟨(R Z2866 u54 54),(R Z7409 u77 77),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3855,(R Z7837 u55 55),Z3855,Z3855⟩⟩,⟨⟨(R u21 Z1096 21),Z6362,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u48 Z2045 48),Z7007,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3099,Z7499,Z3099,Z3099⟩,Z5067⟩⟩,⟨⟨⟨Z250,Z5380,Z250,Z250⟩,⟨(R u96 Z1450 96),(R Z6672 u61 61),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2361 48),(R Z7138 u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3430,(R Z7627 u55 55),Z3430,Z3430⟩⟩,⟨⟨Z531,Z5849,Z531,Z531⟩,⟨(R u96 Z1652 96),(R Z6833 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2558 113),(R (R (R Z7349 u55 55) u75 75) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3653,(R Z7764 u55 55),Z3653,Z3653⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6130,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1899,(R Z6933 u77 77),Z1899,Z1899⟩,⟨Z2973,(R (R Z7438 u77 77) u89 89),Z2973,Z2973⟩,Z3879⟩,⟨⟨Z1193,(R Z6436 u55 55),Z1193,Z1193⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7033 u55 55) u61 61),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3180 u54 54) u61 61),Z7529,(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩,Z5132⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5548,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1520 32),(R Z6727 u55 55),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2407 48),(R Z7159 u55 55),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3464,(R Z7699 u89 89),Z3464,Z3464⟩⟩,⟨⟨Z632,(R Z5966 u75 75),Z632,Z632⟩,⟨(R Z1759 u97 97),Z6853,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R Z2675 u115 115),(R Z7367 u75 75),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3710,Z7784,Z3710,Z3710⟩⟩,⟨⟨Z995,(R Z6256 u75 75),Z995,Z995⟩,⟨(R u118 Z1962 118),(R Z6955 u55 55),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2999,(R Z7458 u77 77),Z2999,Z2999⟩,Z4775⟩,⟨⟨(R u96 Z1238 96),Z6557,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2191,(R (R Z7071 u77 77) u89 89),Z2191,Z2191⟩,⟨Z3254,(R Z7549 u105 105),Z3254,Z3254⟩,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5261,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1360,Z6596,Z1360,Z1360⟩,⟨(R u48 Z2254 48),(R Z7096 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3325,(R Z7586 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z359,Z5701,Z359,Z359⟩,⟨(R u32 Z1580 32),(R Z6777 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2468 48),(R (R Z7305 u75 75) u77 77),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3553,(R (R Z7727 u55 55) u89 89),Z3553,Z3553⟩⟩,⟨⟨Z738,Z6020,Z738,Z738⟩,⟨Z1826,(R (R Z6880 u55 55) u61 61),Z1826,Z1826⟩,⟨Z2821,(R Z7395 u75 75),Z2821,Z2821⟩,⟨Z3827,(R (R (R Z7814 u37 37) u55 55) u61 61),Z3827,Z3827⟩⟩,⟨⟨Z1037,(R Z6310 u77 77),Z1037,Z1037⟩,⟨Z2018,Z6992,Z2018,Z2018⟩,⟨(R Z3049 u115 115),(R (R (R Z7485 u55 55) u61 61) u77 77),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5001⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5309,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z6641 u105 105),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z7125 u89 89),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3388,(R (R Z7605 u37 37) u105 105),Z3388,Z3388⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5775,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u32 Z1636 32),(R Z6802 u55 55),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2487 112),(R (R Z7324 u37 37) u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3632,(R Z7745 u37 37),Z3632,Z3632⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6086 u55 55),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1856,(R (R Z6917 u75 75) u77 77),Z1856,Z1856⟩,⟨(R u113 Z2921 113),(R Z7414 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3860,(R (R Z7851 u55 55) u61 61),Z3860,Z3860⟩⟩,⟨⟨(R u118 Z1137 118),Z6380,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2058 112),(R (R Z7012 u37 37) u55 55),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3104,(R (R Z7514 u37 37) u89 89),Z3104,Z3104⟩,Z5071⟩⟩,⟨⟨⟨Z262,Z5394,Z262,Z262⟩,⟨(R u96 Z1458 96),(R Z6708 u61 61),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2375 112),Z7143,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3436,(R Z7631 u61 61),Z3436,Z3436⟩⟩,⟨⟨Z565,Z5865,Z565,Z565⟩,⟨(R u96 Z1656 96),(R (R Z6838 u61 61) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2647,(R Z7353 u75 75),Z2647,Z2647⟩,⟨Z3679,(R Z7768 u61 61),Z3679,Z3679⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6154 u55 55),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6939 u77 77) u105 105),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2983,(R (R (R Z7443 u61 61) u77 77) u89 89),Z2983,Z2983⟩,Z3884⟩,⟨⟨(R Z1197 u85 85),(R Z6510 u89 89),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2142,(R Z7054 u75 75),Z2142,Z2142⟩,⟨(R u118 Z3189 118),(R Z7535 u55 55),(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z5139⟩⟩,⟨⟨⟨Z308,Z5597,Z308,Z308⟩,⟨(R u32 Z1531 32),(R Z6733 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2428 112),(R Z7167 u55 55),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3489,(R (R Z7704 u61 61) u89 89),Z3489,Z3489⟩⟩,⟨⟨(R Z639 u9 9),Z5976,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6857 u37 37),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z2679 u115 115),(R (R Z7371 u37 37) u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3735,(R Z7792 u55 55),Z3735,Z3735⟩⟩,⟨⟨Z1010,(R (R Z6266 u75 75) u105 105),Z1010,Z1010⟩,⟨(R u118 Z1970 118),Z6961,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3018,(R (R Z7462 u37 37) u77 77),Z3018,Z3018⟩,Z4843⟩,⟨⟨(R u96 Z1245 96),Z6563,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2204,(R (R Z7075 u77 77) u105 105),Z2204,Z2204⟩,⟨Z3262,Z7554,Z3262,Z3262⟩,Z5185⟩⟩⟩,⟨⟨⟨⟨Z156,Z5265,Z156,Z156⟩,⟨Z1372,(R Z6606 u37 37),Z1372,Z1372⟩,⟨(R u48 Z2261 48),(R Z7100 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3331,(R Z7590 u105 105),Z3331,Z3331⟩⟩,⟨⟨Z375,Z5712,Z375,Z375⟩,⟨(R u96 Z1600 96),(R Z6783 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),(R Z7310 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3561,(R (R Z7731 u61 61) u89 89),Z3561,Z3561⟩⟩,⟨⟨Z747,(R Z6038 u75 75),Z747,Z747⟩,⟨Z1833,(R Z6886 u77 77),Z1833,Z1833⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7400 u77 77) u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3831,(R (R Z7819 u55 55) u105 105),Z3831,Z3831⟩⟩,⟨⟨(R u21 Z1050 21),(R (R Z6319 u37 37) u77 77),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z2023,(R Z6997 u55 55),Z2023,Z2023⟩,⟨Z3054,(R Z7490 u89 89),Z3054,Z3054⟩,Z5057⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5342,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1426 32),(R (R Z6650 u61 61) u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7129 u37 37),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3394,(R Z7610 u37 37),Z3394,Z3394⟩⟩,⟨⟨(R u74 Z497 74),Z5801,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1643 96),(R Z6810 u37 37),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2550 113),(R Z7329 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3639,(R (R Z7750 u55 55) u105 105),Z3639,Z3639⟩⟩,⟨⟨Z897,Z6094,Z897,Z897⟩,⟨Z1860,(R Z6922 u75 75),Z1860,Z1860⟩,⟨Z2946,(R (R Z7419 u55 55) u77 77),Z2946,Z2946⟩,Z3866⟩,⟨⟨(R Z1142 u85 85),Z6394,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2067 112),(R Z7016 u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3143,(R Z7519 u89 89),Z3143,Z3143⟩,Z5091⟩⟩,⟨⟨⟨Z269,Z5414,Z269,Z269⟩,⟨Z1478,Z6717,Z1478,Z1478⟩,⟨(R u112 Z2385 112),(R Z7149 u37 37),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3445,(R (R Z7690 u89 89) u105 105),Z3445,Z3445⟩⟩,⟨⟨(R Z591 u10 10),(R Z5895 u77 77),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1727,Z6842,Z1727,Z1727⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7358 u55 55) u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3697,(R Z7773 u37 37),Z3697,Z3697⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6238 u75 75),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1950 u54 54),(R Z6944 u77 77),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2989,(R Z7447 u77 77),Z2989,Z2989⟩,Z4739⟩,⟨⟨(R u32 Z1209 32),Z6536,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2162 u10 10),(R (R Z7060 u37 37) u75 75),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3207,(R (R Z7539 u37 37) u105 105),Z3207,Z3207⟩,Z5144⟩⟩,⟨⟨⟨Z320,Z5649,Z320,Z320⟩,⟨(R u32 Z1535 32),(R Z6740 u37 37),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2432 112),(R Z7171 u61 61),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3498,(R (R Z7709 u37 37) u89 89),Z3498,Z3498⟩⟩,⟨⟨Z671,Z5989,Z671,Z671⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6862 u37 37) u61 61),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u118 Z2774 118),(R (R (R Z7376 u37 37) u61 61) u75 75),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3760,(R Z7796 u61 61),Z3760,Z3760⟩⟩,⟨⟨Z1019,(R (R Z6280 u55 55) u75 75),Z1019,Z1019⟩,⟨Z1995,Z6968,Z1995,Z1995⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7467 u37 37) u61 61) u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4875⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6567 u61 61),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2223,(R (R Z7081 u61 61) u77 77),Z2223,Z2223⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7562 u55 55),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5203⟩⟩⟩,⟨⟨⟨⟨Z161,Z5279,Z161,Z161⟩,⟨Z1376,(R Z6622 u37 37),Z1376,Z1376⟩,⟨(R u112 Z2279 112),Z7105,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3339,Z7595,Z3339,Z3339⟩⟩,⟨⟨Z380,Z5743,Z380,Z380⟩,⟨(R u96 Z1606 96),(R (R Z6792 u61 61) u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2478 112),(R Z7314 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,Z7735,Z3613,Z3613⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z6050,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1839,Z6892,Z1839,Z1839⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7404 u77 77) u105 105),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3848,(R (R Z7828 u55 55) u105 105),Z3848,Z3848⟩⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),(R Z6338 u77 77),(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨(R u48 Z2032 48),(R Z7001 u37 37),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3075,(R Z7494 u105 105),Z3075,Z3075⟩,Z5062⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5374,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1440 96),Z6664,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2351 48),Z7134,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3424,(R Z7616 u105 105),Z3424,Z3424⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5832,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1647 96),(R Z6829 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7344 u75 75) u89 89),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3645,(R Z7755 u55 55),Z3645,Z3645⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6108 u75 75),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1867,(R Z6929 u75 75),Z1867,Z1867⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7434 u77 77) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3875⟩,⟨⟨Z1181,Z6411,Z1181,Z1181⟩,⟨Z2084,(R (R Z7021 u61 61) u105 105),Z2084,Z2084⟩,⟨(R Z3156 u117 117),(R Z7523 u37 37),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z5110⟩⟩,⟨⟨⟨Z293,Z5505,Z293,Z293⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z6722,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2402 48),(R (R Z7154 u55 55) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3452,(R Z7695 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z621,(R Z5951 u61 61),Z621,Z621⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6847 u61 61),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2671,(R (R Z7362 u37 37) u75 75),Z2671,Z2671⟩,⟨Z3704,(R (R Z7778 u55 55) u105 105),Z3704,Z3704⟩⟩,⟨⟨Z989,(R (R Z6250 u75 75) u89 89),Z989,Z989⟩,⟨(R u118 Z1956 118),Z6949,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2995,(R (R Z7452 u61 61) u77 77),Z2995,Z2995⟩,Z4757⟩,⟨⟨(R u32 Z1221 32),(R Z6542 u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u74 Z2180 74),(R Z7065 u75 75),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3248,(R Z7544 u37 37),Z3248,Z3248⟩,Z5152⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5671,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1558 96),(R Z6766 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7296 u75 75) u77 77) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3505,(R (R (R Z7714 u55 55) u89 89) u105 105),Z3505,Z3505⟩⟩,⟨⟨(R Z697 u10 10),Z5996,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6867 u105 105),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u118 Z2778 118),(R (R Z7381 u75 75) u105 105),(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3764,(R (R Z7801 u37 37) u105 105),Z3764,Z3764⟩⟩,⟨⟨Z1024,(R Z6288 u75 75),Z1024,Z1024⟩,⟨Z2004,(R Z6983 u89 89),Z2004,Z2004⟩,⟨Z3031,(R (R Z7472 u77 77) u105 105),Z3031,Z3031⟩,Z4909⟩,⟨⟨Z1322,(R Z6575 u105 105),Z1322,Z1322⟩,⟨(R (R Z2238 u75 75) u105 105),Z7086,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7566 u61 61),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5242⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30004 ok30004)
