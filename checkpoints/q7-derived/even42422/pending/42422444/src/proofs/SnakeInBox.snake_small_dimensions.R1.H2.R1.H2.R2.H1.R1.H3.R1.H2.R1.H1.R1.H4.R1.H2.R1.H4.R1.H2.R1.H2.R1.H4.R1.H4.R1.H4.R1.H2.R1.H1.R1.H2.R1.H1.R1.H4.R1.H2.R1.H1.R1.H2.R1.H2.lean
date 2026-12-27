import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s27040 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 8043555114444149587984) (lf 17314136068) (lf 17314136068)) (node (lf 16174686383) (lf 725164211529007112) (lf 16174686383) (lf 16174686383)) (node (lf 8929206034056162730178) (lf 9224110705267177717774) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 69827109511223)) (node (node (lf 9961593097067841052678) (lf 6862999529118679597084) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 4094074909) (lf 1098966830100152346) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 1098960780370280470) (lf 16711885001) (lf 16711885001)) (lf 1056895)) (node (node (lf 12416393353) (lf 9372062969021915398174) (lf 12416393353) (lf 12416393353)) (node (lf 117111747322053) (lf 108859570569249) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 7748542328248197529636) (lf 14966972575) (lf 14966972575)) (lf 3195179)) (node (node (lf 95119098552453) (lf 9371909859828724056118) (lf 95119098552453) (lf 95119098552453)) (node (lf 51132458688581) (lf 8707601867903835865096) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722466349) (lf 945863681806843972) (lf 62129722466349) (lf 62129722466349)) (lf 3408241))) (node (node (node (lf 13221798021) (lf 9372062961325334003728) (lf 13221798021) (lf 13221798021)) (node (lf 11363716799950966136868) (lf 1157559253780561928) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 121510330785989) (lf 9224263827654508593166) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410180837560)) (node (node (lf 3288473615) (lf 8043735265026314502172) (lf 3288473615) (lf 3288473615)) (node (lf 8523341883) (lf 1157554857613033508) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139091) (lf 1125984577425653786) (lf 138003542139091) (lf 138003542139091)) (lf 3326211)) (node (node (lf 120407194820747) (lf 7527109346167288709164) (lf 120407194820747) (lf 120407194820747)) (node (lf 5839118407) (lf 1062964969438281810) (lf 5839118407) (lf 5839118407)) (node (lf 1810649) (lf 1125990074984284196) (lf 1810649) (lf 1810649)) (lf 3408193)) (node (node (lf 11342749833) (lf 9371927876426256826426) (lf 11342749833) (lf 11342749833)) (node (lf 1062970472298815690) (lf 8707745983091911983112) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8855504637150434525356) (lf 909835984299442246) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539321))) (node (node (node (lf 79791760605864921497911300) (lf 8043618169236979400728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8120639529) (lf 1157554856136638478) (lf 8120639529) (lf 8120639529)) (node (lf 47834326425623) (lf 693636813906198550) (lf 47834326425623) (lf 47834326425623)) (lf 9372081034555501134042)) (node (node (lf 14295670941) (lf 9297933719155262193694) (lf 14295670941) (lf 14295670941)) (node (lf 516145) (lf 17247879218) (lf 516145) (lf 516145)) (node (lf 9224371956382669815962) (lf 9224317877447106904090) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440913)) (node (node (lf 52228882915351) (lf 9298086849239174463532) (lf 52228882915351) (lf 52228882915351)) (node (lf 119310502125765) (lf 17247944814) (lf 119310502125765) (lf 119310502125765)) (node (lf 133056612303042) (lf 945866977925742642) (lf 133056612303042) (lf 133056612303042)) (lf 3244363)) (node (node (lf 401453) (lf 9298276018015710412876) (lf 401453) (lf 401453)) (node (lf 8191291231262545068174) (lf 9224281838754483224584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188794928) (lf 8707809069770579001418) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 878304192388087836))) (node (node (node (lf 3020136465) (lf 9297870667660967264284) (lf 3020136465) (lf 3020136465)) (node (lf 3959840795) (lf 1157562553255018518) (lf 3959840795) (lf 3959840795)) (node (lf 5973401685) (lf 8707745990788493377558) (lf 5973401685) (lf 5973401685)) (lf 139105067245805)) (node (node (lf 10256777031044749778950) (lf 9371783745845017919518) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1450145) (lf 1157559257807093828) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 90167872733220) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 270367) (lf 9371783754641110941742) (lf 270367) (lf 270367)) (node (lf 181425459003467) (lf 6051207670890045292552) (lf 181425459003467) (lf 181425459003467)) (node (lf 16712081577) (lf 137447141720114) (lf 16712081577) (lf 16712081577)) (lf 3473755)) (node (node (lf 7449468943) (lf 9372081014206750490710) (lf 7449468943) (lf 7449468943)) (node (lf 14027448521) (lf 675618016813301774) (lf 14027448521) (lf 14027448521)) (node (lf 1675405039931916340) (lf 115456640663634) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 6862891436130552741904)))) (node (node (node (node (lf 1089541) (lf 9371729694952907980816) (lf 1089541) (lf 1089541)) (node (lf 16174686377) (lf 882794046778015752) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970954113218) (lf 1062927584633176078) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8523800663)) (node (node (lf 113809185431691) (lf 9371765730346996776988) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685107381) (lf 1157562553523453978) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278171) (lf 7305649328194964455450) (lf 51133398278171) (lf 51133398278171)) (lf 2105599)) (node (node (lf 50029859676187) (lf 9372026945722454507560) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377247941) (lf 1157562556476244038) (lf 125908377247941) (lf 125908377247941)) (node (lf 761945) (lf 909817292601770020) (lf 761945) (lf 761945)) (lf 3326251)) (node (node (lf 1026919682362613892) (lf 9372080996614564446262) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436448837) (lf 9224110701968642834440) (lf 5436448837) (lf 5436448837)) (node (lf 1639371844329504812) (lf 1062957272118689860) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3506545))) (node (node (node (lf 1543626759) (lf 6862891440528599253016) (lf 1543626759) (lf 1543626759)) (node (lf 31339772796951) (lf 725164211931660302) (lf 31339772796951) (lf 31339772796951)) (node (lf 14295916741) (lf 9002920913168100835342) (lf 14295916741) (lf 14295916741)) (lf 68727731871803)) (node (node (lf 114908697059465) (lf 9298140883638609985564) (lf 114908697059465) (lf 114908697059465)) (node (lf 8523341871) (lf 1157559255659610148) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356819) (lf 9224254827052323602458) (lf 138003676356819) (lf 138003676356819)) (lf 3482023)) (node (node (lf 981886983818403978) (lf 8855274919476792344620) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 118211393167559) (lf 1157559258746617938) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 909834881834975282) (lf 1777873) (lf 1777873)) (lf 3522881)) (node (node (lf 12416524425) (lf 9298276008120105762874) (lf 12416524425) (lf 12416524425)) (node (lf 61028197556295) (lf 7453376393276635529224) (lf 61028197556295) (lf 61028197556295)) (node (lf 8523751535) (lf 945864781318471750) (lf 8523751535) (lf 8523751535)) (lf 3277179))) (node (node (node (lf 110512261177481) (lf 9372080980121890029592) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416639129) (lf 1157559254183215118) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 8707601875600417259542) (lf 119311441748167) (lf 119311441748167)) (lf 9298289549712696230074)) (node (node (lf 116560313417880) (lf 6862999530218191224862) (lf 116560313417880) (lf 116560313417880)) (node (lf 96718788214909369626001440) (lf 17247944754) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 1098962979259269146) (lf 8389369947) (lf 8389369947)) (lf 3277079)) (node (node (lf 86441664369572614550798358) (lf 9298113870836938735660) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 114912455614601) (lf 1126034058066739316) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876133) (lf 1126010965704917042) (lf 1876133) (lf 1876133)) (lf 3162451)) (node (node (lf 892973) (lf 9298140911126400680014) (lf 892973) (lf 892973)) (node (lf 999912930287337614) (lf 9003074032256896827400) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153054011597390000) (lf 9224317903835385970762) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 963877534184423468))) (node (node (node (lf 5167751197) (lf 6862963500321660567580) (lf 5167751197) (lf 5167751197)) (node (lf 138001394393243) (lf 141297579343898) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385289) (lf 891795196973989910) (lf 5973385289) (lf 5973385289)) (lf 9445872513900345000124)) (node (node (lf 118209782161559) (lf 8043699237328807100446) (lf 118209782161559) (lf 118209782161559)) (node (lf 1614019) (lf 909835981346619425) (lf 1614019) (lf 1614019)) (node (lf 8523604059) (lf 7748515306650433257508) (lf 8523604059) (lf 8523604059)) (lf 3408159)) (node (node (lf 1319071) (lf 9372080992216517935150) (lf 1319071) (lf 1319071)) (node (lf 113813212455051) (lf 675614718278418440) (lf 113813212455051) (lf 113813212455051)) (node (lf 136355549839528) (lf 891820485741428804) (lf 136355549839528) (lf 136355549839528)) (lf 3408225)) (node (node (lf 104465417232526) (lf 9298276037806919712880) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948557) (lf 7305604285601620901902) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 129750291824748) (lf 139104933028021) (lf 139104933028021)) (lf 9371648630159615164432)))) (node (node (node (node (lf 303109) (lf 8043618164838932889616) (lf 303109) (lf 303109)) (node (lf 168228903354419) (lf 909801896485855240) (lf 168228903354419) (lf 168228903354419)) (node (lf 51132995625029) (lf 8707745986390446866446) (lf 51132995625029) (lf 51132995625029)) (lf 13798732086666477617206)) (node (node (lf 113811198828687) (lf 8043618171436002656284) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058221) (lf 891802890870751265) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 9002749782979330211866) (lf 67626072694859) (lf 67626072694859)) (lf 3162371)) (node (node (lf 1270064574955225115) (lf 7600842279266732589100) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 7822338331541218279556) (lf 1157554860163170378) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 729121) (lf 945846089620799524) (lf 729121) (lf 729121)) (lf 3277107)) (node (node (lf 1425576) (lf 8043708259921224646714) (lf 1425576) (lf 1425576)) (node (lf 130306155323595) (lf 945830694041829384) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 1126007667170328644) (lf 130307900154029) (lf 130307900154029)) (lf 3342709))) (node (node (node (lf 13745036271623) (lf 8043492068447412797464) (lf 13745036271623) (lf 13745036271623)) (node (lf 12819292311) (lf 1157515273717448718) (lf 12819292311) (lf 12819292311)) (node (lf 134705007206597) (lf 1062927585304739854) (lf 134705007206597) (lf 134705007206597)) (lf 1702429936633724986)) (node (node (lf 936845490254913672) (lf 9372080982320913285148) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12819325087) (lf 1157562554194542628) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 891797395997245466) (lf 120410684874907) (lf 120410684874907)) (lf 3178761)) (node (node (lf 6241361947) (lf 8043681230626878980140) (lf 6241361947) (lf 6241361947)) (node (lf 117661570228418) (lf 1157562557281550418) (lf 117661570228418) (lf 117661570228418)) (node (lf 1712289) (lf 107760058925106) (lf 1712289) (lf 1712289)) (lf 3260741)) (node (node (lf 12416524425) (lf 9372026963314640552008) (lf 12416524425) (lf 12416524425)) (node (lf 114912858300615) (lf 9002902895471056437256) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856700463) (lf 1062958371630317638) (lf 62129856700463) (lf 62129856700463)) (lf 3416479))) (node (node (node (lf 900812294115631236) (lf 6715326497336932417564) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16711622837) (lf 1157562552718147598) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 882787994900512790) (lf 118211661586583) (lf 118211661586583)) (lf 68727732084797)) (node (node (lf 17044108140551) (lf 7379535385880762466334) (lf 17044108140551) (lf 17044108140551)) (node (lf 2105535) (lf 1157533969039278148) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 1125984577426210842) (lf 8389369933) (lf 8389369933)) (lf 3473689)) (node (node (lf 122606218076311) (lf 9150666019036560490540) (lf 122606218076311) (lf 122606218076311)) (node (lf 14564270277) (lf 6051171642093026263048) (lf 14564270277) (lf 14564270277)) (node (lf 16443547845) (lf 129749754937394) (lf 16443547845) (lf 16443547845)) (lf 3293523)) (node (node (lf 129754184655012) (lf 9372062995410194464846) (lf 129754184655012) (lf 129754184655012)) (node (lf 5436465169) (lf 1125974681821495304) (lf 5436465169) (lf 5436465169)) (node (lf 137455330025682) (lf 1098989367538335818) (lf 137455330025682) (lf 137455330025682)) (lf 1144046259834699888))) (node (node (node (lf 1207006484530167812) (lf 8043555121041219354652) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 1126004373065261210) (lf 909815645750247450) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 909809596020375574) (lf 5973286937) (lf 5973286937)) (lf 69827243729007)) (node (node (lf 117659959230615) (lf 8043735266125826129950) (lf 117659959230615) (lf 117659959230615)) (node (lf 1613893) (lf 945864784204152902) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 9224254832549881741348) (lf 8523603999) (lf 8523603999)) (lf 3227941)) (node (node (lf 1351717) (lf 9372062981116543303732) (lf 1351717) (lf 1351717)) (node (lf 120410416439435) (lf 7231817306008113594376) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664285675688) (lf 7748542345840383574084) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3514795)) (node (node (lf 3288702993) (lf 88520216551438) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 7231862345302922264590) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 134148338385006) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 7895918111459421437968)))) (node (node (node (node (lf 11074084997) (lf 7896125277042280857616) (lf 11074084997) (lf 11074084997)) (node (lf 31339638579237) (lf 1062938031873163272) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262711230532) (lf 9224254820455253835790) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 13872528070710259286072)) (node (node (lf 927837191354318991) (lf 9371783744745506291740) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564735) (lf 909817295487451172) (lf 1564735) (lf 1564735)) (node (lf 104575551798932480008470554) (lf 891797393312727066) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3252619)) (node (node (lf 102815008792731) (lf 9150395803058917769260) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630279) (lf 111061479899210) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 1062939679932645412) (lf 1827033) (lf 1827033)) (lf 3424565)) (node (node (lf 26940786647049) (lf 8043735281518988918842) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306960629957) (lf 1125974681821003784) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 7748542346939895201862) (lf 130307497500845) (lf 130307497500845)) (lf 3424633))) (node (node (node (lf 40133852274697) (lf 9371765728147973521432) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639543) (lf 891801246435426318) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 1125977980356378638) (lf 1761367) (lf 1761367)) (lf 139105067229371)) (node (node (lf 14295441541) (lf 7527046288075924013086) (lf 14295441541) (lf 14295441541)) (node (lf 17114325175) (lf 111061479538738) (lf 17114325175) (lf 17114325175)) (node (lf 8191345281055680184474) (lf 909811794506760218) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293453)) (node (node (lf 990895282853224602) (lf 9150503889449974857772) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12101460473106039095364) (lf 1126029660020228204) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1876163) (lf 108859033698354) (lf 1876163) (lf 1876163)) (lf 3408201)) (node (node (lf 19998916652) (lf 8855401037858544992332) (lf 19998916652) (lf 19998916652)) (node (lf 113813078204559) (lf 8707773004689676255240) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438094895) (lf 1126008766681956422) (lf 69826438094895) (lf 69826438094895)) (lf 3539325))) (node (node (node (lf 13624270987) (lf 7822131141761518780444) (lf 13624270987) (lf 13624270987)) (node (lf 4094124059) (lf 88520753266710) (lf 4094124059) (lf 4094124059)) (node (lf 999917878962176150) (lf 82471291338774) (lf 999917878962176150) (lf 999917878962176150)) (lf 114852675792889672658419772)) (node (node (lf 30238650327047) (lf 8043618172535514284062) (lf 30238650327047) (lf 30238650327047)) (node (lf 2105533) (lf 1157554859760517188) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 945846087204618276) (lf 16980353243) (lf 16980353243)) (lf 3277083)) (node (node (lf 8191210140627843104918) (lf 9372062976718496792620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7969930299079227113608) (lf 639585921259388936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 909383) (lf 134148204118066) (lf 909383) (lf 909383)) (lf 3539285)) (node (node (lf 1433647) (lf 9372081013107238862932) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 675618012786769934) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 9224471026222716846154) (lf 66528305913909) (lf 66528305913909)) (lf 7526956208386795044880))) (node (node (node (lf 25840603766799) (lf 7527055294175667142684) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124085) (lf 1062938033081122842) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 9224434968838395494422) (lf 16711885015) (lf 16711885015)) (lf 140754603163870)) (node (node (lf 84628054252200188107210760) (lf 9298140884738121613342) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11953868503918762827780) (lf 108862456578118) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14967038159) (lf 891802893555384356) (lf 14967038159) (lf 14967038159)) (lf 3424553)) (node (node (lf 1315075283132653572) (lf 9371864823832450269238) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8634058123378647646346) (lf 7231862342004387381256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 137454793089226) (lf 9224281871739832057924) (lf 137454793089226) (lf 137454793089226)) (lf 3309933)) (node (node (lf 7583703057) (lf 137449759055994) (lf 7583703057) (lf 7583703057)) (node (lf 185823505580115) (lf 8707601871202370748430) (lf 185823505580115) (lf 185823505580115)) (lf 9298262528114529304756) (lf 6862963493724590800912))))) (node (node (node (node (node (lf 1138821) (lf 9297933711458680799248) (lf 1138821) (lf 1138821)) (node (lf 11879686313) (lf 738678858701897736) (lf 11879686313) (lf 11879686313)) (node (lf 981902380739748034) (lf 882783596854001678) (lf 981902380739748034) (lf 981902380739748034)) (lf 8121147479)) (node (node (lf 9961593105863934074886) (lf 8043591149838238384156) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8389107765) (lf 1157559254988521498) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 1125982378402955286) (lf 14564270233) (lf 14564270233)) (lf 1056893)) (node (node (lf 7969822190145161576584) (lf 9372080983420424912926) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 125907840344261) (lf 108862456643654) (lf 125907840344261) (lf 125907840344261)) (node (lf 778333) (lf 8707773020082839044132) (lf 778333) (lf 778333)) (lf 3244331)) (node (node (lf 125906229502117) (lf 9371927874227233570870) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551710789) (lf 738665113061720072) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 9224317900536851087428) (lf 68726792233005) (lf 68726792233005)) (lf 3441009))) (node (node (node (lf 1006706695) (lf 9372080975723843518480) (lf 1006706695) (lf 1006706695)) (node (lf 16443154597) (lf 88519813808136) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206611) (lf 7748542316153569624078) (lf 134705007206611) (lf 134705007206611)) (lf 2056315)) (node (node (lf 5435957263) (lf 8043744272225569259548) (lf 5435957263) (lf 5435957263)) (node (lf 4228309039) (lf 90170758905892) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439131) (lf 7305793443383040573466) (lf 121510733439131) (lf 121510733439131)) (lf 3350935)) (node (node (lf 837756402579759242) (lf 7600896322462261133356) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 47834057990151) (lf 1157554860700041298) (lf 47834057990151) (lf 47834057990151)) (node (lf 1810641) (lf 1098968476951674916) (lf 1810641) (lf 1810641)) (lf 3440961)) (node (node (lf 1384613) (lf 9150666026733141884986) (lf 1384613) (lf 1384613)) (node (lf 1062970472097464516) (lf 882780301137838088) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368015970476) (lf 9224281872839343685702) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 8043744270026546003992) (lf 110510650499205) (lf 110510650499205)) (node (lf 8120639513) (lf 88520216395790) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003799) (lf 9224065673668950442006) (lf 65426781003799) (lf 65426781003799)) (lf 9372081034555501134010)) (node (node (lf 14295670917) (lf 9371720695450234617886) (lf 14295670917) (lf 14295670917)) (node (lf 499769) (lf 134151224066098) (lf 499769) (lf 499769)) (node (lf 1810525) (lf 1062934181837635610) (lf 1810525) (lf 1810525)) (lf 3490065)) (node (node (lf 52228882915343) (lf 9371873825534146887724) (lf 52228882915343) (lf 52228882915343)) (node (lf 13490512069) (lf 137447611514990) (lf 13490512069) (lf 13490512069)) (node (lf 1941733) (lf 1062960569982206002) (lf 1941733) (lf 1941733)) (lf 3260747)) (node (node (lf 368677) (lf 9372081008709192351820) (lf 368677) (lf 368677)) (node (lf 936862535504150670) (lf 8707809033486695284744) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175177937) (lf 945866979804856394) (lf 16175177937) (lf 16175177937)) (lf 981891931620196380))) (node (node (node (lf 5167620113) (lf 9371657643955939688476) (lf 5167620113) (lf 5167620113)) (node (lf 8254873651) (lf 738678859909857306) (lf 8254873651) (lf 8254873651)) (node (lf 5973401673) (lf 882787997719232534) (lf 5973401673) (lf 5973401673)) (lf 139105067180221)) (node (node (lf 10256777044239291965446) (lf 8043681222930297585694) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2105521) (lf 141300398473284) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 1125990074983792676) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 270365) (lf 7896134300734210031662) (lf 270365) (lf 270365)) (node (lf 181425459019851) (lf 675614714251886600) (lf 181425459019851) (lf 181425459019851)) (node (lf 16174882985) (lf 7453376426261984362564) (lf 16174882985) (lf 16174882985)) (lf 3539291)) (node (node (lf 11142328850567662002190) (lf 9372026973210245202010) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16174948559) (lf 675618017350172686) (lf 16174948559) (lf 16174948559)) (node (lf 1675407238955171892) (lf 1126015363751723090) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 7600761199080276983824)))) (node (node (node (node (lf 73733) (lf 7896026197850478526480) (lf 73733) (lf 73733)) (node (lf 16174686353) (lf 1157532865501102088) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 78072707956750) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 96217938927759) (lf 7379535384781250838556) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107373) (lf 90170758414372) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978075) (lf 7453223280784909303834) (lf 67626206978075) (lf 67626206978075)) (lf 2105597)) (node (node (lf 50031738724379) (lf 9372080988917983051816) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289221) (lf 945866983227408458) (lf 117111747289221) (lf 117111747289221)) (node (lf 761937) (lf 9224281854147646013476) (lf 761937) (lf 761937)) (lf 3457327)) (node (node (lf 1026919682631049348) (lf 8043681238323460374586) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 6241755205) (lf 882780298319118344) (lf 6241755205) (lf 6241755205)) (node (lf 1639378441399271468) (lf 9224434994127162933316) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3539313))) (node (node (node (lf 4764852231) (lf 7526974227183351070744) (lf 4764852231) (lf 4764852231)) (node (lf 65424633258007) (lf 1157509776159227918) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416787) (lf 909805197973864462) (lf 16443416787) (lf 16443416787)) (lf 69827243499579)) (node (node (lf 936836693155233928) (lf 9371927859933582409756) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8523341855) (lf 90170758971428) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066907) (lf 7453376403172240179226) (lf 122610245066907) (lf 122610245066907)) (lf 3514795)) (node (node (lf 981886983952621706) (lf 9150422824656682041388) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 963883583378350274) (lf 115459526410322) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105561) (lf 945863679390810162) (lf 2105561) (lf 2105561)) (lf 3547567)) (node (node (lf 1515689) (lf 9372062984415078187066) (lf 1515689) (lf 1515689)) (node (lf 43435743043599) (lf 7748524298456525225992) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 9224317901636362715206) (lf 7584210991) (lf 7584210991)) (lf 3309947))) (node (node (node (lf 110512261243017) (lf 6198817663272125448220) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622839) (lf 88520216461326) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748119) (lf 738672809643114518) (lf 119311441748119) (lf 119311441748119)) (lf 9372076526007534436538)) (node (node (lf 116560313385092) (lf 8043591150937750011934) (lf 116560313385092) (lf 116560313385092)) (node (lf 1564861) (lf 137449758998578) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 84670315085850) (lf 6241869853) (lf 6241869853)) (lf 3375385)) (node (node (lf 86441664369572614550798350) (lf 9371900847131911159852) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14564270279) (lf 1157562559563251828) (lf 14564270279) (lf 14564270279)) (node (lf 16443613413) (lf 115456103563314) (lf 16443613413) (lf 16443613413)) (lf 3195219)) (node (node (lf 7315234853) (lf 9371927887421373104206) (lf 7315234853) (lf 7315234853)) (node (lf 5436465229) (lf 1062924286769856520) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 1062960570116702282) (lf 16846332147) (lf 16846332147)) (lf 963877534721294388))) (node (node (node (lf 1206988891270283268) (lf 7527046286976412385308) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 138001528610971) (lf 882794047985975322) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 891795197510860822) (lf 8120901717) (lf 8120901717)) (lf 9445872513899808129212)) (node (node (lf 118209782210711) (lf 8855355976573503766558) (lf 118209782210711) (lf 118209782210711)) (node (lf 1630403) (lf 909835987185123398) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 8707745998485074772004) (lf 6376087583) (lf 6376087583)) (lf 3490079)) (node (node (lf 1319069) (lf 9371765743541136310324) (lf 1319069) (lf 1319069)) (node (lf 129207314784459) (lf 675614718815289352) (lf 129207314784459) (lf 129207314784459)) (node (lf 131956697792680) (lf 9002902928456405270596) (lf 131956697792680) (lf 131956697792680)) (lf 3440993)) (node (node (lf 3288719405) (lf 9372063014101892137072) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 693632415322816526) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 1126029657402884204) (lf 136905641074869) (lf 136905641074869)) (lf 6346391609265000529936)))) (node (node (node (node (lf 565253) (lf 9371783738148436525072) (lf 565253) (lf 565253)) (node (lf 168229171789875) (lf 909815644542287880) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158341) (lf 882783599672721422) (lf 64327135158341) (lf 64327135158341)) (lf 2039929)) (node (node (lf 783713206245908618) (lf 8855274910680699322396) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685058205) (lf 891802896977936420) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 738675009203240986) (lf 50033349713947) (lf 50033349713947)) (lf 3187075)) (node (node (lf 1270064576834273307) (lf 8855220876281263800364) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8412634141899923931268) (lf 111061479833674) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1056849) (lf 9224317882944665042980) (lf 1056849) (lf 1056849)) (lf 3309875)) (node (node (lf 1491112) (lf 8855364999165921312826) (lf 1491112) (lf 1491112)) (node (lf 121509793849541) (lf 74774173073416) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091597) (lf 1098986069137719364) (lf 139104396091597) (lf 139104396091597)) (lf 3211639))) (node (node (node (lf 40133315338247) (lf 6862963498122637312024) (lf 40133315338247) (lf 40133315338247)) (node (lf 104465954168982) (lf 88520215904270) (lf 104465954168982) (lf 104465954168982)) (node (lf 14832804037) (lf 9224434964440348983310) (lf 14832804037) (lf 14832804037)) (lf 140204713140467)) (node (node (lf 10537345157) (lf 6862945487022662680606) (lf 10537345157) (lf 10537345157)) (node (lf 17114325179) (lf 107762944606258) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855771) (lf 9002902905366661087258) (lf 138003407855771) (lf 138003407855771)) (lf 3211529)) (node (node (lf 10478164998020239958042) (lf 7600977387255553949740) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1646665) (lf 141303082762348) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 1126007667169984562) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293509)) (node (node (lf 163831125229612) (lf 9372081006510169096264) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912858300559) (lf 891787500929466376) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735119) (lf 9224434995226674561094) (lf 8523735119) (lf 8523735119)) (lf 3441021))) (node (node (node (lf 900812294652502148) (lf 6862900449926877265948) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416524441) (lf 882794047717539862) (lf 12416524441) (lf 12416524441)) (node (lf 122609976533143) (lf 891795194289471510) (lf 122609976533143) (lf 122609976533143)) (lf 68727329366109)) (node (node (lf 30238650343447) (lf 7527109338470707314718) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548473) (lf 909834887673495620) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 882795691481907236) (lf 8389369885) (lf 8389369885)) (lf 3490073)) (node (node (lf 105014032031887) (lf 9298239971626505338924) (lf 105014032031887) (lf 105014032031887)) (node (lf 13490495625) (lf 639585917232857096) (lf 13490495625) (lf 13490495625)) (node (lf 16443547813) (lf 1099008059235991602) (lf 16443547813) (lf 16443547813)) (lf 3342675)) (node (node (lf 129754989985965) (lf 9372081009808703979598) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436448841) (lf 1098953083788886024) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 111058594152522) (lf 2007157) (lf 2007157)) (lf 1144052856904466556))) (node (node (node (lf 1171471) (lf 9297933718055750565916) (lf 1171471) (lf 1171471)) (node (lf 1126004373065261210) (lf 1157536165243994138) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901657) (lf 1062931982814380054) (lf 8120901657) (lf 8120901657)) (lf 69826975227999)) (node (node (lf 117659959279767) (lf 8043744273325080887326) (lf 117659959279767) (lf 117659959279767)) (node (lf 46734412161093) (lf 1062958374515998790) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 7453376408669798318116) (lf 14967070935) (lf 14967070935)) (lf 3260709)) (node (node (lf 29140078370853) (lf 9372080995515052818484) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478226456770) (lf 693629116787933192) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846266603) (lf 8707773037675025088580) (lf 16846266603) (lf 16846266603)) (lf 3539297)) (node (node (lf 7583703085) (lf 88521021857818) (lf 7583703085) (lf 7583703085)) (node (lf 50033618231379) (lf 7305649321597894688782) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513076) (lf 1126034055449444462) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 8043492064049366286352)))) (node (node (node (node (lf 13221568645) (lf 7896134284241535614992) (lf 13221568645) (lf 13221568645)) (node (lf 33538661834789) (lf 1157554855733985288) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311307530437) (lf 891790798927478798) (lf 119311307530437) (lf 119311307530437)) (lf 13872528070710125068344)) (node (node (lf 927837191354310794) (lf 8043681221830785957916) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228341815) (lf 1157536165915082788) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357961242) (lf 945840589646479386) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260675)) (node (node (lf 120407194837147) (lf 9297969755648862617644) (lf 120407194837147) (lf 120407194837147)) (node (lf 43435608825863) (lf 141300801126474) (lf 43435608825863) (lf 43435608825863)) (node (lf 1827025) (lf 9224434976534976888868) (lf 1827025) (lf 1827025)) (lf 3359031)) (node (node (lf 31338833158153) (lf 8855419042361449857082) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 7305793433487435923464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 8707773038774536716358) (lf 139104127393965) (lf 139104127393965)) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 7527109335172172431384) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825639449) (lf 909815644944941070) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254355) (lf 1098956382323769358) (lf 65426915254355) (lf 65426915254355)) (lf 139105067032763)) (node (node (lf 14295670937) (lf 7600833264370896437278) (lf 14295670937) (lf 14295670937)) (node (lf 12819226783) (lf 115459526115378) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675162) (lf 909811795043631130) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211535)) (node (node (lf 1302559) (lf 9298077842039919706156) (lf 1302559) (lf 1302559)) (node (lf 12101460473106039095304) (lf 1157562559026380908) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1990891) (lf 1098987168514752562) (lf 1990891) (lf 1990891)) (lf 3457353)) (node (node (lf 19998916654) (lf 9150666036628746534988) (lf 19998916654) (lf 19998916654)) (node (lf 122609439694991) (lf 909801898902110216) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 1098987168649347142) (lf 1974385) (lf 1974385)) (lf 3359103))) (node (node (node (lf 13624369291) (lf 8043492070646436053020) (lf 13624369291) (lf 13624369291)) (node (lf 67624059232283) (lf 1157559254720086038) (lf 67624059232283) (lf 67624059232283)) (node (lf 972895731106496662) (lf 1125982378402398230) (lf 972895731106496662) (lf 972895731106496662)) (lf 114852675792889672658288700)) (node (node (lf 47830836371463) (lf 8855274911780210950174) (lf 47830836371463) (lf 47830836371463)) (node (lf 1515697) (lf 107762944950340) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 1062939679261081636) (lf 14832853149) (lf 14832853149)) (lf 3293467)) (node (node (lf 8191210140627843104910) (lf 9372080991117006307372) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663051) (lf 9002650693891923230728) (lf 1663051) (lf 1663051)) (node (lf 974919) (lf 7919747122) (lf 974919) (lf 974919)) (lf 3359063)) (node (node (lf 3288719375) (lf 9298239994716249522262) (lf 3288719375) (lf 3288719375)) (node (lf 5436416017) (lf 7231799294908138962958) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 1126010965705277514) (lf 68727329169461) (lf 68727329169461)) (lf 5829873768000938803216))) (node (node (node (lf 43432789811215) (lf 7600842270470639566876) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124077) (lf 1157554856941944858) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 1098960780236013590) (lf 14564384921) (lf 14564384921)) (lf 1153061709118423230)) (node (node (lf 10330573028833030774792) (lf 9371927861033094037534) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1459208065542299652) (lf 108860309094470) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 17114587351) (lf 9002902910864219226148) (lf 17114587351) (lf 17114587351)) (lf 3506473)) (node (node (lf 1315079681179164676) (lf 7896134305132256542774) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8634058124478159274122) (lf 7305649318299359805448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 8707809066472044118084) (lf 1941613) (lf 1941613)) (lf 3342701)) (node (node (lf 11879702701) (lf 725157614459142152) (lf 11879702701) (lf 11879702701)) (node (lf 185823505596499) (lf 738668411596603406) (lf 185823505596499) (lf 185823505596499)) (lf 9298276040562678857908) (lf 7527046280379342618640))))) (node (node (node (node (node (lf 1597579) (lf 9371720687753653223440) (lf 1597579) (lf 1597579)) (node (lf 16174686381) (lf 1157515273314795528) (lf 16174686381) (lf 16174686381)) (node (lf 1089988771796639938) (lf 891790796242960398) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 8121147447)) (node (node (lf 9961593105864873598982) (lf 7896026204447548293148) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8389107757) (lf 88521021767706) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 738675004639838234) (lf 1794139) (lf 1794139)) (lf 1056889)) (node (node (lf 1269787) (lf 9371765736944066543656) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 141300532691014) (lf 112713432342661) (lf 112713432342661)) (node (lf 778329) (lf 909817292064899108) (lf 778329) (lf 778329)) (lf 3260715)) (node (node (lf 125905692565637) (lf 9372026953419035902006) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167996997) (lf 9002749773083725561864) (lf 5167996997) (lf 5167996997)) (node (lf 1639378441600868428) (lf 1062957271581818948) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3457393))) (node (node (node (lf 1543577607) (lf 5829873772398985314328) (lf 1543577607) (lf 1543577607)) (node (lf 1098981675520925860) (lf 141296371941384) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804051) (lf 8707773007988211138574) (lf 14832804051) (lf 14832804051)) (lf 69827377979483)) (node (node (lf 5435957257) (lf 8855419025868775440412) (lf 5435957257) (lf 5435957257)) (node (lf 4228309023) (lf 141298250924068) (lf 4228309023) (lf 4228309023)) (node (lf 121510733373595) (lf 882790196742488090) (lf 121510733373595) (lf 121510733373595)) (lf 3416479)) (node (node (lf 981871590655615114) (lf 7822257251347178405932) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5839052807) (lf 115459526344786) (lf 5839052807) (lf 5839052807)) (node (lf 2105565) (lf 1125990074984349732) (lf 2105565) (lf 2105565)) (lf 3473729)) (node (node (lf 11879653513) (lf 9298239979323086733370) (lf 11879653513) (lf 11879653513)) (node (lf 1062970472298815684) (lf 882780301674709000) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9298226494919463764140) (lf 945864780781600838) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 9372026936926361485336) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639157) (lf 141296774529038) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 738672805616582678) (lf 65426780905495) (lf 65426780905495)) (lf 9372081034555501002938)) (node (node (lf 98966516727940) (lf 6862972508620426952734) (lf 98966516727940) (lf 98966516727940)) (node (lf 499761) (lf 141303619682354) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 9003074042152501477402) (lf 6241869909) (lf 6241869909)) (lf 3522833)) (node (node (lf 52231030431771) (lf 8855392013067104190508) (lf 52231030431771) (lf 52231030431771)) (node (lf 110514274869385) (lf 141304022384750) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007269) (lf 111058056986674) (lf 2007269) (lf 2007269)) (lf 3293515)) (node (node (lf 7315234853) (lf 9150548944137946316878) (lf 7315234853) (lf 7315234853)) (node (lf 999913480378728590) (lf 945830695921139720) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16175177905) (lf 9002956974950468698186) (lf 16175177905) (lf 16175177905)) (lf 981891931754414110))) (node (node (node (lf 5167751185) (lf 6862945485923151052828) (lf 5167751185) (lf 5167751185)) (node (lf 67623924949019) (lf 1157515274522755098) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 882787998256103446) (lf 8120901719) (lf 8120901719)) (lf 139104664527037)) (node (node (lf 100615985504407) (lf 7600977379558972555294) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105505) (lf 1126007669787672644) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 7305793448880598712356) (lf 6376087639) (lf 6376087639)) (lf 3522845)) (node (node (lf 270361) (lf 8855419035764380090414) (lf 270361) (lf 270361)) (node (lf 120410416455883) (lf 7231799291609604079624) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711753897) (lf 7748524331441874059332) (lf 16711753897) (lf 16711753897)) (lf 3318163)) (node (node (lf 11879702671) (lf 9372063002007264231514) (lf 11879702671) (lf 11879702671)) (node (lf 14027448465) (lf 9224047654872394416142) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 1126015363751788626) (lf 139104664576213) (lf 139104664576213)) (lf 7895909104260166680592)))) (node (node (node (node (lf 2483101701) (lf 9371765723749927010320) (lf 2483101701) (lf 2483101701)) (node (lf 32439284441139) (lf 891801246032773128) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369477) (lf 78073244827662) (lf 48933972369477) (lf 48933972369477)) (lf 69826975031351)) (node (node (lf 113811198713999) (lf 7527109337371195686940) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107357) (lf 882795697723179044) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905995) (lf 7748371185964799000602) (lf 52232909905995) (lf 52232909905995)) (lf 2105593)) (node (node (lf 50031738740763) (lf 6862972516317008347180) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311429) (lf 1157540566511796298) (lf 125907840311429) (lf 125907840311429)) (node (lf 729169) (lf 8707809048879858073636) (lf 729169) (lf 729169)) (lf 3162419)) (node (node (lf 12282355881) (lf 8043699252721969889338) (lf 12282355881) (lf 12282355881)) (node (lf 7315497029) (lf 891787497708077064) (lf 7315497029) (lf 7315497029)) (node (lf 132507057873101) (lf 1098986069003452484) (lf 132507057873101) (lf 132507057873101)) (lf 3178869))) (node (node (node (lf 4764917767) (lf 8043483061248158040088) (lf 4764917767) (lf 4764917767)) (node (lf 11437512784544570728470) (lf 738678859104550926) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 134704738771141) (lf 9002956941965119864846) (lf 134704738771141) (lf 134704738771141)) (lf 1702429936701104186)) (node (node (lf 936845490254913678) (lf 9372026939125384740892) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12819325111) (lf 141298250989604) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356763) (lf 7748524308352129875994) (lf 138003676356763) (lf 138003676356763)) (lf 3547567)) (node (node (lf 1286173) (lf 9297996777246626889772) (lf 1286173) (lf 1286173)) (node (lf 113263121064130) (lf 141301337997394) (lf 113263121064130) (lf 113263121064130)) (node (lf 1777825) (lf 1062957271447273522) (lf 1777825) (lf 1777825)) (lf 3178821)) (node (node (lf 1384585) (lf 9372080998813587701818) (lf 1384585) (lf 1384585)) (node (lf 61028197556239) (lf 8707754990291166740488) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 1062958371093446726) (lf 69826572574799) (lf 69826572574799)) (lf 3342715))) (node (node (node (lf 756688309946753156) (lf 6346391615862070296604) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12416622761) (lf 141296774594574) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 738672810179985430) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 116560313417860) (lf 6863008537417445982238) (lf 116560313417860) (lf 116560313417860)) (node (lf 1564849) (lf 141304022384690) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 1125984577426145306) (lf 8389369941) (lf 8389369941)) (lf 3408153)) (node (node (lf 86441664369572614550765582) (lf 9298140892434703007788) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13490512009) (lf 137449758998646) (lf 13490512009) (lf 13490512009)) (node (lf 15906676933) (lf 115456640434226) (lf 15906676933) (lf 15906676933)) (lf 3227987)) (node (node (lf 103365905588388) (lf 9298239990318203011150) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436465225) (lf 1098953083654619144) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 9003074068540780544074) (lf 16443662547) (lf 16443662547)) (lf 1144021519950659638))) (node (node (node (lf 1207006483456327684) (lf 7600833263271384809500) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 104466222637210) (lf 891801247240732698) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973385241) (lf 9224263832052555104278) (lf 5973385241) (lf 5973385241)) (lf 9445872510601273245884)) (node (node (lf 100066162573463) (lf 7896134291938117009438) (lf 100066162573463) (lf 100066162573463)) (node (lf 1663171) (lf 909835985037639750) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 882795694300626980) (lf 6376054815) (lf 6376054815)) (lf 3522847)) (node (node (lf 1319065) (lf 8043618184630142189620) (lf 1319065) (lf 1319065)) (node (lf 120410282221707) (lf 9224047651573859532808) (lf 120410282221707) (lf 120410282221707)) (node (lf 136354744303784) (lf 891820486278299716) (lf 136354744303784) (lf 136354744303784)) (lf 3473761)) (node (node (lf 3288719377) (lf 9372081028500401651824) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 9224065669270903930894) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461525) (lf 1099008059370274924) (lf 139104664461525) (lf 139104664461525)) (lf 6862900443329807499280)))) (node (node (node (node (lf 4630814725) (lf 8043681215233716191248) (lf 4630814725) (lf 4630814725)) (node (lf 168229171806259) (lf 945844441561317384) (lf 168229171806259) (lf 168229171806259)) (node (lf 12544200349672429731908) (lf 9002893891570336563214) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 66528440393785)) (node (node (lf 927828394321764490) (lf 9150422815860589019164) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12684992669) (lf 891802894830452772) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 9224110711864247484442) (lf 67626072694811) (lf 67626072694811)) (lf 3195139)) (node (node (lf 1270064576834289691) (lf 9371729710346070769708) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8412670170696942895236) (lf 141300801060938) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106390194915959185433296928) (lf 1062939679395774500) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326259)) (node (node (lf 1491118) (lf 9298086856935755857978) (lf 1491118) (lf 1491118)) (node (lf 130305886871749) (lf 1098953083654127624) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 9224471022924181962820) (lf 139104396091565) (lf 139104396091565)) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 7527046284777389129752) (lf 13745036271621) (lf 13745036271621)) (node (lf 3825655861) (lf 882794047180668942) (lf 3825655861) (lf 3825655861)) (node (lf 16443416773) (lf 1098956382189502478) (lf 16443416773) (lf 16443416773)) (lf 140204713140459)) (node (node (lf 12147990681) (lf 8043537107742221467678) (lf 12147990681) (lf 12147990681)) (node (lf 12819292335) (lf 141300398063666) (lf 12819292335) (lf 12819292335)) (node (lf 138003407790235) (lf 891797396534116378) (lf 138003407790235) (lf 138003407790235)) (lf 3178765)) (node (node (lf 12684861595) (lf 8043699245025388494892) (lf 12684861595) (lf 12684861595)) (node (lf 40136939708425) (lf 1157559260491448428) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 909835981346619442) (lf 1925349) (lf 1925349)) (lf 3342661)) (node (node (lf 163831125229612) (lf 8855365009061525962828) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912858267791) (lf 9224263824355973709832) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735087) (lf 1098987168515080262) (lf 8523735087) (lf 8523735087)) (lf 3473789))) (node (node (node (lf 900812294652559497) (lf 7526983236581629083676) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622825) (lf 891795198249058326) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962176198) (lf 909809593067388950) (lf 999917878962176198) (lf 999917878962176198)) (lf 68727329366077)) (node (node (lf 47830836387863) (lf 7822257243650597011486) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548465) (lf 945863684692525124) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 891802890870865956) (lf 14832853205) (lf 14832853205)) (lf 3522841)) (node (node (lf 122606218076303) (lf 9372026947921477763116) (lf 122606218076303) (lf 122606218076303)) (node (lf 14027399305) (lf 7231763262812585050120) (lf 14027399305) (lf 14027399305)) (node (lf 15369543845) (lf 129750291808306) (lf 15369543845) (lf 15369543845)) (lf 3391829)) (node (node (lf 129754989961380) (lf 9298239993616737894484) (lf 129754989961380) (lf 129754989961380)) (node (lf 7583965261) (lf 1125974681821560840) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 1126010965705211978) (lf 68727597867093) (lf 68727597867093)) (lf 5756068777307456864272))) (node (node (node (lf 17043571204103) (lf 9371720694350722990108) (lf 17043571204103) (lf 17043571204103)) (node (lf 137451571470490) (lf 945844442769276954) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384981) (lf 9003074039953478221846) (lf 14564384981) (lf 14564384981)) (lf 115457138711704186634616894)) (node (node (lf 1253401) (lf 8855419026968287068190) (lf 1253401) (lf 1253401)) (node (lf 46734412128261) (lf 1157554859894734918) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967070927) (lf 7748524313849688014884) (lf 14967070927) (lf 14967070927)) (lf 3309861)) (node (node (lf 10773132750418941878276) (lf 9371783759039157452854) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8043708269824413548682) (lf 693629117324804104) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726091) (lf 909834884250943556) (lf 15906726091) (lf 15906726091)) (lf 3178861)) (node (node (lf 3288670225) (lf 141301337702433) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846528083) (lf 7453223274187839537166) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040563618382004) (lf 137447141720174) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 9371657637358869921808)))) (node (node (node (node (lf 1351813) (lf 8043744265628499492880) (lf 1351813) (lf 1351813)) (node (lf 64324987412517) (lf 88519813742600) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771155) (lf 9002902898769591320590) (lf 134704738771155) (lf 134704738771155)) (lf 16712114393)) (node (node (lf 1187857) (lf 7600977378459460927516) (lf 1187857) (lf 1187857)) (node (lf 4228341807) (lf 945846092506480676) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357895706) (lf 84669777723418) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293443)) (node (node (lf 102814874558603) (lf 9371765739143089799212) (lf 102814874558603) (lf 102814874558603)) (node (lf 5839069255) (lf 1126010968322555978) (lf 5839069255) (lf 5839069255)) (node (lf 2105567) (lf 1098968476817408036) (lf 2105567) (lf 2105567)) (lf 3350935)) (node (node (lf 1333096279248805896) (lf 9150566947541339553850) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 990906280989769924) (lf 7453367386077380771848) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9298240007368016167116) (lf 909835983762571334) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3473785))) (node (node (node (lf 40134926082057) (lf 7822257240352062128152) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639541) (lf 945844441963970574) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907539) (lf 1125977980356444174) (lf 65427317907539) (lf 65427317907539)) (lf 138005018534075)) (node (node (lf 12147990661) (lf 7895981169550786134046) (lf 12147990661) (lf 12147990661)) (node (lf 17114325167) (lf 129753177489458) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029609626) (lf 945840591525789722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244303)) (node (node (lf 17044242358287) (lf 9371864818334892130348) (lf 17044242358287) (lf 17044242358287)) (node (lf 12101460473106039078920) (lf 141303619682414) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1925315) (lf 108859570569266) (lf 1925315) (lf 1925315)) (lf 3162443)) (node (node (lf 1417261) (lf 9298239989218691383372) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 9002920909869565952008) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856946257) (lf 9224471024023693590598) (lf 62129856946257) (lf 62129856946257)) (lf 3383707))) (node (node (node (lf 111061010333835) (lf 8855148809891132719132) (lf 111061010333835) (lf 111061010333835)) (node (lf 4228341811) (lf 88520753332246) (lf 4228341811) (lf 4228341811)) (node (lf 999917878962077846) (lf 7305793441184017317910) (lf 999917878962077846) (lf 999917878962077846)) (lf 114852675792889672121417788)) (node (node (lf 47832447049751) (lf 9150422816960100646942) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515681) (lf 141300398407748) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 90167335862308) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 8191210140627843072142) (lf 7600896323561772761134) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 50033081294923) (lf 639585921796259848) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369576617) (lf 137447141654578) (lf 15369576617) (lf 15369576617)) (lf 3359067)) (node (node (lf 4228243471) (lf 9372026971011221946454) (lf 4228243471) (lf 4228243471)) (node (lf 7583965201) (lf 7453160223793056235534) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768852) (lf 9003074072938827055186) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 6346382602065745772560))) (node (node (node (lf 43433863553039) (lf 8043564128240474112028) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124061) (lf 88521021702170) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 82471291830294) (lf 14564368585) (lf 14564368585)) (lf 140754602934462)) (node (node (lf 10268893321) (lf 9298239963929923944478) (lf 10268893321) (lf 10268893321)) (node (lf 1459212463588810756) (lf 141300532625478) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967038111) (lf 891802894092255268) (lf 14967038111) (lf 14967038111)) (lf 3522857)) (node (node (lf 1315079681447600132) (lf 9150512902146787754038) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1679437) (lf 7453223270889304653832) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 945863681269973060) (lf 68727060930637) (lf 68727060930637)) (lf 3285391)) (node (node (lf 11879702697) (lf 1157503178686709768) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 9002749776382260445198) (lf 120410953392339) (lf 120410953392339)) (lf 8523817079) (lf 7600833256674315042832))))) (node (node (node (node (node (lf 13020250244) (lf 7527055287578597376016) (lf 13020250244) (lf 13020250244)) (node (lf 11879653521) (lf 88519813251080) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970819895490) (lf 909805195020877838) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 66528440148023)) (node (node (lf 96216999387275) (lf 8043600157037493141532) (lf 96216999387275) (lf 96216999387275)) (node (lf 8389107741) (lf 1125988427864424474) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278219) (lf 7231862351899992031258) (lf 51133398278219) (lf 51133398278219)) (lf 1056881)) (node (node (lf 32437673631771) (lf 8043618178033072422952) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111478853765) (lf 1126008769299300422) (lf 117111478853765) (lf 117111478853765)) (node (lf 778321) (lf 9002920925262728740900) (lf 778321) (lf 778321)) (lf 3309867)) (node (node (lf 1026915284316102788) (lf 9372062982216054931510) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7315497035) (lf 738665113598590984) (lf 7315497035) (lf 7315497035)) (node (lf 1639378441600868396) (lf 9003074065242245660740) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 6346382606463792283672) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 1125988426656464904) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 909805197436993550) (lf 134704470319301) (lf 134704470319301)) (lf 69827377979451)) (node (node (lf 82209907429036952849072136) (lf 9150566931048665137180) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228243487) (lf 1098968479837356068) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 882790197279359002) (lf 122610245066955) (lf 122610245066955)) (lf 3449251)) (node (node (lf 981886983952629915) (lf 8043618180232095678508) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12027664488512367419398) (lf 141301337931858) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1810593) (lf 891820483057057842) (lf 1810593) (lf 1810593)) (lf 3506497)) (node (node (lf 1450153) (lf 9372026955618059157562) (lf 1450153) (lf 1450153)) (node (lf 1695823) (lf 9224254817156718952456) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 9002956972751445442630) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244411))) (node (node (node (lf 110511187435657) (lf 9372062965723380514840) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639145) (lf 1098966829294845966) (lf 12416639145) (lf 12416639145)) (node (lf 103366625961301253300994070) (lf 7231862349700968775702) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9372081034554964132026)) (node (node (lf 116558702772356) (lf 8043564129339985739806) (lf 116558702772356) (lf 116558702772356)) (node (lf 466993) (lf 10805493810) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 1062934182374506522) (lf 6241869901) (lf 6241869901)) (lf 3211543)) (node (node (lf 86441664234464075638292494) (lf 9150539918246993887276) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14027399367) (lf 141303619698804) (lf 14027399367) (lf 14027399367)) (node (lf 1876165) (lf 111058593857586) (lf 1876165) (lf 1876165)) (lf 3342667)) (node (node (lf 499757) (lf 9371909873022863589454) (lf 499757) (lf 499757)) (node (lf 999913480378695822) (lf 1062924286232985608) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16174948529) (lf 945866980341727306) (lf 16174948529) (lf 16174948529)) (lf 963877533915988008))) (node (node (node (lf 3020136453) (lf 8043537106642709839900) (lf 3020136453) (lf 3020136453)) (node (lf 8254873627) (lf 88521021210650) (lf 8254873627) (lf 8254873627)) (node (lf 5973401625) (lf 9224254824853300346902) (lf 5973401625) (lf 5973401625)) (lf 9445872513900345131196)) (node (node (lf 118208171548823) (lf 7896125284738862252062) (lf 118208171548823) (lf 118208171548823)) (node (lf 9445588753034933305504) (lf 1157562556342026308) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 7453367401470543560740) (lf 6376087631) (lf 6376087631)) (lf 3359007)) (node (node (lf 270353) (lf 9298239972726016966702) (lf 270353) (lf 270353)) (node (lf 129206509478091) (lf 8707538817509052563464) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355549839560) (lf 8707755023276515573828) (lf 136355549839560) (lf 136355549839560)) (lf 3375457)) (node (node (lf 12819226767) (lf 9372081016405773746266) (lf 12819226767) (lf 12819226767)) (node (lf 14027432137) (lf 6051225688587089690638) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028053) (lf 1099008059236008044) (lf 139104933028053) (lf 139104933028053)) (lf 8043483056850111528976)))) (node (node (node (node (lf 4630585349) (lf 7527109330774125920272) (lf 4630585349) (lf 4630585349)) (node (lf 1378133375436881971) (lf 1157533965012746248) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327403610195) (lf 7453367389375915655182) (lf 64327403610195) (lf 64327403610195)) (lf 7986667575)) (node (node (lf 113810124955787) (lf 7822257242551085383708) (lf 113810124955787) (lf 113810124955787)) (node (lf 16980091067) (lf 1157532867380150308) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195859) (lf 738675008666370074) (lf 67626341195859) (lf 67626341195859)) (lf 2105585)) (node (node (lf 1270046982769180699) (lf 7527055302971760164908) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8412670172896167502018) (lf 1062960573539254346) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1056857) (lf 945846089083928612) (lf 1056857) (lf 1056857)) (lf 3227955)) (node (node (lf 12215238824) (lf 8855355991966666555450) (lf 12215238824) (lf 12215238824)) (node (lf 114912724082885) (lf 909801896485994504) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 107760059269188) (lf 139104127639757) (lf 139104127639757)) (lf 3309941))) (node (node (node (lf 1122313) (lf 6862900447727854010392) (lf 1122313) (lf 1122313)) (node (lf 12416639127) (lf 738668412871671822) (lf 12416639127) (lf 12416639127)) (node (lf 14564368581) (lf 9003074035555431710734) (lf 14564368581) (lf 14564368581)) (lf 1702428837122097210)) (node (node (lf 7674638256168252850312) (lf 9372062967922403770396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325103) (lf 1125990077601628196) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855819) (lf 8707755000186771390490) (lf 138003407855819) (lf 138003407855819)) (lf 3383707)) (node (node (lf 4093878299) (lf 9371783753541599313964) (lf 4093878299) (lf 4093878299)) (node (lf 117661167575234) (lf 1126015366369067090) (lf 117661167575234) (lf 117661167575234)) (node (lf 2105553) (lf 107759522054194) (lf 2105553) (lf 2105553)) (lf 3227973)) (node (node (lf 11342749833) (lf 9371873840927309676616) (lf 11342749833) (lf 11342749833)) (node (lf 61028197523471) (lf 891787500392595464) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574767) (lf 9003074066341757288518) (lf 69826572574767) (lf 69826572574767)) (lf 3391869))) (node (node (node (lf 900803498022609028) (lf 6641539521041959993372) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12416622745) (lf 1125988427059118094) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 9224110709665224228886) (lf 122609976631495) (lf 122609976631495)) (lf 68727732084845)) (node (node (lf 1237015) (lf 8043600158137004769310) (lf 1237015) (lf 1237015)) (node (lf 1564833) (lf 891820489163980868) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 1098962979393536026) (lf 6241820701) (lf 6241820701)) (lf 3424537)) (node (node (lf 87421577519247) (lf 9371927868729675431980) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027399365) (lf 141304022384758) (lf 14027399365) (lf 14027399365)) (node (lf 15906676901) (lf 1126015363751493682) (lf 15906676901) (lf 15906676901)) (lf 3277139)) (node (node (lf 1062952877965025444) (lf 9372026966613175435342) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7583965263) (lf 74774710435848) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 1062960570653573194) (lf 16846315731) (lf 16846315731)) (lf 981891933633462330))) (node (node (node (lf 1207006484530069508) (lf 7895981168451274506268) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 137451705696443) (lf 1157533966220705818) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901705) (lf 909809595483504662) (lf 8120901705) (lf 8120901705)) (lf 2089087)) (node (node (lf 117658348617879) (lf 8855364983772758523934) (lf 117658348617879) (lf 117658348617879)) (node (lf 1728707) (lf 1157536168196784198) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 882795694837497892) (lf 6375989279) (lf 6375989279)) (lf 3178789)) (node (node (lf 1319057) (lf 9372026952319524274228) (lf 1319057) (lf 1319057)) (node (lf 129206375243915) (lf 6051225685288554807304) (lf 129206375243915) (lf 129206375243915)) (node (lf 136355549610152) (lf 9224263857341322543172) (lf 136355549610152) (lf 136355549610152)) (lf 3490145)) (node (node (lf 7583703087) (lf 9372081032898448162936) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 738668407570071566) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 1126029657402949740) (lf 139104664330421) (lf 139104664330421)) (lf 7526983229984559317008)))) (node (node (node (node (lf 1122437) (lf 7600977371862391160848) (lf 1122437) (lf 1122437)) (node (lf 1482805) (lf 1157540562082611208) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230546) (lf 882783600209592334) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 113643749955258445950812216)) (node (node (lf 927837190414786698) (lf 9297996768450533867548) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16980091053) (lf 1157533966891794468) (lf 16980091053) (lf 16980091053)) (node (lf 67626072629275) (lf 882790193923768346) (lf 67626072629275) (lf 67626072629275)) (lf 3227907)) (node (node (lf 87421711769739) (lf 6862999537914772619308) (lf 87421711769739) (lf 87421711769739)) (node (lf 8412670172895966150788) (lf 1157559258209747018) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827037) (lf 9003074047650059616292) (lf 1827037) (lf 1827037)) (lf 3391797)) (node (node (lf 1384489) (lf 9371873833230728282170) (lf 1384489) (lf 1384489)) (node (lf 130306960629963) (lf 74774709944328) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 1126007667170394180) (lf 132507057627309) (lf 132507057627309)) (lf 3408249))) (node (node (node (lf 22541666230281) (lf 8043555118842196099096) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655833) (lf 1157532865903755278) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 78073245319182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139105067229403)) (node (node (lf 14295474329) (lf 6862963501421172195358) (lf 14295474329) (lf 14295474329)) (node (lf 12819292319) (lf 108862456250418) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675210) (lf 9224263834251578359834) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244301)) (node (node (lf 14832345243) (lf 8855355984270085161004) (lf 14832345243) (lf 14832345243)) (node (lf 48933166948361) (lf 141303082827884) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990885) (lf 1062958370958917682) (lf 1990885) (lf 1990885)) (lf 3342663)) (node (node (lf 19998818348) (lf 9298086866831360507980) (lf 19998818348) (lf 19998818348)) (node (lf 122609439695047) (lf 7748542312855034740744) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449731119) (lf 108859570896966) (lf 7449731119) (lf 7449731119)) (lf 3506557))) (node (node (node (lf 10403045515) (lf 7600770212876601507868) (lf 10403045515) (lf 10403045515)) (node (lf 1531963) (lf 1157554856673509398) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 82470754467862) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 114852675792889672658419804)) (node (node (lf 47832447000599) (lf 7896044219945569435678) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548449) (lf 1062957275004371012) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 909817289648783396) (lf 14832853197) (lf 14832853197)) (lf 3244315)) (node (node (lf 8191075032088930599054) (lf 9298276000423524368428) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14564270217) (lf 8707502788712033533960) (lf 14564270217) (lf 14564270217)) (node (lf 974959) (lf 1126029657402867762) (lf 974959) (lf 974959)) (lf 3424597)) (node (node (lf 1062952877965025444) (lf 9372026969911710318676) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436448785) (lf 6051207674188580175886) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 1098989367672602698) (lf 68727597867061) (lf 68727597867061)) (lf 6346364587667236257808))) (node (node (node (lf 43431850270727) (lf 6862972507520915324956) (lf 43431850270727) (lf 43431850270727)) (node (lf 137451705688218) (lf 1157540563290570778) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384969) (lf 1062931983351250966) (lf 14564384969) (lf 14564384969)) (lf 115457138711701987074490430)) (node (node (lf 10330573028833030774806) (lf 9150566932148176764958) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1459212463857270853) (lf 108859033698337) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587355) (lf 8707755005684329529380) (lf 17114587355) (lf 17114587355)) (lf 3326245)) (node (node (lf 1315079681447624741) (lf 9371846809433940754486) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8634004080183119200394) (lf 738665109035188232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 909834884787814468) (lf 16846250187) (lf 16846250187)) (lf 3244397)) (node (node (lf 7583703081) (lf 141303082745889) (lf 7583703081) (lf 7583703081)) (node (lf 185823237144659) (lf 7748371179367729233934) (lf 185823237144659) (lf 185823237144659)) (node (lf 9150688575524852891828) (lf 1126034055449460852) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 6420241635954756255760)))) (node (node (node (node (lf 1613957) (lf 9372026932528314974224) (lf 1613957) (lf 1613957)) (node (lf 11363716799950966136882) (lf 141296371875848) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14564368595) (lf 891790799464349710) (lf 14564368595) (lf 14564368595)) (lf 16712114361)) (node (node (lf 1140973577) (lf 8043699236229295472668) (lf 1140973577) (lf 1140973577)) (node (lf 4228341791) (lf 1062939682818326564) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439179) (lf 84670314594330) (lf 121510733439179) (lf 121510733439179)) (lf 3318163)) (node (node (lf 120407060603019) (lf 7379535393577343860780) (lf 120407060603019) (lf 120407060603019)) (node (lf 4899528711) (lf 1062964968028782625) (lf 4899528711) (lf 4899528711)) (node (lf 1826977) (lf 90167873224740) (lf 1826977) (lf 1826977)) (lf 3375425)) (node (node (lf 10920724719606218129416) (lf 9298140900131284402234) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1062963875027697860) (lf 7748515291257270468616) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9298240007368016167084) (lf 9002920943954426413126) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506553))) (node (node (node (lf 79791760533807327459983364) (lf 7896044216647034552344) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3825541145) (lf 1062938032275816462) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 693636813369327638) (lf 65426781003847) (lf 65426781003847)) (lf 138004481663163)) (node (node (lf 14295474309) (lf 8043555122140730982430) (lf 14295474309) (lf 14295474309)) (node (lf 516153) (lf 141303082745906) (lf 516153) (lf 516153)) (node (lf 9224362949183415074970) (lf 945840592062660634) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408145)) (node (node (lf 34636696870935) (lf 8855364991469339918380) (lf 34636696870935) (lf 34636696870935)) (node (lf 114912455614661) (lf 10805493870) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990851) (lf 1126008766681628722) (lf 1990851) (lf 1990851)) (lf 3195211)) (node (node (lf 3288703013) (lf 9372026965513663807564) (lf 3288703013) (lf 3288703013)) (node (lf 999913480378728646) (lf 909801899438981128) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 13577380161132323012656) (lf 1126008766682021958) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3539327))) (node (node (node (lf 1946296325) (lf 9150296715071022415900) (lf 1946296325) (lf 1946296325)) (node (lf 4228341787) (lf 141297311465494) (lf 4228341787) (lf 4228341787)) (node (lf 999917328870719638) (lf 7453367393773962166294) (lf 999917328870719638) (lf 999917328870719638)) (lf 114852675792886373586534460)) (node (node (lf 10256632915856673923078) (lf 9297996769550045495326) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 2105529) (lf 1098986072023400516) (lf 2105529) (lf 2105529)) (node (lf 16980353237) (lf 1098968476816916516) (lf 16980353237) (lf 16980353237)) (lf 3391773)) (node (node (lf 1318945) (lf 8855274920576303972398) (lf 1318945) (lf 1318945)) (node (lf 181424653697099) (lf 9224011622776840503304) (lf 181424653697099) (lf 181424653697099)) (node (lf 16712081609) (lf 134148338384946) (lf 16712081609) (lf 16712081609)) (lf 3391835)) (node (node (lf 7449600047) (lf 9372062999808240975958) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 8707538820807587446798) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768820) (lf 1098993765584846930) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 6420169578360718196752))) (node (node (node (lf 43433863667727) (lf 9371729701549977747484) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107771) (lf 141297579835418) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 1125982378402889750) (lf 16711885013) (lf 16711885013)) (lf 2105473)) (node (node (lf 14563877015) (lf 9372026940224896368670) (lf 14563877015) (lf 14563877015)) (node (lf 1459212463857246212) (lf 1157559257941311558) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114587343) (lf 9224263839749136498724) (lf 17114587343) (lf 17114587343)) (lf 3162411)) (node (node (lf 99517413531813) (lf 9371900852629469298742) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388921925) (lf 7748371176069194350600) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930605) (lf 9002956971651933814852) (lf 68727060930605) (lf 68727060930605)) (lf 3375473)) (node (node (lf 11879702673) (lf 1157507576733286408) (lf 11879702673) (lf 11879702673)) (node (lf 133605361377491) (lf 738668412133474318) (lf 133605361377491) (lf 133605361377491)) (lf 69827109511255) (lf 7895981161854204739600))))))
set_option maxRecDepth 524288 in
private def p27040 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e0419c83a4958b1a2434789850d1626242bf891d03161a344c382e305b2090411e890512d6260e0bf81d68f031a24346898712fe1a2c4c485d50d1e26141ea857f123a062c17182d90f0228842a285fb0f333b1c0eb47818d121a2c4c4868f130a0f542be8979031614bc292873986a60e921eac18b0d121a344c3868f130a1a2c4c4867f14360d4c3c083d50f061a9c3cc89830e7225fc2ea89f788d6186a39cc6890d1a261c0c58a1b13060d4c34789850f020f543c186a70df21ce423988390096067448249838482090c482804b10711ce60c58a1b06a61a2434789850f020f543c186a70f321b3c4fb868d130e1a2c4c4867f0c3618642eb873912d603e405d883887ab062c344868f130a19fc29785250b820f54444c3a512f11e060fb81f9120a01244064739819e062c344852b0a3a0d3457a845d088a260219cc18b0d121a3c4c2868b13120c044bc857d06a6286a0c5c543031615ec344868d130e1a3c4c2868b131219fc29585250a3a167456283390a121434232846b08de11cc4c0897f12ee20e418084370ba602dc44482870cbe11643d780fd0d4a3b0c3c0880d03f2170219ccac50d1e1a2c0c5859d0af61a243468987131219fc29585250a3a3b342e985d50bae25fc4b58437017603041788395060220e4444897702ca134c14383390d4a1b7c3d781330cba041425c8983092a125c58643398d121a3c4c283d90d1a261c12181650cfe14ac28e86cd0e721e5c07b83390c32033c222845913013b362bd86890d1a261c34789850d16262433f852f05ca0b8c766888909a60a1c765865f058e090412187af120a20e435287810b820f641ee8977101a012c0584ecd8d1e15ec344868d130e261433f8ecd0c361e5c3cc879f0d4a1a9c35587af0f061b4c768883902ca03ec0178ec3101a3b4e0fc83dd0b813b463458689131219fc05b80b512fe25ac2668ecf8506197a766c243047a20e405a896a9d970a1c269861b0cbe1e5c764c7b10f5d3b0e29782e505c602c2562cac51d831a3434785689ce31bd4399c7650e652b16347868b0316167c344868d130e26243e682df05b20b4475e85410b9e39c44b585d7158a3b0275ec5cd0a8125d63cd87b28dab1ab436a418b8a6a15ec344868d130e1a2c4c4867f1d7a05c400e897512d6062c2eb8283047a164411089790e32134435387b30cbd25d675e8ec30ae615d429a86890d1a261c347868b131214bc16c82d104de25d456285d512fe3b1474c85a71d8f05fc2b44ec58d1a1a3c2b34ec38a7614d4346868b044617ca760c26f12e93af629a8ebc958b2d2c1318ac49d7b1a2434689870d162624347852f0a4a0b8c16c81cd0b3e169c29d85750ace0e7418085f112fe175475e4ebf83862a8275ec68905c60b6455481cd0386247275dcb0907522d1275cc2631c593ade02b812a9d6b0fec3a7c0010e9e1df434d4eb3829e0492758c3850386027c3fd46b18f461ac2757c45106613ab602b80069d5712441fc4ea984c6084a753c68909fe14ca08fc4db023e04e2151c2a3046a0b22142c28504fe09ec439428590d20a1444b4ea59d161c8a74dc3e71d353a8e28e83c69d430b4428e815a823b04740034e858a2a3a1420c47178e2e088274fc16b051a0ab41734e939d2612e274ec54903113a6e18083589d330c0426e839c9d2f0d941e04e958e420b22749c403080a173c25e4005800a016c19783c09d230ba418a4e8f84c60852746c6ad0ee53a2e35387989d13145436f87b10ed13a1e26284e51d0d138e0b584e302713a1e23083f30a2a1054742c7691d071ec43aa476f8d561dbc28a47bb8f7a1eea363c7a50d8d3a0668984931a1539fe3d887169cfb04543a686d78f2a1b5a547ca8f151a0b9a73dc547062939e623584189cef15cc2d24e75886a0892101c203052205fc0e64ab1955e2ac41734e7382da397c29582e69ce305fc14882249cdf15cc2a185409cdb15cc2a04e6b85d6001a3a5c3fb0e961b1a734c77d0e09399e68485571a0939961be835e9cc70d7c709ce13037139860b684830205397e0b681029cbb0d8472dc7410e9939663b287aa9caf1e5435e432b85d60caa72ac37d06c119de34086769ca71ec436f4e5185921e143c387248b0f1a0c34385869c9f1d343d3c7950f4d0cc617583308eeb1e8c3ba4e4b8a92392a726c1b70dfe1a4c3ba858a8b0b1a4c3ba85849c97088c0c546c98efa1b22724c68f0d161a244e985af1399391e29782e505c602b270ece1d06c5391634f81ba8d2f1a5c0004e439c361b5a351c6a30e111a7e383869d80021a7c34e4e4186c638fe70981ba8d771e9435d4e3d88a203ca71dc01d000d1d2e3d2874a8e831e543a04703802a05f234cc70302f21a6437846f78d461bda717c68f0d1638ba71cce250dfd38de70687489c0b0004702817c9c6b084c71583f88ea31d943a84e338efa1d3a718c3430acd38be1ca859c9c5b0fec10a8e2b8ea21d943894e2996820ea45824e278e1a38963d186ee9c47087410946b58f461ad2710c68d0d1610ac2f84e1f8efa1c4270ec0010e82386e3ca86969c33181c4e84e17802a05e270ace0f05f5384e3838e118eca1d12707c73d1c1b1e8c3964e0b86020e6a704c17b1c0f0004702c6ef0f461a42701c7950e05380629e853b1bff11442044dfd88720fd26fdc257041d37e61ec81f70b7d) (q (ReplayFast.packedGroup 6 0x1dc436946ad80b2001a090c5d71d9d023e04781210a861e72286c68f0d1a1a2c2a585f10a76167a0f9c68f0d1a07ca283c0b50ecd138e29282e505b21e04063448f8a2a1056367879b0ed504862a1888882331ab43b1408f88161a34344852f05ca0b8c174801f0a9a0c5455a808f02ca059c4238821008e02c2047c68d0d122ad4295851d011e1414286846108da277c4238121020a1174344868d0d1e27ac33f852f05ca0b8c06780fd01d2039c058818b12022084152811882431a2455a868d011e11844ef846d108e143428282e90a9a26bc1ca85250a3a0b9416c8139115e048425c84bd07fe39b2090c68d0d1214ac28e89e508ba1a24346868f13d619fc29782e505c6033c07e80e901ce02c40c5890110420a94084811983f217040a4877f016b1ef4373408f8d1a1a2455a868f13d626bc1ca801f05e20ba4266867f0a5e147427180b5011e046428a408f935e0ba4178801f072a2ad4271852505ca0b64283808f02721052047c68d0d1214bc28e808f13ca048448084ef13a23ab41e041218242001a047c68d0d1214bc28e84e709d6274448083c1011e001a20ac4cd0d1a1a2433f85250a3a123c4f284b9097a0fc431184150cba25d43ab448f88161a34344867f0a3a0b941688e8709d6277c480815901ce031a08cc3cf077e274205ac4cd0d1a1a2433f852b0a4a14743b387690ed61abc35286a70dce1b7c3aa87af0d9e106420a865d0bb60fc43118971096e2794314849509220fcc24789ab026629cc4ef88af0232115c05a8901019e211c0a482bf01ed138e346868905b20a1c13f88af135604742714ab585e2133433f85d508d610643aa87570d4a1a9c3cb87b30cbe0b0c30d49af881626bc1748ab4935f150c354868b0d1e168c0c1868d0d1216742ba89af0baa176c4b8868f0d1a080c2b449af8a5e14741df86890a562bfc5708b3d162e0bcc1d489af0f3a0d6255ac54d12091e4e3d28792943715142f946a990721aa42a2879c93030fdc715821092ff14bc17282e3065a013c04480ac90730ba441c46a98d521bba4bccaf5164610fc59b46ef8a5614bc1ac8ed08d53060c347868d05d615142b4856706661aa455a86ef0b4e2b6419e891d8d1e1a2c344891d12fe27b2377c2e3032e15140c1868d0d161a2429782e50dde17cc2f88981042e088c20580b112f22a840ba806900ca1fa2377c1970306172c588821704461bbc4bcc2e305b2075c48e89788ddf286c59d8aa1001e05ec37786930e1a3aa2588c5cd0b9614ec346868b0672102c55f8a1b16462cec00782fd0e5a1a4c3a483f9090a12542488a7b1622016c1bc4abf871a060a55ac183157e0e3455a46a985c61a3c34582d90b461aa4738c22303992c362488eb8958b125475c4175802a05d473882fc937f2b8c1c18b1a930f1a3434580b7016a0ce24c2c68d0d161a244f7860713c12606346868b0be603042f8497f8b02256a4bcc68b0d1214bc17282e305b202c40eb882312ef01944ad491d8d1e1a2448e496b8d1e1a342b7491d8afa160c4aa48898d1e1a34297852b06b2159a41cc435130120361a983128f9b0bfc738817a8f3b1a3c34681ad0ad11b1635686c483070b8c2d3868903061a2c4e1868f137e0b640eb893d0afe3afa3c2c52f05ca0b8c02480b08b4f1a342a4868f034615a20c1c5a70d161a3c2d1868d0ae205fc0c185688b4f169c2b8854f034606222b8c68b0d1e15c42d1478385f61c5e73881788d531a3c346868b0a9617cc29d859c8bf71b7c3d886cc8beb1aa43c245a78d161a3c2fa85a38b4e14d42d145f5803a15c617182d903990cf617182d9039d0ce62fd85370be907ce2a1856683171a3c346868b0d1219fc4c48985130e0ce44bb83d908de1c5c41c81650486062c48e81f30afe17043c186a70d9e1f3407d418b8d121a344c3833903161a2c4c482e305b20cf42eb896b039e1a3c346818302fe15c219ec6890d1a261c38b8839048622243478985067225dc23783d903161a2c4c4867f0a5e149459a861b0afa1e744bc86a90e761f34562833c8f9b1a2438b8839067225dc01780391d86203238bc7cd0d121a344c3833912ee11bc0c5868b131219fc17182d9161a25fc05d896b050608f430d879703ae1a940b8871692ff1f34344868d130e1a2c4bf8988961b22243e686890d1e2614346898703161a2c4c4891d0afe2cd44bfc5d7017625aa444c68f0d1a0ce476647cd8d120ce43e68889003e39ea444c68b0d1226244bf868f130a0ce44bb818b0a5e149458688889da31a3c3468ecd8a8a159a586c57d05e62b624c0c551120b007c18b43398d1224144bc8339005e14bc17282e301622c344064905831614bc2928ec70d121a344c38981120a09040c5868b131219fc297852512fe175423584cd0c361e5c352875508322b1617883a493032b140c58ecd166a0df429785250aba3b1c19c833303161a24346868b0a5614742fd85f1042e173459b8b23157e084438686930e5a3b4456c834315ea115421f89809da3003c17d4ecd83161a2434689870d16262429785250baa25fc763c30107492b160c5852f0a4a0e94344868b13122b1434689870cfe0bc4180897f0baa11ac266861b0f2e1a943aa8418961b1a240c582e305b201940e9891c8f0304e41eac05b000d0ce60c586890d1e261434589890a5e14941ea857d12f2) (ReplayFast.packedGroup 6 0x19fc2ea89af028d030e344868f008e016c3e8800708161a2434782e305a20b6416f8045019e39cc422852f05ca02c440f80470932278c2588009018626c401c8a1700c60fe43a4801f0d26282c39682fe81871a34345852b0a4a0c1c21b80c31435126602280cf0d121a3c295851d05ca0b4424c84e709d613944e788ff13ba05741dc845c8d5f07342cf4499890a011c02d810506b61a2c344868f13da0a1c26981630fa214bc29282e305b204cc36e86e30d5e1aac3ae87b709320fc43b181d312aa001c00e801f074a04823c0c01f000d1d8e023805b0d161a2434789ed050e134c3e8868d13d619fc29585250af615d432f83790ba617541ca843713ad02860b180a08eab058c31180a1893a1d7435786dd0265011e1ad868f0d12011c4f186890d1e0b4428e8045019e0b940ac88ff09d6042434589ed050e134c0b182d902661b74357875d093a188c3148271134d011e34586890d1e27b414384d302c619fc2978525008e1d54422882102662a0c37186a90d561edc32f80a10ec51d56344868f05a2147402280cf05ca056447f80d303160b7c16882328ae31d5c20b40478d121a3c168851d008a033c172815911fe0b640a08107134e15c44eb80470c4609ca2b8c6890d1e0b4428e8045019e0b940ac88ff0472211409e8821017215c402c836d0d5229222b8c6890d1e0a963e8800684731a2434782d10a3a011406782e502b223fc29580d513ba0ff422c40478d161a2434789ed050e134c0b1868d13d619fc29782e505c61754235865b0f5e1ecc35286a70d9a1da43ab851508320e240c18365139e0f441e6881f136202c43c28047005e2424422824101f5048616c82e3039a1a3c34581830b46247475f40a1850e134c33f85250a3a174c2a889d10f010116344868f05c60b640508045039a2552022c68b0d121a3c4f684d3008a1a9433f868d13d61ebc2b8857b024225bc143865f0baa275c06182390fa214bc17282e3037a018440f80ad000e0a94184877e8ae315c4344868f05b20b8c05081d7039225522b8c6890d1e0b6417180a103ae3afc4aa423981421a3c34482e305b2060c11c81d700d2255211cc5710143011435287af0dbe1a2c344868f13da0a1c269867f0eaa15ec2a7865d014216742ba86230d161a2434789ed050e134c0b185250a3a0b64168813304de04144d384bd12e9028634786890d1627b434689eb050e011435287af09a619fc3aa857b0cbe17544eb8239014200643e8830114e51d5611c80450d4a1d5434586890d1e27b4269868d13d614bc292896b074a0bc418089d70baa39e24b5c1830d1e1a2417182d900d2074c4aa45058aaa0c52232c57b0a5e149417182d900b6074c15fc3a1123a060a152c68b0d121a3c4f6828709a619fc29785250a3a0b64168805700b20e842bd859f0cba15cc25e8273135508e605081af12d508862eb823d0441028634586890d1e27b434689eb0a5e0b9417180b1103e08e42eb896f00c225540bf896b0d121a3c02286a5028e02844eb42398d1e1a2402286a5028e275c3d786df0d1627b414384d30cfe196c32f857b0c461a24347852f05c60b94058881f0d1627b414384d302c6149428e813300c604140c183a5086a10a425d8b29092a278a0a3c6890d1e14bc17182e50162207c3d787550d1627b414384d30d1a27ac33f85250baa11ac32f857b0832018c17883a503050286344868f0a5e0b8c17280b1103e028418080e980c6060a050c5490d121a3c29782e305ca02c440f80450d4a1ebc34589ed09a61a344f5867f0a4a15a4030806312aa060c0bf83a512de15ec09040458d121a3c0b1868d13d61b34022884508e6090c07b40458d121a3c050896f0f2e1a344f582e305be0b6416880451ce6208405d8a5b13ae11ac15282411212012c76840458d121a34347852f05ca0b8c074881f01620114023856e81d31a24346868f13d603a44ee84650ed21ba434589ed09a6058c33f8147057e08e40c580e511fe13b428a80a30299051e3cb86890d1e1a344f580e913ba119428287210d1627b414381630cfe0b6416882c91042185c303818b01ca23fc14f89a704da04140a34505858e0a96344868d0d1e27ac33f88210c3503a6344868f014225bc3cb868d13d619fc074818b0472208405d89f713ad028639086e90d9a1a2c344868f13da0a1c0b1868d13d619fc29782e505c6175c11e89e5108a2ad4282846508d611bc4ee89d713622c4407380e911fe062c15282c9029a01cc05680a1103d2c4634786890fa2296c05c86a9058310d453940a18d1e1a2429582df058207d40508909029a012c47f80e71cbd2ad6344868f0d1a27ac11e868b13da175c3cb867f0c35051e3b486e90d161a2434789ed09a6058c34689eb0cfe14bc17282e30c0e062c07288ff09da14540a38073014602b440f4a738efe001a4f2c23d02c611cc07b49d18d1a1a2c21385cd0be11b3e3cd86ce8e471c8c16449af8d4a1e5c30d49ab934e25d631489e292e3151c2b349019d4a0b22360c6cf0f361b02457c9d7018225ba423c52f0a4a1aa4710854b0aa20e6a410c68b0d121a3c4f6868d13d617542eb89d7017625ba38dc7bd0e351e0625d86230cb51dfe34786890a5e149417282e305b20e741b6805900b60da44f180ad02723a844e7881f115a23fc03d810914551d8e2bd83a48dcf))) (q (q (ReplayFast.packedGroup 6 0x12e34586890fa614bc292857b00960e9445880631385012617182d10d121a2c29782e5009202bc411851d078e07a4349404b85ca149416c813908ca001a024c68b0d121a344f786ab01d21aac024835303ee1a243458e471046059c017819d0ee21b0c053850d0f161cac37e86d30d1a27bc36e890b0096212423980fa8a1b011434586890cfe14bc29285bf0b821aa42bd850d15a11b760cb868f0d1a1a2c344852f0a4a0b8c16c819f02e215a42a183a503ae09064bb89c2833b1a2434586ab009200bc34689ef0df606b44858241033907de3458689008a0b9429782e307ba02b44114049808a1a2c34481f703f2242c02488228d531a2c344852f0a3a0ebc35446ab8d1a1a3c0d6856e8d530f1c4e946938d161a244e9804512d216c4345868913a625a403e8a448b7b1dc4361450d871a0e944e142a580c2256a074c2410486242c0258848808f151415286a901d2011c00b868b0d121f4c21a835306290ce621a801f0629011e15280470d121a2c35487d3008a1a3433f852b0a4a147437782f10d2610d400f89d90a1a17c42e5845513c225e419c89e707e627d474385bd164d0ce625b836d000d0a96354852f0a4a0ce421a839d074a164415280470d550a96345868905ca149428e82d905a201641b6805b04da056c09c89ad0c8e0a9445843398d1a1a2c17182d91ce20ce2355c68b0d121f4c003801f002e1bba353c5450a81030e34586890fa6001a023c2eb008e030c354878101d11a9622880ee81d314bc292839d074a15d407446938aa22742271c68b0d12261427189e08187011c17582e305b2030a2fdc7710dc5138e06b8a5e89333b24390446b86160e921b7c5510a81088611088ab1132043443142218442238408489a0860f0bac2a042c185d617346ff40bd817a099c1308acc857f043454442a58d12088405eca8904c629a2023c0bd00b2011a074c68f0d160b0205ec52505b20b9407481390d1e1a2c29782e305a202b408f805d017a0db41b4836f03d20afc15282c18a96167a15fc52505b20b9409c80450d161a2415f88b10afe21d215fc2e51d4214bc17180ad008a1a2c34482bf0afe018441142bf808a1a244a189151186253c2d8810914fd0a9617182d103d214bc17280ad0d12290459981e1101221fc0308914817b1a3c34581830b4602f211cce510b810886085810711f5047e17182d9023b169c0e6411b84ce06e2074c05b008d02f634482e305b2074c047c08f0fd201a4402408f80c6019443a40478d1a1a2c297852505c60b6435483a1073a10d419c8e710a19011634786890a5e149417282e305b21f4402288ad0272011c00b80bd130e1aa4047800700ae1dfc05680c1868a013a047c2d90a4a0b94344868f008a22b405e86a9008e005c09c868b13da1f44297800708ca016c3bf83a1086a023c4eb40bd85b2149417286890d1e01144568047002e03a409c868b13da1f44003811d08ca047c4d38b3513c618a45a585730c8d011e08d80470d121a3c02288ad0d161f4434680bd01820b0419c40c18d121a3c02288ad05b2149405e8987008e1f4429782e30182088c27183a1039a143205ec68d0d1602f405f83388237011c344868f0a5e0b8c17280b1103e03a429282d9008a22b409c87d10a56288404f8a4900ae08844228039136208e400f839d074a0d642ba83b906f6046c04a42398d121a3c172852505b20114456813900ae0a92110c6890d1e011445687d10441011e344868f0a5e0b8c17280b1103e03a429282d9008a22b409c87d10d52288404f8a49008e015c4848037108a0886059800681d31a243478045115a1a2c4f6868d13d617542eb88ae808f1a24347852f05c60b94058881f008e0b642928045115a1aa409c868b13da1f4434689eb040625bc2eb8a21013e292402b80c3800e00740e6404783061a3c344806512a90116344868f0a5e0b9417182210162207c07486890d1a1a3c4f582e305a20b6416f8045019e08847398845048611cc29782e50162207c023868b13da0a1c26982bf0baa275c11c8e99136200e406142bf8a5e011c29283a10af61a24346868f13d60b8c16882d905be011406782211ce6211412184730d1627b433f8eca84431a24347802f08d6275c11088450d1627b4269828704721a344f58473060d030e0b180c2844308e4023868b0d121a3c4f6828709a6058c34689eb0cfe14bc29282e305b2208405d896f02661b8437186a70d561c643db82210cbe05c42bd81d7057d08e60238045019e1a3c344852f0a4a147417282d1020a056447f81070212269c4f184bd097218f411c88451042211c2148ae1162e0e741c2818288d7011c02280cf0d161a2434789ed050e134c34689eb0cfe149428e82e505a217542358499020a056447f810913c612f425c862307e2196c3d985718d4e15c224cc6890d1a1a3c4f5846b0d1627b42ea8047050e134c0b1867f0a5e149409986e10dc61a9c35587570f6e106432f82f1073a2afa183c1630486030e07d85fb0265011e344868f0186011c02d87d1028f005c00340c38d1e1a240238105028e275c061868d13d60b8c16882d905be01140678e73108a090c239849913c612c425a868b13da0a1c26981630cfe04cc36f86a50f2e186c2e985d0828f1a24346868f13d60b8c16882d905be01140678e73108a090c239868b13da) (ReplayFast.packedGroup 6 0x1d763de875c8db31df436c476d8f2a1dda35bc7950d6d1ace3d286b28ed71e8c3c645158ee614523b4c76d0a291d9e3b585148e4f1da428a47258ece1452164c72705911a4639282c880031a4400046a18d42000234ac695000105260b08148829705840a540a782ce029a0a6c1610299105627a841488cb1a24232433b82de0cea282c0210a090a8e17482a284830ba4120481f803a392a090c4cb024120363438ed2900f0ba448247e987ce3a623e9c2e91cf51f462df8e48816305bc05840ab82de02aa057c16f015d0c4e1748312815b05bc056413982d604e21bbc2ed06ed05760b4815c82b305a40ac45c98d1e1722188c2e906210c5e1748316880b0bbc202440385de100a200c2ef08011ebe3438df8861f0ba4187432f85d60cba196c2eb0659101e177840688130bbc204437385da0dca1bdc2ed06f50dd6176837486f30bb41bc479b8aea38ba336c68b0cd919f6344867c8c431a34310415782d2055a0adc16902b519ee344867a8cf31a2433c466b8d1619aa334c68b0cd1199e3458666854b0ba415246f98f361be23d4c2150e2206e2394c2c90a2a3a34394479788160fda38fc71f05911dfe164872b0e511d8e10a81bb0e2339a4388475b829e0252361c14f1d6d0f2602b86c287870f2428d83c28d53149428e82d905a212f413886a88e8b1e7444447098a8615143848af48c03089c10a418b83161a3434486008d5f18c472c87448d371a6c00046a98d521af435747578ab22d12357c68b0d121aba39dc09f0105183605980ec83171a34344860d1c32062a306c5ff0c1a25f2396c4b106f51c863458689095e190238cc77d0f5102e600380b901dd180630089c68e2f12d432046fd8e2e1bf457e4717875a0ebc57747098c9e2bfa37ec3ab162911ae297852508d51bbe33886308ddb15f40c146e3892e0d8a300c97b0c022712370c6311c9e0fea36fc14f01e51b762df868f0d12264c2d789968da71c24318871d0f591b464af862712cd1b0e0a7809a8d7b18ac314802e8d5f1aa44e5862713911aae59983a915e91aa634586891322265c31289948d27244c2d689108cff248430ac86900c61fe22f6c1c9166517964938627129916fe2dc85b1008914f653f84971689143653f82671689141e403881700fe1fba27bc1830d1e1a2c4da85ad126615fc4db44e3827a00a404280011c361af224cc163047e03ea237c5e50bda1502232c4f70cf9111e08080ca882b0f7c74b43d987ce135c29943398a7a14d419c433d8d0e16fa19dc3ed01590c5634582510bd21882172c2870cb90a9600d854710190a8e2a683128483153418b41f788ee13e41f08532833b1454283814c82070a0c34181eb0b060a8c24c81028243058c13e810b026504660a4849b02321bb208ec46701aa03da08bc01d1d39040e34184cd0bb6197a073c0011c86043a061c5cd05de10ac203404b848611cc28a841501ed00be07380170a4a14bc0258103073a00bc02c80c2820700bc073868b0d121f4c172852505c60b644e1810303a6256c0908069003222c4756813882071a2c073868f05c60b642d181cd0a9e06bc76040e78d161a24172852f05c60b64058882301ce045c08181d2822f1a24345824082071a2c07382e30d1e0b6408e85a281cf14bc171804b0d161a3c29282d9073a0e942ba854301cb169c357404b8d121a2c292802f003e030c02b82d905ca04e4458852f05c61a3434780e50162208c030895b00c6270c02385470a56012c2b48e9b04060332072c54706a6159a025c5471d89012618883150a9a0e82017c049005e011e347868d068625c2017c0490d161a24172852f05c6011c41180af005e0d340fb4047808e012c20585a701ca28c451b80150d161a2400b80b9017e27f442488b1007200dc030871705f9011e02380e51492169c34586890d1a27bc16f82d913b21764112897280971a2c34480e501ce240c3e9804b1482001c07285a70d161a24172852f0a4a0b640818139145622c4084806313ce270c1b6839c82071a3c345852f0a4a0b8c16c805b01d307341ce85a281cf169c34586890fa60b9428e82e305b20b440ad8007022e22c40e682a481cb0124345868905ca14bc29582e305be06741a680af104603a4081833b01ce03944c48985013e289219dc68b0d12240c0ce80490a5e0b8c172834d015e208c03d89d30652169c16f852b01d2040c079807912d2011c16c818d044a242c76089730a860cec05b833d054a22c219dc5a70d121a2c023868d13de27642ec8aa902e60cf44ad40e985c601240ce834d0d121a2c29782e5015e208c1a1833b013e03a219dc68b0d121a344f7884908e6090c024819d069a14bc17182e5015e208c0b383190a3a0b441f8833b019e114475780f713c203bc365815b0f7a1d6c22384e513ce12c41e2433b8d121a2c29782e305ca01240ce834d015e208c28e82d102ba240c03c807b12d2274c19489e101aa138c4ff8989006e0634485419d833a07de346868f00921a2c344856f008a26cc1ec89ef08de0c6419d873b0f0e1b4402382e50a56147416f82d103ee05744818161035a28840818a251092185407d41f78d1a1a3c02485670a8e1a2c34487d3065e1144074801701fa25fc003419d8d161a24172852f05c600bc057809f104503a6505804714421a2c344852b0a4a285c21b841313b1)) (q (ReplayFast.packedGroup 6 0x2b6c56e842b084a107c48889dd068e0cb419783e3076a11442b78c1318c6065c01489e19c0e05e24eec4a90a66113c1e649d9856a07a24ebc1c500221e1c4e9c5cf080a101c224848506c20d8c1c183a715b62b741968347095105de0e2854712fe0d0c224832d074e05dc1be8429061d27463248643057211924e7c64b0c820a3c3364699801a1a62488c24b0c4124161a3832c867308ac10a412182420ce468747938a8e0d0c3c9832c8673071419c8d7d070600542ad89051b490ce619c8ddf0ab636941a1832d074e07146a58387043a24441af433986de156c6d283430671244639e87430e8e389470f86a30422084c0db81d91221272e37889c99c0606e24e3c1b90e22084a4e2c407080a11dc1a784a89387101c18784851ca926ce2e78347069612a41e68407089e108c299411989d604624d8c485080e25ee205897192e20bfa4a7c4b3080d1ec621284068f5f1c1c3998e1105f61e563d8835e89531284254853282ef151c1af873d1c4a1dd42c585890c9a16ec2b58567032e09540bb8621042e109c2fc4793874e399418945878c9219b4165867c890f109c20243cd8b9e1022090c55702410f260d5819082430f243ca8793079a156c090440d87ee1d343a487411c1a0d7c3d882f68243048467c43d19cba0fea090c7af074e0cb4199801305f61cbc701874106c2121c24687311c661db435b83f7081a0724038806f0b0e06e40b1812107a23a22403c97105f51ebe1af87431c661cf470683f707f61034208848d00260bec1af873d0eea1ad40e4807100de161c731816302420f6c74443cd8aae0f341e48cec8f2f06ac11781928f2b155c21f83c919f21e4c1e6843906620e9c1af87470d460cbc1f086030af60d6c0e4839f036e07640c881a70aca074449c47938aae0f241e6838319d90f362ab83cc87d30fa42e4473f87c61722337c3630c23396c1fc43cd83920f341e4855b19f10f361e68343065a0e9c1c3835f1cc61cfc39e87430e8e095c3c987751c661a8c0db81d9032a089c2a385890b1616ec32685670c261844337897b0c890f361e48439087e25fc67c43c98aae07143cb855b0792201c3c38d6915f62bdc1c187950f5e0f341b081b7091a121c0ec8191032e06b43858baf0dea1ae4399807100de0bec09083d1066e3a22481c1a70321201e00a8d6887931e5c40381c5070e00443c3884706c20d7c24283a706620cb4199834d08ee0d1c481889907e22b746528ba30f4a304c02b83c908b213f4455c8ab01350f2602b822f01d60f24361812503ca3a7a489c02518c522be0118bda9113172c3534807887e201c0e28d6915f62bdc00a83cd0f0e06dc48981d90e6a1bdc4a74807870e10e40e28331065e0e9c1a6879506be1e1c0068ba28f2f0e1c45781c50af6156c3cb8d390ab61e5c44c8cb100221e1c1b084851112151c1ad83f7081626c4634822b0f46085c00f80cd100e1f4c09b834f074126c64d88227032a064c0ec8197036e38e438547978a8e0d0c19683a706be1d0c3c38e3300121e5a457c1c5088610fc21c897f18d2183c4578cb100221e1c1b084851a7226c600887a30f52087412b8db50d860dbc19c8c1b06a61e945d748af915e34e24d7c74f07ed26b620583f8879b00541c187070dfe1ccc7088e250eea0bfc17d83cd06bd1ebe00a8383038a06e473187070dfe1ccc7088e250eea0bfc17d83cd86c205e42c4840d08220f343d7848d02c926ae35181b6934f006c1a28e90932f0cfc196464786860cb2322c6470a7619124cac01f0621264e0f081b69323102c71983f69313003443f4987887225fa4c2c6eb059125fe1a1832e92fb11e4310497b890a0fea4bcc257024525de17485470a8125d607e801700a525ce707835e92e3383400047978f2e3a424b7c0230d4125ae15a82e692d3008c34e49678d3a1c4c108495b8d421d1c1af426b848e08ca134c26904d60b9a4aac09f00dd253e0c881970e1525360068178923b089c0ca49138706005417f83f306c12446113820d031e065c0bb490b86c6242621c83a7066124163ca83a7065a0ccc481c2fb11ff1cbc39a8e0311631bdc3be48af84c2208430787a8915b015c0a783c9115702540f280b09133124c72e872a91131d343a48e031c4a1df243fc0250d3921d635c87069093089c423c19503261a660ec81970d3121163d1817d044e1bc40ca8e03104707640db482189261cac130874d1c5a380c11381bb0f7b07640ca47b186660e9c19646998d3206da3d2c023013e002c34b86b700dd1e8e1088e2702f91e560e28383002a1e1c1af478d84c21ea23c3c73d0e8e3894351877d82f21dde0db8773832e07640c8470b802205e21b7c2e90b960dba348c41307ed078e0f1870b0d211dc61fb8e3705fd1d961c3835e8e5b124c1308363042a1c543a3472b89260fea0b2c5f50ed104660b0811880930ba4024404b82ca012a354c6230d51001602b80048e3b016c396449988da1262223c017088d04760b2811c85cb1a0c172461b8d0a186a30cc6850c3104ce0b181328ceb1a0433a46178d0a185a32cc6830cb1170634385c081f7059407d40f782ca03da07cc16501f1196e341865a8cbf1a0c32f46578d06195a32ec6830cb91b9639586e48dd71dc437546a18e3a1a8238ac71d0e291b6e3b286da8d731d9435c470b8f0e1c2a3afc7b10ebd) (ReplayFast.packedGroup 6 0xb64168801d002e02fc0eb80b104e61d1405e867e8eaf039417182df05b20b4459d81c515611d160e48ebe8dfb006407446bd88720fea354c01505fd07ce345868903e514f671f835e83e71904321848504ae3902074c1a1030d0396072833303e50396347868b05c60b6429e854d01ca14f402380e9178a062e2ad855715f903a6346868f0a7a15342b480e905c6011c168818d0d7a2574297851d077e07a42b383530d52062c5a0855916091aa6297852b0a3a117445686a88d7b14f402385730eae2c2229ec5430e8a377c1be86fd0d1a1a3c2a185690b4e159c1a6819712ba1a2c50281bd0b3e15cc29e801505f61cbc701874116461af46fc4a0581d207643c18a05001e06dc6ffc2fb1c1a1bfa3c1c0150f05377e346868f0a8615a42d381970d16168c0de8ddf0df937e658d85571629377e07481d9036e1bfc7128e170a791bf637e8ae2935726ac1af46bd81d20764347868b036e06ec0de86bd1caa168a5e2c95d1c522c6a390c5cf0e4129865308a8909c6294229ec53d154925762ba868f0d16047c4ae46d38da606ea5a2c7190e092ca6119819296471e6c5a240e98a8603a237ec55715b914f62ab8aac81d303a42ba86fd060e14f258bc41307e92c462a7854092bb150c2cf40e992ba169c0744aff84c62b02368c68f0d161b4257dcec90e4d272624883fa8b5716d42d5804492c327243a6495d808e14f23c2c95d0d1e1a243c2896095df155c5964943965a19c4598479b8aae2d3a3c2c5ad12bd1bf629b868b0d1e14ec08f859e8a7b1e6c4a18b150d1a1a3c2a185690ace14bc28e83bf0d16149417182d905a2169c5528aef0dfa29143c281cd0386025c2cf80570ae614f428684bd04e6249a577c9430b4e2a942a1879b162a1a343478569032e0b8c16c81cd0d1e1a2c2d1837d06be1cf40e18e250e15250e3cd852f0a3a0efc17182d90b4e0734349855903862a5a48ac55915dd1a4e34786890d2503a6347868b0a5e149417182d901d11a4e2d78693122916be2df868f0d1224fc2d789428f371e6c2ba868f0d1a1a2c297852b05c60b642a185670b3e15a41ac81af03992b8613187a88f3715343cd4ad18bae2cf2566c57506ed17060fc83dd0f12170255fc4d509792ad629a834b065e11e42b34aa98356064a551c2010b9107f60f481fd032529fe15d815a929f173c4a74a77866615aa52fc1ff016125ae0ec891c92270ad4119479382a6079c04d45058aae00ca273c65b1d923a52019c0330242139c010801900121e4c2ad89130a0a34e2489cba315ba2b6c6b481c913ba275c0ec8c63036e009434f41ef87060bfc1b0840b090a101a019c12109ce008400c80090f26156c0f78d69175e27741c181c903b206dc38386b90e661a74037803305f507be0f782610392068c3d4876d844e064a0f7c1ef0a0b0e0c3d781c90a0907be1f8862317462b7456d81ef13ae244c34b47618d3e06e22c4c1a30325139e273812114be25ac1c381c900261ebc282c1b703b22772273c1210f2615ec1ad850514bd07be3b687411c0607241c3835f03de0d8224dc1a313ba064c1e7c1d9044e1d8a0f7c4e7036e162c2c484c903de0f3c24d833d0bea1d824b5c54915ba068c0c3896b031114162a482ef0c8e0d0c282831308420f7c1d04a7589660f32510c2ef1d59285e34d86d902211e4e0908a170f262882539c29103f60b9a510c1c90af60d6c2ad8da5144235f41c181b70dfe1ebc3ba800f0b1229cc5e24a2193ba068c0c982b50a920084510818703f607a2539c5bb13f9296e53b8a7505cd1e4e50b855b0242007452d81a30f2529a60e481b68f271e4c2a48ec1030e06240de81b712d60e0c00987ae92d70a4456d89dd032607ec4b5479380421e4c52fc55b14b7152457c8afd034627740c38189032607ec148896b848a25aa51bc69f036d103622a80ee85ef0bdc397874106be0e9c2068330946308142e44a2b81da11ec22a4a259d16186a510c54905d600843238343076a141418984dd074126461f1832c8f270bac010897f0f260d0c21c87431322141250dc74106c1285e0ec89dd0241282e096807085ef0bdc199832f081b10e420649ff839201ba4fec549035e0d342b549ef87ee27b61998439065d27760d1819093a70f7c1e249ab93561d1a300c601032905de13087628243155c0bb81210ab633e45528aa30af62774676838313a627bc29a89ed17060d340d6832d032227de2b589f584021cfa4f6c40b15462a944eb89ed189527be5518aa513ba274c20589d7189633b42e782ef0af622244f78b83069a06b4196832f0322064c27c83fd056a19f43258641051e137c33649ef870627b6012800f12e1274e5518aa513ae312c67688b113a60d1c3a38741065a0ed41f289eb17f62e0c01481ad0d42002402849d788a23abc19783e113ad27762a3897f0686112419689ed0842109c4ee83e30ad6159c0d5862093db22c41ef830e93d7003c012869693cf0e0c17f49e583b206ea4ebc32f079a0d2c25449c58d2e201c3a087949387085447fce1f0d3522c62e78407080a112425441778242156c0e285cf02ee22c46b48383002a1e1c1b08485080e102c47f82fe9163156c2148afd15f222c43c385470b9e27144e148b1801200343e98353175d05de0e285cf02ee275c2058011108e27940e2838305fe1ebc458873493cb)))) (q (q (ReplayFast.packedGroup 6 0x1a3c346852f0a4a151c1cd84f70a8a15bc2d580450b5a26ec4da8329137217fc5a3864f03e62d3a2d6c0bd0aae26fa2d5c52f017a1494072839b0afa16a40c144f788d602f42ab8b1a83e714d429b85ab03e50c0e2a38302861b005417d43038a5e02f429280e507361c7423584f7061a0c0a27bc5b3005d0c362d686ec860716cc02241b58e3a152405e846b0a6e14d4345868909ee1904321848504ae0c0c2df8309038a06d43838e11122a0d842d986d086132a6c1d48a968607152416c82e301ca073c05e852f0a3a0efc38e868f0d1614941848941139a160418189b68613152416c82e301ca073c05e852f0a3a0efc38e846b0a4a0c342a482d905c603940e780bd0a5e14741df871d08d61a3c292893f0afa0c2227bc0bd08d624542a482d905c603940e7871d08d61a3c34584f707523aec54b81c50e1200bc2d6895289ef152416c82e301ca073c05e852f0a3a0efc38e846b0a4a1d5c2d787d1061b160c184c4f706070e6c186830306121f4a3abc54905b20b8c07281cf017a14bc28e83bf0e3a1a3c34587790eae250449f857d13551de605e852f0a3a0efc38e854908d60b6417180e5039e156454b868b0ab21c240e289408e3b0394491846a8e2f104c17e452b9c3e0842286ce1306c111ae2a3868f0d1a14bc05e852501ca0e6c58a8b3315ba0e0c0c185490d160b8c16c8b410bfa27044dd857f039e24e205ec90d0e2e1c74286846b017a1a3429585250a8e151456e8437167a104c4a347178a1a11ac38b871d017a1a2c29585250a8e15142a48add086e2cf45528413002a0fdc4a487490bae38940be471d81ca11ac38e8b328e2f03942358b330e2e1c760e2854915491c5e2358b410c0611ac344868d168218244ac46dd966e0714556450d88d602f4593446b88d6072428645ed81ca14bc2928547074911ae235850d017a188c2f686d1128619c4347868b0a5614942a28b470c9e151c5718437082616a44ea46d1808a15f401745ed8aae2cb42f68545168d17b6327858b0ef21ccc2a3854915c62ab400a841305fd11ae07282e305b2169c2a381cf0d121a2c29b853508d6190405e85a70eae15145738b310d1e1a242958525169610dc209894b0b522512235c46b090a143405e85370a6a1a2c34485250a3a12ec3218aef04ae155c2a28b470a8e15245718aad082607144b083f888d711ac3cd45d980b2026a286c0e5124511ae29b85350d161a2438b42bf8ce21b8205ec53501ca1a2428e82d905a21c842ec86dd0a1a02f452b8b3b11ae05641398a7b04ce0afc1dc8b370bda19c409e88e0857f039405e8a050a1902f629a853701ca14bc29280bd0962233449240bd8a1a0afc2d485350e420afc05e82d105b209cc072868905c600bc2bf81d3125d02f629a872101790afe235850d0dba14d439082d905a2235c13982bf06e20d9438e86d11182099c2ac8a6e9183235c36e82bf06e21b4429a87211612156428646d18a6a1c8416882d904e6011428686dd074e176429c82e3077207a42f681e1000e1b440048a608e3b0394347868b05c60b644d2898f0b061c7449442bf918214d439082d105b2235c13980450a1a1b7434782e3077207a42f681e10da2257c15f8964918314dc20485d90a56147422e446b918a14d439080e50d160b8c16c846b11ae2a242a285491506073c532864f038a2302235c5d90a6e14d4072851d05a205740ac84b1124a28842358406918b176429a87210d12147416c82d1020a056413988c5017a2382462c5350e420b4416c810504e6176428e81590a1a1a3c34588c50b5223f446d86270ab22c22462c5350e420b4416c810504e6176428e81590a1a1b7417183b903d217b40f088c504ce1e6a491c557166d235e29a88d7124917b60728a4114a22934338802f0c9e1514524450d85c60b6407281d30a6a1c8416888d7124a09cc347868b0a1a2ccc2f68922924b016c258837891af14bc29280e50a6e1b741b288cd880e0c241d240d791ae233406b882e922f1894470490d81ca0b8c16c871d8a92073a36ec5350e4214e416c82d10e3a09cc2ec851d05a214d429c871d02b21c84072852f05c60b6436e855503ae1d1400f800700b207a4056890d0d26143236ec6dd0a6a1c8429c871d0a1a0b4429a80e50a5e149417182d9074a074c1bb805903d21a4c3c2c5490e891b76168853501ca14bc29282e30f0a1b7449681e88f0b2d042a480e516662a940e280e50d1a1a2417182d9039e24bc2fe892a8bb314d4390853901ca0b8c16c82d10bb21c741398917124a02f44ae81e90bda1b7636e878492bb14d4072852f0a4a24b602c83a506ed243645b8693121a1fe403c8a44924b245c29a872105a214e42ec871d05b209cc072868f0d1614bc29282e3074a074c1bb805903d21a4c05e8b33124724a4496857d1241245e29a87210a72176438e80e50aaa15443a282d905c603940e782d104e61a3c346868b0d120b7c05e8225124624bc494892b125a245c2d68ad08bb314e4297895d08a2176400380591d4517664ae853501ca000c2ec83fd08d60de22ecc2d905a214d4390826f0a6e0394347868d0d160b8c16f840709620d9405e85450a9208940e78af5124a245c494892b124224b42ec857d16692bd60728744940b156457a495d8a7214dc2048371000e0d9425884050a6a1c84072852f05c6) (q (ReplayFast.packedGroup 6 0x263e46280e48863070c0bc40eb81d613f40ac442d885a10c40724965872a0de24b0c1c50371257e19783e10661257671c817c852f0a5c0fdc1fb0399256648484951cf9255e1bc83df06f5254e2b985cb0cc219224a8c01b062125360e483870a19252e17785cd16211d5e00787569293008c1d68e1c928f1c3c3a6821307f2085c4a2c40b019914be0018eb288970f7c2e782770b9e0f342978406883f107c225840292870d0c2a3856a92830894064493f82de05a404a493982de05a449bc3b9012924be542855714f924b6567892b8ab22b6a352c16902da1a92494caf112471564592491b94da156c54249198d9e1c8a48ac2870cb524362058217019106a60d4824900a91f461f287d0849b09341228192921312541fd41d5869a0cb20e8c1d105aa0752360c053009a11dc1f680e48a3307e41ee833c88bf090c23980f90d82029a22dc45f0a32116a470c37f07021d9a46bc2430c2d233624a83f8918b11f423a832e9183113c19848bf8a2e148c1e248b187ee38dc17e42b9857213ec33e489780b20ee41bb48758462065237ec44107ed06860d080190a9227740c486fd005f064c15a8245005d0926124819289b3136433547d183fe023405642bd857a1c823e6c6450c96172c336479d865a0cc40bac4f302e91e6e2a785a48cdf1244337478595f6196a1d1c4dd01c90e7e1d18523073d1de627f867a8eb70e540eb4757866a0bea390c4ff0cf91b7612980ec8d5712443464699895e0f32347c1ad032105d623b81748d1b0d8c72d83fa8d170e4c1a080e48d130adc28083c3078a05741f080eb065d17fe24b86308bab05bc0b68019034201322d7c26f0245169e00f80c68b0705ac0b680c68b0305bc0b68017009914ce27e81568a5f11d4288c4f901c9139e257837889530e0c1af446b80b215dc1bc43d98a12143c28886270542139a173c39515990b8e2ae854085bf222433642d9839227fc43a81b685a312bc2e7840684ef135c26e840684eb109406680c7049e397a134c0290d761b1c042890901c500be0178a7283ef00bc4d941f3805e275a0e7c02f1161062e01784a8830700bc1344175805e0f6208fc02f03ed03960178532817b00bc173404784ea0b2c13b402f81ca00bc2ab8047166500be01781f30b960394346868b05c60b7c16c8b41168e2b242d381cf044a1b74556821d030624642ea891a808f02f4347868d005e159c1998569032e047c0f985cb0aae062c5608b3d008e169c56e8aa5082607140ba411f823e00bc2bb87210b0105d610e817483e7047c01785770d161a2416c82d10c82190c25a826c808b07142d7402f9646039434482e305b20b440f98045005e09bc2978b3308d62b02297c2d905a209bc0f9802f008a2c8c072868905c6155c59b8ac908d715fc13185a7039e24ba0f9c52f168217f42c1852f01ca2ccc34682e305b20b44137846b03e624aa2c1cb2315fe14be59186710bfe0b8c1688b2301ca14bc13185a905b209bc34781f3125114be2978ac08b032bbc593452f8ce22b22292c5bf11f10c260848896830702f4347868d0ab2155c58285690ace011c2d3819706662b8c55686dd02e9047e34c80e50d1e1a3434582e305b2060c08f8525061227a2292c68d03061a3c08f86990afa0b8c16c80e50b06074c4a843098b02074c4ab41f38b4e073a08fc3090a5e149407286ab0d1a060c34c868f1376047c0f9446b8d1e1a3434589a90afe268a0c1c309008e060a0dac4130ee1060e0c18df9036a14bc29280e5073617f407282e305b22d040e985ff08d51d1644f88e9020e263238ec4b302491c26490886b020e22e2181c30310d51bb642688bf021622da368c07b00f226aa35ec7b70bf717ec0994183861214bc29280e50d32060c355c047073518060ec86008d33039459b85571665060e36881828d270d8c1d386bd0661147613381ba861314bc28e83bf061116be006884686130b6417180e50b4e073c05e879d0d1e1a342b48df90b5e1aac37683090752071450786990d251bb62d780e51bf21aac05e868f0d1a1e742d38569032e2bf450f8aa5004e071400689e08b5f02f4347868d0f3a169c6fc82d905c603940e78569032e1a2c3768a1f16662a940e2800d127e25040bc857d0b5d1bb66fc80e5140a02f42d3879d0d1a1a3c2b481970dda1bc42ac8a0f152e07144a646ed8e821d9236ec0e50db917fe07281c9166d17b602b875a8b7f267c08388a88b5b098c3b145ab88a2102227bc49704ce3902181c109117106d61c380e5070a2b6205ec0bd1bf206d40cb80bd01ca14bc29285470a8a15241cd83030b560b6417180e5039e1a343458b3d154a2b741c181c5127613dc49c45ab860616b42d545af86be384437a45ad8706152416c82e301ca073c29780bd0a4a151c1cd846b01ca1e122d5c54905b20b8c07281cf060614bc05e85250a8e0e6c16f82d1151e07142d6846a8607152407282e305b2073c05e80e5036a065c2a4852f0a4a151c1cd8545166a0c0c56c44f7802a175c2ea87cc88d7060c34785a9126d0c0e0728aa1002a1a3434587451c2e0e1437a893b12721ccc2ea82fe83e71a3434589c10afe24e20dac46b03e600bc2d4868b0d1e07cc18189cd036a1c74347868b0bda26f42a3868b0d1a1a3c4f4802f017a26fc2b785ff0652276a0f9c303036a1c7423580bd01ca) (ReplayFast.packedGroup 6 0x5ac42985310a4e018c76388d283af05a40b787ed033f0f741ed88db0abe23420bfc0f702d205ac0a28853099605bc3f6882902be1dbc39385150f6e1bec74186d502fe236c2b0855f1166234411f879882ff03dc0b4816b028a214c265816f0fda20a419e82d70a62149c2dd81f90502174c336830905ca15f42bf88d30dda067c46a817f119208ec3cc8ec711a105fe16b85310a4e0b840eb83a50a9205fc180856a833f05a40b787ed05ae0b842ed88c903ae05c40bf88b3006e08fc0cf428182d205bc3f6816b10a60b5c293891511be19b42f385e911aa232411d87990831051607b816b05ae149c0b681450cda0a0448c8830850305ac07b8109136e13ac0b4889504421a0429382d7028a19b42e9866b0f9a15dc414824308e614d4309816f02d61f8444983dd02be14c429385670c361e7c3b784c7098a2234705888e828b05bc0b580f702121f844db889307ba07e40b4889504421a040a284eb10520cf40af83090c8a132459c857f0afa21a444682811062090c23987290ede19543cf861a850305bc0b587e10e72289c01c803711161594432414582d605a417c40f7853614c417080f70b92266a07bc16d05362104140899d08e6090c16f816b112205bc408816911b2057c33b812f01ee0f740fc813182621ca207bc1f901ed05060fc847304860a1c1cd80f7828a050416486e701ed0e6e14384d307ba07e423982430e5204fc025428185be0a6c0b6884102d605bc408816911b20cf429682dd05020e6c11f823b120e25b42b08895133608841ee84f10c4205b4420816b112205a446c815f0ba617ac2f489990b7e133c236878485bf0a6c3e7816911b20cf40b582d70a4e1a0434189f9044216fc31a82de87370a6c33b8281073605b4420816b112205bc408816911b20cf40af82d70a4e0b841648e950e461b9c3298ec90df2262c3398907006e12644cc850f0cda16fc2af84d305ca067c4cd81710afe075c4934673853619dc140839b0ce519de0b488d902d60be6155855c850305ac14d889102d2236416b852705020a1c4b682f90b7d19ce0b6884102de20440af82c90ca615944c546538dce11c43cc450f8ba6179c2df84d30cb50e6e0b7881103ea07e4483856113350a6e19e816f02d2057c2f28653020e09f43f9829b0a1e1424236847108e623c447188f70736175c2f7877f03ea07e445a856311e917be0b4823f0aca22d22ebc52d05ba05a43dc86210ba6179c2eb439b82d205ac150855c853705a4329810702d60a6c45a839b0abb2254110439b8bca08fc0b78169020e1fcc13e815f0d020a84453429b82d2194c08385e5067a157414d8237048608ec46788f71196158414e88f485f317a4336429d82d205ac0838895044205bc3f983dd04fa14b40af8315122219dc47c86450ba62d3432d87b50f6e17d43b786730a310a6e329810702d20be414e829b118e063446742f98ca6041c0b781690fe614c417082f903f20e6a17cc653020e15740b781690fe609f42f2815f0e461b3c3cc88e305f2159447b45d78cb623e217cc653020e05a417c88cb0bca05bc3f9815f0aba09f439186cf0f32238c2b188f50efe1d643dc82d70a4e175c33685d30bde23c4267841885f3057c32981070aba09f439186cf0bca0be407d441981f6018c20c8031006a201a2ebc65304fa041c19e816902d60b5c170867711f20b9432d85d70afe232c4c186ec8f3300e407d455d82d21a1c34288f50ac223da1cdc5c911e90be63298169020e17940b787f3006200d435087350072238c10b87c5067a14b40b585310a4e018c3a2879911e20be41808ae5073615742bb85411112173c21b479982d605b420580c88ca705ac16b852702da194c454866d0f3224662f485e70191229e01b81f5123203ea3ccc16b0ca622a42f288a7048611cc3cc46758bfa19d23ccc16b114e1a1429382d70cda174c0b4885b053e05bc3f3815f0a620b842a2861b0b921e8445281f90efe09ec13c88710f32220a329c16902d6216c14f85e504fe267c453824308e6194c32688950c89194e0b58169067a147c1678b390cf608840b4816b10b613c4341816f0fce057c4db88a503f20f743bf87290f42194c30d49b78a620b842e4499f8c9a179444a8645133d26d62f588a0933f0cf459c816b02de1f9c0b4899f114a15f42bf874510e21ce45138039006e226c2b288668e7314c4293873902de0b5c170816d00aa06bc0eb499f82d605bc3f3816d0ac2157c4338055006e289a44ac51f059e19f219ec51f059e188c33d833c906305a40b588dd02122252184c16902d60c22414c16902d605b44148109105d1efe453810711ed19de08384d311f117960b4816b02da20c4083882c867b149c16b86230cd605bc0b4816b0a6208844d989a9102226d419e81f103f21794518899a867b05ac448852705ae188c335899f09a60a1c0b488d909e20aac0b6884102de2044340815f067a1dfc3df8677136e266c2fe899d0abe262c1ed84710e5126de0af877f0f1605bc28c8810867b05a446c84f102da21040b788110d02057c11f8243120e26742b0899b07ba159419e898b0f1211c43b749b582d205ac110852705ae188c33589b3135214c417085c90b52266a4c2c0d3046e26140a649b382d205ac31586270a4926a60b4816b0c4a0c2618488de934b29c44d1c38714f1))) (q (q (ReplayFast.packedGroup 6 0x15ec29682dd02be19743db87b90efe090c11d81451106225411084f10ede11b44da8620826305ac01e889102d2216c14f816d105a05bc3f380a300ea15ec0af85130a160f5c1ee874500aa165c2c983a1050a04c432e87b90efe08fc1218867046f15840a241318146147c0b4816b059e188c097c627020f19ec110403d814604bc11b810704be00f2083c16f02d2028c09781070fe601d4343868300aa23e42c98130846f05bc0b480a3025e041c3f981f900aa01d40b581f10dda165c098c06311d100f60b480a3025e041c13e85e502be05ac16b8527007a1424236847308e223c40a288e3112a17bc110877f0bae188c4d985e70cd100f60b480a3025e041c2f2816b026208dc121823b119e0514465889504420be432289b3007a0a7402a42f98a5a0c52098c15f025e09f42ae877f0f7205bc0b480a3020e1fcc03a857b0a3e05ac16781310a06018403186ed0e8a166c1d0865d0c460be22aec16f02d2028c09781070fe601d40b583d707ba1d1402a85258b2e018437641418b9e1502097c16f102204bc0308926825f05bc4088075025e07e40a0412f8aba0e840b7881100ea04bc0a0c99b0b2e1492097c4d30d0605bc408816d108205a446c80a300ea15ec0af816b02820f740a28677101a1e2c2fa812f120e159444a898b044211c427887688abb05bc40880750b361496031898c8a33197c1eb8afa847307e41ee82388a1f05ac0b787e71122028c03a81f103f221c42ca80548933164c4d4416587ba059440644198146126403a89530ba615ec0b4816b02da0cf4110891902d605bc3f0882902da0c244d484c90cae1ed42fa880d112615842af841910c9126603a89530ba6028c2bd816f02d205ac0b6810b021a1f6c412833d044218ac207886104fe19643da85f5101a21742b0855f0832212a207c16d02d6246210fc16902d6028c03a8953067a088442d829f0bca174c0af825b136609942f4888304763a5473f821e80ab05a40b588a5020e23d201ec16902d6028c28f82cf0cf608842f2816f02da15842af80550932103c01b803d102912660b4816b10ce041c45a412f847e04bc3bf441980aa00dc207ca27144619c450e4145814605144ce43a1814605a40b585248737041c441414582d205ac3df40f782d205b407740a382d205ac093892e81430184446408f85da2c4203ac07501ee05a40b5812714f205bc16b85310a4e0b840e981c9011e0e844d287fa811f05a40b5812701ee01d417082d703a629e40e4816f0ff2200404786230fba09f4265814509d60d6c050408f82de0b5c293866b150e18a4401407581ee05a40b5812714f201d41be89a314e2023c0518a01071a0a94535408f86fa0b5c29382cf06f20dd42bb866b150e1de453c816f02d60b5c17081d300c6072404788710c4a21ca051c059013e28a203ac16902d6049c07b8a79039214c4293839b07420b5c17081d3073605a40b5812701ee05142988527074a01d4051886900be103c0dc870702da1064419440f82da20cc00d8305140200e448f407582d605b4438883700be01d420781b70e0e126400d8305140200e4498449982da20dc20cc3d9140200c434e43d982de05b41a9804e80eb05ac438805f145201e403a8a3681470514275829f06b605a40b5812701ee29e40518a2902961ba43af83d91c9a103e02c816f02d20a021ecc4c90c521272051c0f702d205ac093814509d60d6c53c8079014606dc38386ff0ea21dd42c5862907b215dc54343d982d205ac0938a8713e60b740af82d705c20b3c32684c90c9212742e585cf0eba2a0452d8a850e4a103c21d83f6873703dc0b4816b024e051416b82e103a621ac49a8921099613ac14f827d07361d5416b85270cd62a1c314893a87371b440a586e91ca604ca19ec51f059e19ea14dc3ad03c226aa0a2c89502d205ac09380f705360b5c0a2816f05c20cf43fa806103a6230a19ec5a914f90be633d82f90c52189c47d42f9922e236214dc0f702d205ac09382d70a62149c170829b0cd62a1c2e488db11ea18a447e429b82d20b3c14d82f9136e1c8447742f9853603dc0b4816b024e0b5c29387cd0c8a15dc3268a7114f226941af85850e790a6e07b816902d6049c16b85310a4e0b8444a87cd0b9215dc47a8a7106ba0e84475414582d205ac29882e1028a172442e428183b2024a0a2c16902d6049c07b8a7d112a16a443140f7850205ac07b8145021a05bc0b4810b0fb626dc42e83dd03f21a1c0b688250a5a0b7416b8527053619b443084c904fe225411082a105f211cc310885e85f305a40b6816b104a14b40af8729046e090c428891110bd0a6e140816b01ee0514086816f02d2042c3ed89b710ba0f740fc868702da209419e815f0ba60a6c43084c904fe196c3db876f08da11cc42c885f0bd62254427822104760f6214dc52705ae19ac0b580f7028a04340b7816902161f6c29882e1112a1f342bb83a103a6215403286ec850303dc0b5816905bd05fe33e8220828b05bc0b4853105c205143f6817f07ba172446d417f8a620b842e480f7105205fc418847302be05a40b5814510a6132c14d8895044213a43b7878902de1fb446d85a90a31075e36a80fa82ff0a6c0b4814501ee05ac0eb828102fe0b7e274855c853705a40b586810ab90a060b4814501ee20a4236847111aa23440b4816f0fda) (ReplayFast.packedGroup 6 0x18ac27482a1006a2184264827f0cba1edc3dc876f0efe0f5c1ee81f110aa21742cb86ec806b00c4150803d00aa028c085816902da05ac0868825048605bc3ed868500ea15ec0af8035098e21542c9859b10ba1bb413d8238806b01d4051803d0062042c0868035054213a4315805502d205b40b5882508e61a140af87250f7619d201ac16b02de05a43ed83d707ba21542c9885c80630154342803d014601d40b7816902be05ac41484730486012c4a980310212132c3f6833d044213a40a6803d02d205ac05180750096254c0188109067a0884274816f0fda132c2e98055105211cc342815f006a0f5c3b7879f01f100d601e80a3006204240b4816b00ea012c4a9833d044213a40b787ed09960154414824308e61a142bd88d3006a14940b4816f0fda057c46d83dd026100d60b488d102de1fb42398685006e04bc459403180ea012c4a980a3007a20a40b7816b0fc2029c01c80350062222c06b84c7098a122c446880708da223a06bc03d014605a40b5885302de1f8441480750096254c19e8221055613ac2e98055048611cc342815f01ae03ec3cf87a10ede1dfc1eb83dd111a224c2cb8593050903ee23980f98bfa235a06bc16b02de1f84051803d1052029c01c888b006e21940fc85631125029e0b4816b014601d40258953067a088401e885309d605bc3f085d300aa20a412184730d0a15ec0af80a701f2224c06b82c503e221a42cb8595111a146418440d782d6057c414816f0fc205a442984eb01f2224c155814307ae035c24c888c81f307e41ee8142814f028c03a804b12a600f4245848901862cba025c16f02d600f4051804b02121f84414807505ae149c07d84c9098e13142448309111a223c334858f014e00dc0838864814f01d4051803d009604240b5816f0fc203e4449857b014e01cc03c814510ed041e0b5888d0f8205bc3f08039006a00c4445880705c60c042e78ad4814f05bc0b587e107ba07e405385bd0b8103ee0b7816b007a028c02581090fc203e444984eb00aa20a4239868500ea15ec0af816481f305ac01e80a3009604242758055105211cc342807502be075c07c8865027e145436a816f02d61f84414824308e603ec01c8106827f00f4051804b021205ac07c886502de1f841ed81078ac6222a07cc075014600f408481d702de05ac3f084eb00aa20a412184730d0a147c0b4815f059e067c1eb888d0b260c2407c86230c4a041a07cc10902d605bc3f0815f105213ac0eb819f07ae22342c983090b2e0a1401b81f50af6035c32e813f0f661b3c07c41d782d6132426383090b2622320cfc03703ea050e0a185150d8a029a06bc16f02d61f842bd815f0a160f5c44685970b260a14184877f0f721972025c0a300ea05bc0b4816b0fda214c44a804b07ae0f74469852511b5012e051803d02d205ac110819f09d2214c2658055105211cc34280750af614b428f82dd02be0b5c29382cf02da1dbc3db82e5061219a42b9864b0b9e012c067823308b2035a0cfc2d70a4e188c33489a8825f05a40b787ed02be158c097414d80720f6c098c1d70a2904be0b288da80ab00f405180750af605bc0b4815f02d605b402a81090996042c3f6882f11ba04bc2b2856111a2067c46d84710d0e20343c482df0edd04be01e80a300aa04240b4810b11ba05b4417816f0fda01d40b588b3006e04bc4a9833d081e08844d48581144d04be051803d00aa042c0b4810911ba14b416e862080ab00f4051805502d205ac418810d10bd015601e852d05ba1064310403d814605bc0b5803d11221f9c09881f503f2219c02a8237007a04c4051816b112205bc3f381f900aa05340fa886703da21f4163816910b605b44168473025e03e4069818d110d04be01e81310a1e0e840b5816f0fce07c44388075014622440fc80550b2e227c26882c50af61b34764812f0cb9050e09e8143091e03e20a6c16b02de1f9c0fa886702da20b401c8563113504c60b4816b007a097c098414585c20b3c0f44131847e05ac01e8891014605a442d829f02da20b40af82d70a4e04c4311825b0cd2174c19e82210d02087c0a2847304862894391413182d600f444880a304b205b40b5803d105a08fc0b787e7026200dc4338039113615940a282430d0a22440b4885b053e1f0c03a815f05921c8c3758e8b047615cc0a6863305c505360b5803d112205a442d829f02da20b405182dd02be0b3c11084f1029a2614067827c847705b40b5803d105a219c44d8565028a090c23982d70a4e19a42e9861a826308fc098816b007a22440b4885b053e05bc3f380750a5a0b740af80a70b7a0a740a2862104760c544a9888313f209e4164429d82d605bc01e87e7026205a442d816d105a0b74167845f019e034c13ec233110d08ee0b6816b007a20b411d82f9110508fe098816b007a028c0b4816f0fce0e8411f84d1099a1d14450812f112a191413e8503053a029a281c16d02d620b40b787e7007200d4018889b100e11b61808ae4853b04bc0b5803d11220e8413f868302d2216c14f816d105a01d42bd852d05ba057c35f85bd1d920b2432c82430ba618840a2427d82d205ac01e825f90b605bc3f382e1059e01cc03c81e910f908fe1d0823f025f188c28f82cf02d205ac05183a1007a04bc448423f82d600f4448827f0d0604c40b4885b053e05b441680a300ea)) (q (ReplayFast.packedGroup 6 0xafa304c0130d411346307860909a20852417c215044e1472416cdb11053155c6d648259a7220562ab8d3c8a1314243a948119b7e155c6dc480d892a368a401cc4d0aae312a3fcc5fd191d1fd62ab8cdc8fe71fcc2b985751a911fce6ab85771a851f460c887d100a102be10380ae8fcf13ec33c47778aea1dda3dec557172d14763de851c8fc319c436944d189a218c23eecd110aae343a3e7c7890e251f163e28d18821b110c115869b1d6a1b2470f80e3021a0ce23e6c5571a491f162ab8d148f87098c01487c183c239123dfc2630f7700a447f83388f73172c7374673802a104c33986008cfb198433e89528f6b19842fc47b3876e0cc2134c13d04d11e8613183388f3f373c2ab8dca8f3b12e401847998346061a3cac2330b111e2e639855718ed1e26007887e8f0b1c5406c477f8d3a149638987070a491b5e13284950c3700944f5869b1d6a1b5c70f861a8ef3104c300477787620edc0728397094a0de217bc38505ed1dd6248876d8d423ad43a3890a8ed30e140e1850c8917104c245475d84c6270a2dcc5b90c611d6624882631c811d5632685a484e31a8c32741f1859e149c16b827103e11d3e24889488c2f240430b47318e62352a3a2cd450e73155c6a347318aae3532396c55718191ca61dc83308e4b00a409e86fb8df61a6a391c1c50f19184e014813d0c261a6a390caa30ad11c46009869c8df71b2407146f98aae2ffa379ce03037a140a0a2c14513b91bb6291851b07ce12ec1ba445f8886117c19c46eb8aae375a374c5571a11165600985948dcf125c1b04189868e1722017c9dd0346062401781868dcb155c64f40d9822a036410a467d8c820ace159867c8dbb1d1c1b041418aee050236ac3ad09c51b3e2ab8b928d9b30342ab8c0a8d8b155c62c46bf84c2124c410843906620e9c396896b1c811a2e0b6852705ae05ac16e852d086e2502292c2610a491a1e12b82148cf7102c17e465b8cb6146233bc1c5036d19d63bb8130895312a470789e68ce71bdc38a82aa8cdb155c6e344e383c2138a322c5430c89197e4b9830c8cb70e0c247465983c206ea32bc6e50eb118d62a186348cab0ef41da80e48993132417f464f8926193a329c4930d42193e3a9874712161caa325c4b506f10b7e10f854505bd19162a28c2e8c7f04b406440e1842e04b41f980c901ea038231cc16d05ae05ac16e8940859b070c16646358a8a36ba319c54319ed18ae0e285148c5300945a846278052078451b462585be087a30dc11501ba0852309c6d9022905fe0bf82fe8343028c0d046118d4218063a98735091517f62ab8c9282ff05fc1fc45f580521a820d0c897077206820dac44103690c86395832106c5143e2a3850e8bdf07142f5c2610a061c4471145e58a8617922f4c26303750c8e191872a8bcb15242a28d168b53150c2d445db8a86151463a45d78a8615146e6432588260c922e0c1c9037116fe2a185451aa516f600881c31c0916ee2a18545198916a62a28ddc8b2b0e344b8459388e209842894325864a0c7c458404b840e012a2c2c04d0676014a2c0c38d100d15fe71382128afb087414f40818d7602022aec559199114ae25a837a8a4b18040dd4519838a1bd438385158eee385a289c70703711446015869c8a1f15142a18d868a1732a41308d328a1300ac350450384c206e2278c26109d706b40c983cf032113a610b817a89cf013c0268333032e1e0a268c7150f59096e016844104b50a1619a8413050a0bf2266c4931c39132e28b8523077d056615d81588993286c39744c189260fd63a783f4897f13d455f44998dea123e3998e110f2a0c3216fc1d5035a06440c9805505bd122e4f782fc8913124c3088360890f11441974473825a044a238c02d0d3911b6327862e88bf38ac1fb444d91fe084a225c4650c8510c62ac8bea88330cd4403440f84c20714166c847044e1ea20d3c2cd05b6069c59443dd876e2302135c19504d606421d0c1ad03250e6e15683a0821714dc1ee410982120e6c427810b11950e6e086839a821322044b6810911910f7622488c508090f6e1bd89570a210f5e11786dd03250e861578194867b05b40b580c485bf0ca416f83290e7e15ba18ec44906960cba18acbff0aae2fea184c73505fd0be60ff81e8831f089c0c742e582f614ac37942e38ab2302a16fc2010add0b1e2ac855b186d0b1637b871504fd0aae10e827e8543124c1b0429f8dea0a76389827f84fe05ea142c7311c661bf213fc1970eda084213ec559186909ee3a9873507ee0c7417e427986961134197425f89aa13741bc425b8d421d4c39542598202014a121c49306c508fe30185e0847712bc075844b06f508e626a80e4846f1ccc35442219c4a1c34711421f869a0cba0fcc26111fe388a0fac1c512ba25820f8c4bb006107b672f8e6108f60caa0bfc48502fd075e1bb81a18f3a0dea0cfc02d088226ba0bfc37d06f105961568232829b0cfc34541438b9a121a09fc28b006904c60088430825f002c4aa410789a6245207dc57512c903e602c893681d715dc27340d789a60b92053c2b701d5028e02c893880eb17540d0405588f22442025c3e5015900f62608517097d00e614786390cd100d631f826e8063147c0b4816b059e028c0bf8055014600f4018810b02d205b40b5810d104a090c239816f0fb61a1403a857b02be) (ReplayFast.packedGroup 6 0x12e203dc16f02d2166c03d879500d21fac03f87f68f2b05bc0b4816b0fbe01fc3ed407b82d205ac032807b00c621322cdc14500c6215a0a2c16f02d61ff403487e2827f05143ca8273027e166c00e8a208f2b04fc2e782ef0f3904fe0a2859b05ba0b3c2c88057027e1e5231ec057024911162ad8a22881b11042228b2a830b147c29883c102de05a417082cf03d20ebc476881b00f2258a09fc40d10f6166c0b4816b059e16440038123024a061409f863c8eb7156c5634145828a166a359c6b30d290ebe1d78aeb0eb62be21d7c3ab075e2c4a43dc273097a225242bc16902d621ec03c88569167173c73742738a3e0b5c29382cf04e5225628f82d70a4e0b3c13784b7006116be02b80928b23147c16b8527059e164225ec16902d60b5c167871d0b5d09ce13984bd00611e7616b82e11cde074a3adc3a9075a28e22cdc2e105ae07322ccc1ad00991646136879c881b14b428f816902da0bac177840c89770b5c170875a86d3085c19e408f85e205a40b582d70a62149c167839d011e0d941b48181916600c2047c2d705c2074c2cd85910a4e14c4178839d039a147c0b4816b059e06042cc800306f6023c2e685cb04de12ea2ccc2ed05ae0b3c00383d506da00c413985cb112a19022cbc01d04460cf20c0c8c105c20b5c0e6818103a6165c2cc852d05ba18842b448c18a4e14c4178839d05da0b5c167800707aa0db445ac26d006122ce092826c8977048c25d48b182de05b402748a985e2229e296816b0a4e05b419e80c7044610da452c51f02de05a429883bf01291a4e242825700611066013841889cf05bc0b684e68c7b18f4296851f02d205ac16b82cf02da0c1c136871d081910ce3a88e110d2510be217843301c9228627c84588cd7121406146678ae627420d2c1a503ca064226cc66709b2108c335489f840e02c2406c26704c63212074c54901d103c615b80f102ad1d7e3af8cab101a36623afc75f1b56125c656475f8926124465b43d585da0f5224ec7270ebe127214ac2950399082e1f7820a8847108c446414b854e052a09cc0c50196138409c489b9136325464684911915226e7408497092a3402344c6890a0229fc0ca48979a42323c24b8d049127263c1e3488784be221a448c4d706ca12f23a5c4d70979038e3a580e2911f116c22c84770659082e10580ac911b1734203488b856a080405e488788ea0f6a441c4d508ea13cc0724881840615aa0bac1751d2121fe1c2836090fb255c753837a90e7091412585f282eb0c5c0ba840687473a441898475074521c61a389910acd21ae24a86128e77395c39d417f882605fa376c3e10dd91dde02d877682830bb40a0423b8aee08ea060c01b0181192e02d864a8a57016c29548658aae2d7242ec257027604aa410c48502551b5e2e585730a960c1a364c6610c81194e00e8aa68c3700ec0374581869a15b20cfc87719f501d60098074821b068c0c9886513b901d603a802d0882217412d810d033e09842388eb50816104c38984951bae08541098ddb0a8a089c10b85cb074217e45df8661066a16046e7410d80ea043443b885d005a110475a84950bef15646fa410d80ea13c442e802d08821a840cf8eb50e6e104c242849517a637dc19a8577021a201a0bbc5591ba504361be8327074e0dca070c217037a023613082130e1e380c2814075802601d2017c549005d01d606783f1021a01d4046854501c205dc43586bf08bf155c5dd417787e2033c2a280e1088608ac562872505e221dc0bb886b16bd023603a810d019e0fc4178808d08be05dc43588710d7e2ef222fc44304561c94435887116b50236312854301c101d608682eb019e0fc403a8545011a03842fb80250c36172c73786531b9e0984207849b1a1103860ea821f069a06b427c856d08f21162046c075019e04340d383f105e221dc08b8177011a30f436b8b5c80eb043403a808d805204f42fa869d0d36180438986c90816098430980e701c2084a03ac10d019e117c41080250bee01d40468bff0ce630ea410c6bf0d421de46eb461b84c21afc30d84951bb517de35f8bbe811b07541a681ad03220e8404682b5035208ca22fc0cf021a069c1f882f1022e05dc61d8b5d08260094308417783421ca402c83b90aea0cb41a3834b08b2145c27983a506e9045e0ea81ad03220e841dc89d8821b045c221822b158a05dc086802510e621f42e5845f10422ea222fc545019e06b40c883a1056a08cc126861f0bee102c22f487d9042368a0bbc117088608ac562887d10ee04340128177176921de176887682ef06b40c881d902ed21f608b887390b221c6209845e822f098408b8da10926186c4394117822e098417688710d3a1c4c10a822707422ecc30d84951b7e21de2bb8888822f36ec08b802510e713c45d9411784c21a740fc871319fa084c0d1811690e300a40128c1f1766005c431486b804a0432434c2eb028d219e0c8819310cb0764113817682ff1d4c39a817e8fa307541a681ad002e1f42431c2ed0d59045e10b8116834301640d048618cc239da42fcda10aae3672325c5770c9514ae2bb852a90bb00b4086445f84c2117a42dcdbb10b3155c6da4831906234fa429c69d0a3121460d68050909f156c425c5591ab521062ab8d388d0333f42ab8cf88c5b1a04341862c906f15b410485c8906315646ae42bf887e))))) (q (q (q (ReplayFast.packedGroup 6 0x293c02c80a310c6051c583801d144e00b42378ab083c70b7416b81e31402175400b87de83c718ec012878908de1c4c5318213003a0da20e0c0130c7600c4242816d0f0a036403386130d0619440e0863103c61b6c3888113022a0344034883a83c718ec0af87070e2606ec74785b5055208a40f1428185ae0b3c1378031090a18ec0b7816915662b2c238827314ce099c0098613146601640518ab7005a1c443838281037511c6018848502d205ac0b681230c6e000c55c80c700260e1420584c881ef166c16b82cf04de00c4242863b08e218dc3fe813f09b202845598ab901ee28ca050c13f0c7600c424280a115ca2c7452780f7870a17d436e40a182de05ac13180f7146a28ec1c289210142203a07bc2630c7600c4014869d0d2e1c1c389874103760ce40ec80f7163113660098011103e2a321fec96b1d1d0bd64c4851281b318ec018848502da046c3d487070e0a1b6c70f811501b2034c06e869d107620fc17a83fd107911c613982d7059e09bc01884850c7611c45598acb14ce004c13386131466028c55b802d0d3a1c1c08d859703862a2a238c63b04e61734018848505ae1a942c98a6b150e004c33f864d09b218bc2a585750f560c1c2388a6c8cff0b5c170867f0f3629e42a585750b49164e35282730062121431d87e30b262b943f280670d6618bc2ba875480cf1eac3d686db0d461c5408981b901b2019c34e47e585ae0b8433fc5970399164e13986a50fc60b5c17085930aea19fc4a581cc8cff1a9401884850c7605bc0b585a50c9a1e143f281c30cfd1f964a58aae8f0b18bc3d587ad0db61e1438845938062121400982d705c2074c3cd85930386207c54f47e38062121416b82e10a96154c0e986b30f362a7c0e180130b2718ec3098a3f0146164c579479b871a072449046b38c7605a40b68ad703921ea445b80d310651a961308263150d18ee0108a59004218ea0c3c01d030d18f60e181b68c77155c52e463782d205ac02d84e789ce04922d7c16b02da0074063459182d205ac2c8435d89620d722c8c4b10a1b016c0924507804229ac51a861314a512f600b804e8303147c29382ed05de12e2020c6b300810086010803105ae0b3c0c0826d06bb05a40b5863c8303060451984bd0b22141c286813f004200c412b81810a3e05bc2988a8b140e070c04f81b910021c1c35c812f06ba0f140a244bd87b212f22c8c50703022ae21ecc01b07b101e61e28078897b149c2988507073a143409f8021006206040b7816902d60b5c167826d15722acc5458a33024a3ac41c281c3000612f2286c507027e0084018816902d60b5c167826d024a000c3cc4509859e09b2283c021082b00c40b4816b05ae0b3c13687d30249045e005869c80f71f943ff8069103101e60b7816902d601ec2838079121e018443c407980f201f447240f7890a0d841b183a700f500d600a817a80431a940c0811709ce03dc55982e9157204fc2428895006a00847568a330a1a0d843a384150a1222c45038555801625ba284c16b02da0c0406344158aaa0ba40b78509157a072420a87fa8a1b1554174837d070e2af4284c5730b4a18dc5884035822e139c44a818101ee2acc55c813f090a2a2c284807f04ae18ec01a81c3129a143455e837d0a9a1692284c18115160b7416b8011038614241be8387157a15342b985a50cc21f7a284c485030205bc0b483610e7a1d1c35a86a300de06dc0ec85af082b12141b087470d4606dc39e86b502de05a40b68a33025e1b44503807d1172030420a88ba89cf12c425a859a81ef060408b82f102de14c4293813f15720e741c280f702e2015c51986a511522a2c0e18eb1097b139c50341718a4e14c4178839d157204fc242816902d6048c43d82570c7600d43b4894d15161e6c55e40f78302121455c8117070a0d843a18e330a4e14c4178839d027e05a40b5800301ee048c25e887b0872095c31d803515762c5c3b4894d15862a2c55e85530b49045e35287e3030205c455980130d4a2aec2c8848502d20b840b680a301de28cc21c83fb0ea61a840118117140d05c60c086a515761644242816f02d205ac0b68171156e028c0608a33140e008c00586a10ea6007c06380ef081637f20b8c18102e22a2c284800b103514260c08171151600840c08abb0b2205ac0b680c710c6102c519850907f105c616b82dd02d605b40b8801f067a39d4063481b8baa281a3adc37d100d1a960c086a50eb62ada343c2d7059e12bc018826d0fa612f20c0c68703021a943fbc7f716051ff602b84bc8fef155c57c47998a921e623efc22506791f4e16b82cf00b609b201ac2d7059e00d22d3c16b02da10a42d342a3872a0a8a185c30b080d1e562ad8aaa8d0f15642ad8b3e88df388c00688fe84233ad434e84850e261a1c01841818fbe1e540b4816b02da1f8c17580ed01de089c21c818108161f4c1fb82170ea60cf438a8003042a095c091807f03e215dc2e5846f13a106060b4816b05ae0b3c0b680c70192000c10b82110e261d441fd848503011f8e296851f08aa03da3efc79502d605b4345801f018e0cf420582170fa705a40b680ed01de089c21c89808f3b0d0c3e947959656155c592468b8a5a149c21b816b02da031c00e868a8b3707c40b4816b05ae0b3c44a826f00b6048a0f8c51f03e101fe001851f02d205ac29380310246) (q (ReplayFast.packedGroup 6 0x17c405403780fe18dc033808f00fe00dc16b82cf04da0cb41b2803080cf01fc01b8225011e028c033837d06660d3406c8806811f00dc2988527074a00dc033808f01d2153c0c381a301d303a4549863b006e05c4033801306fa070c19e8a0d004a27ac40386b70c350cf601082dd059e08cc1d0417180ce18ec01b837d02de05b409881c30dea1e0c3c48333097a2832074c0370c76019c047816f02da00b411286a10e6a05c4074833d066612f219ec067006e0df4186879482e308940338171066a1112112c01300cd05c631d802d00ce1d6c01b40d98b3618ea03fc0370a62149c1ce40678a4e14c401b839d00ce12140b4816b0a1a019c242803105ae1422033c3fb00ce2b542938531006e0e742c8892b159e028c2838257044a12bc0184067806e18ec2988527073a019c0518acf005a11041fd8eb480cf00dc0338a3506fa06f43d28a0907e20b5c1708017114e0732033c5270a6200dc1ce817100ce0db4018825700fd019e0b885270a6200dc1ce806701462b3c06c84370c75019e0b8806701b3004400580d91519019e51a806714d6141c1308ab280cf149c2988037073a019c108c16902d604920b8c03706fa05c451a8017003a282454681c30f4905c600485270a6200dc1ce863b014610dc567407f82d605b419e80c7042e102c71a8ab280cf0d9431d80291d6a10e42208331159d00de03380370c960b5c167817100fe2acc10883fb8022002c54685d51411084603f821100ce00dc3258a6b04c2141a108c07f099200da087c0690fad034e0b7816b02da078c41380650fa900de09f8036818b18ec014869b0db2043a01bc07f156605bc0b4816b05ae0b3c1fd803714d609b413086150e1100de03f8ad3006e0fec1818ab300ce18ec0b780c515be13640c08ad7070e078c3fd80d301a203543688211146a1ff456a40c580fe2acc033816b02da03142e982170d1612cc0188257138d0fee03f806703922b5c0c0868b01d70bbc459403780fe00dc00b8a08806f01fc569813f003a2a34004863b156600944c480010dea1ad40758ad7070e072c38581e3006e01ba075c07f00ce060456f8083843a16f203fc0130c760b5c170807f01d6020c09e8303039a074c1fd801d114d0fee2a7814100cd020e033807f0d0e019c03f864b0c7603ac014857705ba0b5c17082cf14b6113404183fb090a1f4c01840838c7600a434a86bb08721104536832f066229f419983a703c2189c40380650105113631d80290d2a1aec1bb8379074e12141fd8a7d03c2189c0418085037a019406a81e287f70b3c16b82dd05c23ad452d40eb80ce01fc325863b05ba0b5c17082cf07f628a402c80a308d603ac536848514b610de22080f687f7019c03f863b07f601643438a3d00ea28ca1fdc06700fe03ac1fd8a3d014624a21fdc07f07f6028c15443fb8c760fec221844116050fee03f80670aee0de4242863b02de05a407b8a3907f63ad43a680251c06024c50685d503b218f454940f7805a3ad2002c005065501fe07b863b05ae0b3c09f8303086e078c06886a10e8e01fc538836102e3121445a407f8c7604fc181843703c60344033807f12f6253a03fc63b027e0c0c21b81e301a21a7438980d302d205ac0b68971081603240638217000601fc0928dfb02e110de09f80f700ce05a40b5816d070a0e3453884e9161e0604345871d0966000c55c8031018a095c10b844c86070c0c28941e382d605b4415816f02da20d403087d8821f04f4087869303c50c0e0b7816902d60c0c42a80610fdd0c0e0b7816902d601a403287da81ef03dc033813f086e060440f86090e8e05a40b5853d070a21fc24284930606030c0e18a9c8a7b05ac0b68b0f1532165448685bc886f10dc2d78638886f03dc033852d0a4e102c21b859505de173c4b883851cde2c3a0c0c54b10c103de08280670a3e149c09f84e901ee095c01884b904ae05a40b583850e12173c0828031030218ec01281c3039214f47378a188a7b173c2ea8e6f153d13a60b7813f0c7600940b68a130baa2a640e1851301a2164a074c01901d103de0b784e902d203dc0498095074e0e140ec853c81ef04fc0018799027e18ec012859914060e140e180f68b33000c0b7816d0b3113a631d8029004a05bc0b689fb1476175451685b500060134027819706660e141868735067a1bdc27445b58c7600a401289fb005a21a451c459b804a00a44fd4597892e184a2c9c3690fad02660b781690d4239143a381d906c60e9c04c451382de05a40b588b9109a018c3f544c9814624b207bc63b02d205b40dc8835117203dc383447182de05ac40b893300c22272236c1c3139604c21b4c16b02da209c03188348553290c2ab8a4a8503015c4524273837a1d82114c017018d0896535826715c9078e014813d142d03de068869c81c305a40b5812281431cec34b40678502166c07b82d7059e09bc16e816902d6019c09186370ffa000c09f833d044a0284009800b01b303a4504406784e618ec140852705ae03dc33482cf04de00c424280d915be29ac57286a500ce11b456b857503822a3400e854f067a03842d241c1838617aa06cc2730c76166c16b82cf04de00c4242801303822a045a482610c26036452381c30ca6218a0e0c2730b360b5c167826f002618ec1778031090a0b7416b82e1059e1a940f186130382) (ReplayFast.packedGroup 6 0x14dc29a84b100b6047c203414980161a6a05ac6cb016a0522104c209048e018a165c2cb05aa07a2164c1ff015903061a1864712fe09e427c83b1018201941c9830e856313d41e2428588420aa42018329050a0c5c20380030a760ac214bc59d052e1682142c42105090ac61bc84ca85530c3c142c537080d0a061b983750a6a000c18b42558a8e38c44a1825512fa25fa136c47700c9035e0b184d315f6035a0c6c18d0ad5096e1318d6e84771144201415d8562057211cc52f1d5908d626e83e700c908960e181c919ed08461f2889e83ef255c22883b9076e100c12f80e483e71244131866f07f21d3470187a70b7206ea0f8cb83172608745e641eb98b2313410e8c8082b7070c0088a3681e303c40ad41e38bf60b220ebc4e507e611842b88766800b007c214800483a71cd437b872f1c06073e0e18674838f13d4198418b829e03ba0c3c125051a09ba0c1ceaf0b561144047827909ea05b44af84a300c905d607e80ee82df099c369414b89f20c4c1ef814a82db101425f840882d71734213800482d30d34028415f9982098c64d414d8aee0682002c0050809018629b85ab08a20182002c00502e9052e00283a2828b0014217413f800a222a08fc005110d043e002887c81ef00141ed40e9800a220a072c005112500be002802e81c300143bb40d3800a075a068c0050ca90316002823a8183001421640bd800a1b02051c0050299026600281f6811f00140f9407f800a073a03dc005031501e6002818280cf001408f4065800a0392031c00501790186002833109ea257c202810b0471017e0078284806f0e542a680d0806312441e8402180ae055445540058062017c31d816b02da018400180570182031c20586a10ea6018c37e8063000a017c018806100ae030401b85a70d421d1c010837d013228f2031c06500c61fda032c00500be00c4030805701821a843a3802106fa0e9c1af4063806e0084030816d02d6000c03280c6800b017c018806100ae030402d80370b4e1a843a9816d02d6000c06380210602102c31d851f0a622c2c37e83f715d610e400240618062018412b80e080c30084031805f0c76018401686a10e8e0df403f848506c218ec016805f0632391428f8531077e24fc58981e11475018e018816902d6139a030c061006205a40b5806280cb0c041964063890a0492010c0a300f203140478a390182017c31d80210a5a147c51e845708821a843a38063082a1214033406382d604fc51d80f700f60d84032806310dd031603c80a3018200c401b80210a5a147c16b853105c2031402d8591082a115c24280d303a60f1c17340d98d421cdc19340d3806e18ec181807b013e036406a82a501d1031628f8531027e0f041d780c480f718ec18180d301aa05bc0b5807a80f3028c060803100be05a40b5831900c212140938257028a391418c8061090a105409f851f0a6201e2069c16f02da078c08780d280f3076403c4145863201842428415014603dc0478a3c81ef030402f869d0e261c1c4f8816902d600c4242812704ae04140af8a3b027e12341818e45037207ac153814b038e28cc05a871f042608d410a40c1806e18ec0b7816d005a0302051c03100ae05a40b580a3024903660f1806506d103160b58471028a0194031886c8147031424280610632028a062c03100ae01fc242863b00c200c41ae805f081a03dc491407f842200c2030c06100be1a8403f80c50ea600dc0b5816d003e169c57889ad018d03164c3803680c301fc21c803712fe018203fc0310c6e01fa060c02901b2030451c407f818a00c402f816f02d205ac03f80570e3a061c3508747012a0e9c75a83631615061e0188057006e18ec0b7816902da009404a83a7030e03044524187942a1a34509407f806e18ec0b5816d011e061c51c8af10052007c063840b00fd061e01b816f02da030406c803702d605b400f80c7081601fc51e8a151616017c4a48b24830b1c4c19c40e980be3ad450a40d186860c3a062c08f1129028e140803080ff017c1fa406780be3ad451e4031806e169c01881f080c301fc01b40318146246c05180311606156459f40318ab614b4010851f0146117403380610d32016401b863b15e2110c018807f87b201fa018caf1006e017c0748eb50e0e121401880fb04ae17045794061814600dc15480610ab618ec02f85f50ea6007c2d38af108860fdc205858280c318ec154813d006e05bc033852d0042147c051845d00be05a458180c50b4e10343f88063013e01844738a23117a175425d409987560d7a033c0370b4e019c20580a30a5a008428f845d00be18ec0b4852702da12e404c8b0315e229b457584430982124c42180d111e5026631d840d005a017c34d8e3307ee248a033c52d0042147c051845d00ce061c01882570c7605bc0b5809916062bc45368aeb0886124c44c881d00c6228a04cc63b005a06142ad8a8516562c6402f84930131061631d840d00be06145148a3d04b628ea0c2c0a30a5a008428f845d0309061e2e7840080cf147c03380368147147c010852d011e1164051417183b2009472240e980be1a72051c97f006d023e2d3803680ff18ec01680251419019e29385a70971017e01b805f0022002c1ec8a0280bf175401b85a700162854503863b004214b428f82dd059e08cc22c8a23088608ac0b7816b110a))) (q (q (ReplayFast.packedGroup 6 0x12fc0b6832a8217106c1a0810b061d0b76202841505ba129c1db836c880b0aa429d840508361084197833f0f660192180c4d507ce0c041a084bd08051006200842909ae13d474944d589ae137420144c9899209841338d3e899332641318cb6880310a42014373884e173420042a986e6113c224838f07620ca41fa84a705510dce4cb844f08920e3c1fa84a705010b7620a84a706e509de02c84a700ca09dc1ba420787720b720acc05902b2081c196404980360d1426489a70622012429b827687bf0cfc1ef830e89930cfc4a883df87be265a1cbc9cf0406161a1cac3430a8e0942066c47301990e461a1830a871f0e4c1c7437989a215d41bc839506ed038602d83910aea016c0708376872315d41cb839109aa03da1cac3b1094d0a8e69986711a5d03a62ba8037072a105407480fb06e6000c19482a286db0a14032434b92be0d2c19741ed871a0db2063c0cd03da031a1d7c013071a0eba253c4a7099113461cb839100c91266285826704c6325a229c02302b50ebe6ff8a68849f00440058b7883db093c0f6436d80260bea1a5c34b00c90cee0e186f70d461452192c05504960b24197403b83860e1401d863c84f7124413184d104c61244586860b0dc100ee00887070dfe1ae43998e2500de0c3401d817884530c94350827a83ff03f411441c788a6071a043c21705c9014e0018053009a021c0ff833a8637016c06242c3843a0eba11ec31b06fe23843938e8b1d920a0c11e8618822305840b18110847b0b0c11e865d0bc50a0e2f085dd0506197218dc6830d0a1772179c36d05e609ea039c0730bae17942878015070a123c31a81cf0e66384424c82fb06360d7a0e7c6f50e0e073a293c7730c79123e1c280cb091e065c383819103b218f224cc5e50a1e005434e40cb870a126409840738a4e158403985e50a1e00540e1854f0ace16ec29985db0b7e098429c8645005618d403085a90c02102c00b80fd0196085c2bf87028a73149c2b0853900b2051a299c535005200b429945678a4e158429c855380b6051a2a7c5e50386149c2b0850f002a000434b8e251c0604c40cb819103b206cc2df82610b7614f600b83d48a4f14f42f2850f05ab005409cc0011c4a149a039c0730c8a016409c854f0ac104e629c814680e71c5437b85e50a1e00540398553004600a42b085db0b7e09fc10b801701fa0f5409c82d50262065c2c245618a8a150c5e445538bca143c00a86a08a9f179428780150d4214f629a8023004e14ce32281a10c6907be34b86a10e821cd40f7453180ae026a296c5531d79149e0ad851f8ee604c228bc5490c65144e1d681e11c8114360f0865904d21c021bcc95706f20e5c0324509877601921fec34108920cba129c49108661c1c38983fd0bd1055e29981570a020cc2124c25304910a76011829c875f07141d7429d80021a74712829c85bf150c16f45079b22155c6cb44fb9b0a155c6c4427184e2046a274c91d1d1d139e6c985571b1913663918ca289a7155c67744c9893e019220cc1c317ed0a1e00784188103002c04040218a360082083c287020d03062a380c0885f151421744ad802a0bf223ec4f5112108d623e8234888b0984107442f8356187c2b443ed85d21e021e6c3ed01550d661f088aa85670fac52f4251906e159a111c2611c8902b6056804e840f11dc1f68064817b388c10e84450e1902b6032847b015a02ac10380bc8413198c3214107820e134c35e407b80f60f32102c4ad00c907360e687b8840713ec15941d7898a075a0e6c42f04120a441018205039a088c21742038cc215cc2a5859d0b9617c430e82e905da08242178251040615ac1aa839d0a2e135c33e42038412080c21742518ae6167444082e905d60f9c1ac42098b96152c33085f10ae6167c21782510992274414482ad027e08240c844d589ae13cc03244c98ae6152c330859f0b9617c42b0819281af1a0c06b44c1885a0acc4a9412f839204ba25fc3fb097b12ac03244bb89461094201436d8d421cdc3a3836d04f512e600b8a2089031ccc3a8848a88e31d940058387013e1cf435a89fe822f009c08b42dd8962016c49283750a760edc1d884070812057423a84e100c905161db83b1003e051416e80a3062d052e1a1814a889b03f42264159812a056404b446b800605ae2a8816a88b300344b444578d6a383403882ff025a2512226c003009d11163b585de871f0e3c032442f8b96152c3da442d8b9615cc364442b884e223220ac3b1132d00162a38004881b016406243fb8812101c1fac44f084201921f0c3e107da02520a5c547065e052c19643db865e2284196433d8a8e0cf2185c551084e1734187830b1d210f6629b840487a32e1c2ab8b828643124c708875106410f060f38874877f15645c943af84c6271a1d1cc11182e14146074051835a0142040c023013e020434a436f827610e4079436d864e0fcc1b1436988120d9620283538662257c27a84d5118a0192164c4810c4106262b681890ad10a962bb836e80a30644174835300360a9402883eb000e021c164435d870a197a19ec97f0c8e0d0c27c82dc86270e343ab4303843a00440e187a285cf0eb4170c38506bd0b7600f83131d220f7c0a242d78126084404d40ed90ea08c415d80ec82bb04940ae8128823f14dc258811f08110b3e63884511b41091e215894e823f) (ReplayFast.packedGroup 6 0x19c0738bdb17ca125c3b440e781ce319c32d8c790a8604f40118b6d069a06b41d0868f0ada092c489413d84c21f0463f40e784c2125c28488670a2606b45b440df808e0d6c06f8067068e306432d8c330a86039c0128b5f069a06b41d0868f0ad615b412582cb027d039e130869d0e260ce461e40df84c200a434e813d0d2a088c38980e70d8e07640ee81db0672058c0c88195044e1c9422280df0872119c10c832f067e159446e434784c2131c287849710ce06b43b48b5482670ed4099835b00ce0d1c1ab85810afe161601486288b03155c626457f8d42142c3a38c0105ce33c21a3c347189600a45fd43478a163482099c3b506b6019c2bf835702660d1c2ab84a396d6008c5f143478052009443241338266142c13ac5571905057603284a304ea000c0ae41bd8c4224445544133863a0d6c350869d0d2e142c3a387350dea1c4c35b81330a8a10142e683e30af20da42278065068e21c42e1832d0ad60e9c4e981971c3a121444685e70b4606f43138e17183115fe1ad80670ace15fc2c04583915e2d922c0c35717c22da42848c7e8aff00a4012857186ae2d622b3c6a10d3a1a5c3a387350dea1c4c35b850b026617341ef8d90826704141f8827f043a04cc6ca4423870a271213ac13704e9057609b815c87c7128c21143b58a4e0ed42b38451043e25fc1f14567876a121c1998eaf074e11444bf835d1a5d0ed61da85278fea3382263c2670b2d13160f0815a87c71ef41fb872d03c200ea1dac13906ae0ed45a9802916c50ed6011802517b10d5e0d383a113b21a3a065c38501961ebc293406792fe191c22788bf13a60f141f1806704a909661da8996840b12cc24f894e83630fdc6974101802e015c0d8810104b201341ab83550116048c75b81370409096600b81b104b1127e75680bf04711276227849e88d3015c1f6444d9aa21ee46ac44179ad2363436b8d8487ef155c69843d9941604a204cc3d9013206ba170c74705c10f7e3508747070a26c443f4221843a0882186c6f50e661d4435484ad07ee0c341fc43d382762082186c4e5098e118c1e9849c809721a40ea834d089a012c4ba41cb80021ad4350877b070e072c2c58e0500e2087408340f5842e03d431f413383860e1443f870300e21aa418684c5043a086c09984690cae105a11ec381047901ee07585cf0a8e0d0c1ef84270836095403d85c70e7e191a184c38506110af62e782bc8ac3380c4a3445f88be2efa187c54d061d033600f80cc8a9f0bac44442d18aee0bb444480eb05a1134e2698cec8a73004c5f844af802633ba1f9c00910c5033620583f3019905162a381450c8d0886110817c85a30b4434c85cf095e15dc227839709be080e32482030c8110d621a81cc88df009c23745338ab23332284c2630a1105e637a870702f21dcc33b450f84c6003428744dd804a1db20b4c171067a05a2107c74710fd05a6107816889ab0794481420f8ab613720b4c7f902d2083c65a416982d2135228ac0230ed9135626a8ca68a13008c0068508853b0874006829c897b06b43478625069a07542a289f682d305a425e83fb0a2a327c668826309221da228ac4bd02d20fec2ab8c9d04f6333225fc025027112f60b483fb0a2a12fc25e45158dae14546678673193d14562ab85150ce6327228ac6d71991143e01285088a17098c284c75d09af25ac72242bd89421ec20b4c16902e305c4284420f8aae32c20b8c5570ab632c20b4c4d702d21fe415e8ca719a200540b88ccf193e05ee10e8035802a098c01a8227041e1c343878e251c0605ec3b985e8806b064c0ca819703b200d471c85e8830706b42c0417199a217340c18c41193e098c0b882270ec61d740ec80250d1e2dd20b8c3a1032a05c45ba42bd857a13562ab8ca4880b173420242e5845600a44b342bd8ff205a426a8557057a327400a8ccd1992098c10e87630ee60b9215ec31d044e064c0ca81ab0c423274115860f0c16181461f84511d5e0af44ef44d5802a17340c18557199a30fc64e826304561d743b1802503b21a3c5b9420b804607ba0b4c16909aa082c65f44d589aa142665a84dd8ab2332a26ac0eb09a905a63fc83fb02d2135e65f8557197905a607584bd0aae03ac0b444d587f612fe2ab8168897b329c32d8cc686c71abc1b1449f80ca0d1c0d74229882608a206cc02b01b111f6001814a809310a40244401818e0ba422884011d5d0c2e213830b02860c3c279874a821725dc1a185470b1a170c085807b061d0e461a18547084e0e44323847d061d0f7e1ef807e869f1144160420b8ab632b20d7c34f065d05a60908cc2811300640d781d513fa05a4044820a86cb0cd425642c18b9a0d94160434f869e0cb2210c45106ca16aa017c01d005d0fee1fd8cba880b151418343fb8aae32e21ecc4a108450ece004876c84db13cc1364187830e04aa1b6c1c300221d821a7c44901a10d160e18ae0868313fc33c433f8d0a087410d86168657098c6664235846a0cb2078c0f101dd03661d580d8865310b427f84c0862f25fc3238439074e1aaa033c551084e050c033830e86230d3c18742dd87661422063c01f08520b741888345003e042c214844f08a20c4418b833f065214dc1fd806509b6031a16ec01f08520f6418b428182160b72103c05b096224941ba8e01040d05b624f8285050101ee21083f500f6)) (q (ReplayFast.packedGroup 6 0x46e2ab8dda810b0ffc198895f0561018625880c280bb078c02e80850a4e074c69780151aba302c1ea8c9d04ce070c236811b108e065c38082270322076415a826903d2315c16d820100c2121c1a782c90ad1074e17580070e5a0c2c1fb86c5090e3abc19983710476102c0e984ac861700a426240e58dca031e1338e44810b021418a8085018e078c0728be1069e0f5461a81c117d50396042805d06160c0406f4085818e078c1758085068e312c228895f1d5e001c1db8371047610940724347810a031c0f1805d07aa1f342fe826503c21d8c113819503fa0aec71e8580810b031c0f1805d010a0f541a38379002a0c021bccc63194a0d3c0e08d8c868f31fc666834f04c200440e182211be5021606381e300ba0212111c55718ee0c742ba8379076e034a042c2eb07aa001c1118347002a155c1cb8c41090e3abc0e9833306e202121cbc01504ca07843b18227072b070c42343478aae3194653834f0382364a111c557190633441a781c30bd637da063c0c7062a031c0f1805d07aa0c2c11183018386211c1138ae0844730f45f681c304561e32063c1e300ba088c18080c719da347c00987be818f031c014826300261f02063c3d519de12640638c86860301740f1822306020d1c00a802907aa000434d8e251c3e09fc10e83930f42332a1c9c2650c260ce424280c31be10d1e1ea8d8f093208ac0e187a886030c0400a802902710c0602e81e300520f5424c80110f810bf613087c084470f5417e8d211a4a088c64a42fd85fa36446fa8ccd002a09843dd42fd80520b546cb8499018e32a20f1c039068e01741808e670072078c197833112be0ccc15884030816023c17e833b0e690c0601c83470602341466b8bf50f86342a1c0c2630f810c0601c813900520c021a4cdd70aae37420f1c31908a2078a047cd750aae35da02ec2d105d6001c2e78369011e01720f1c2cf0aae31ba047c247057a12cc22785cf01d6078c0474347802600446734301984e155c615422384c2031e115850c8093088c5d2400f99da003c5c14039809200e41ad807a8073031c02482bd0b9e00e400483690892113c0328349065a0f9442840c7805e0c02024c02f018e012419fc451043d031e024835b018e0c0608e80388297052c00a800f16ed052e669800d17150126017830102960d6c024414b8072052c185c0110a710c060a5803900120b04214879c85830b045a8801516a90b06006800f17e10a2e008800b16a10956698800f172d052e017814a8447155c5d1414b8072088c00480110296004c623424f89e205a2111c2230a4e00e4111824f06b6003412a8049172d09561ad80390446093c00680490d9d093e29380150361088e01c822306b6019a111c0110446004c6784223895e08ac131876303c2004c67640c7890e031c200420b8cb63132078c48301e101f63b2838714d201f44ff41f79b1e07bc6f441eb82422fe20f1c535072d0776012850a83b731340f5803482bb34942be8df6807300bc01c411984c6144a044c5790a81021633d823a80330bac00c8089000d00e60428038811f03ac25e831d011e091c0ae81bd10e1021607584bd06b601ec04785cf010a076c0ee81e317ae04645b041e386b602140ed81dd01d612f403d85cf0b0a07bc66941dd81d6336a0edc08506b601ec04781db03ba196c62841dd81d6023c3c541db81d612f41ad807b03c60214075835b00f6076c696408581d612f41ad807b011e173c0ee808517ae2d8462481198416311a042c1dd01d612f41ad807b011e0fc4042865b02f2160c34e4085897a188c5b38c6117be008c34b89c51cae0e0463987c103c20eb44a4826104ba046404241dd81d612f40ee858506b601ec2e781f703de048467741f783ba03ac1ad807b17f233ac2fa874705ce34520eec0eb097a0d6c03d81e303ba05a413082230daa07dc6c2422381d612f45ab89890e260ce461841f78052108a0f1c65b02f21a744c4802916a905e60e2817883bb03ac25e835b00f6076c6088ba1053a091c6c341db81d612f42e781db16ae00941ef41db8b9e00a41ef419d8aa20c2a0b6c1f71d5d058e20d83f482af0e4c0b6411d8026093a06ac2ef0a5902d627680d5016a04720a8c01308ad04fe0b181e2827b05840ce41338b9a0f8c093c3690217112424e410989760192077c255072a1cfc16d862081bf155c61e40bf863a14dc2e681bd10e2060c177800702ba113c25583310a02100c05f81248177155c63240b7872225dc12a810b0af100e61ad83b501be114419883a7007205a4023826101ce02dc600821f1712008c3e08d20816f11444bf826105820cbc199895f06621a241588e3d01de08ec11380bb016e102c10a81090e26087439982fd1b29039e37184f70e86076470f84e88073039c1ad8451065e0cc406383690a760e9c160895f00c222fc15883c5047605442058e3d01de08c405b839d024e00e4137828b0b4a134c25487c4818f114418080c681cf11441b4853b05820cc41d3832f0666257c030835b043e25fc45f82b1078a08ec0a88e3d01de08c405b87e9024e00e4137828b0b4a039c1ae8c19174e11c46c540e786ba139c16184fa81bf0ed41ad813302d2037c0738c4f17ae142c4338023035a2d82073c0e71802142c4338025035a2d42073c26106b6184c36a889681bf055c130835b01be) (ReplayFast.packedGroup 6 0xd413c81b106b600e400c84511d5e034425d8169074e031405c80e71b2d031600c8eaf0072034422880cf0976155c1bc8cec81770cfc00c40b79a1607046ec40a38abe168a04cc55717a101ee00980d2806b01ec01a407f87d60e9201ac0c5007100ce3f383410661007633885fe803300e400c80a307fa096403d80b680330c7400c801d1a5e00cc0de815d18ae2e4c01280130176108c6a240338176351462b803905d6174c2e68133018e32745c98013004a27ac0f78741089a357424b887e803b006400e8c6300660414099810b18f631fc131817b0936312a019cc3f04c2219c24d819708da312a00ec0bb0072069c18e8019013206f40ae8033020a2884085800900fe00741158bcf03ba37d200ec127007228840048035004a142c2b3801d1a4100d65e88263093607c401a8b8280ff2e8c0ee8d9080670c740de815d01aa004c0198ccb1be22f3c1308025093607e468f4033863a06f40ae80bb00660fec5dd82610f120612019c31d037a057400980bb023e03ac03f8033178e379c68a87890af9057616f8182813302ec00c80390b9a04cc06a80c7002602645e78dd3004a142c0fb80eb1be902660998099023d049e6ea8bbb0f9e3a3a08fc11f0346126c433832a823f004c0b4826106721c4c3c48bd106022e0a063c54503061a3c1d0861f018d026604c803881ab363c652826110ce126c19c81ad19da1c4c4c48ba2818f079c11940198072049c00c80c581460ff412c80b7868625fc32380b7035e058c0998995073203ba00cc0c50176006436240bb863a035401c4019818a049c00c803905d6031c02b81331c7602ec2ab81db190503c611981530255031e621816904c6126a062c03905d6031c02b8e3b018e047c0628133063a06f41fb85571a8e338432d8d550a86060c5cb8385067600ec3a385b706bd031609380c70072015c17580c5063a150c09981bd030638ec01c8a21001203c42ab816d02ba00d4287821d17a505760b68bd513120572078c039144200242ab80f0826704cc01c40f19b2e07745d240c5818e047c0938579080a0c740d384bd037a03c408f8039144200242ab816d02de031410e80351bb6196c6f7416f9b2e36241618d92823f00e40d0853b023d031e063801900720564017816882b315d40d040c7824e006401c831d034e031c06ac3b9034202141ee853b04ed031e0b485790a92068c2c480d5018d049e00c810b85a2173c01c80eb063a069c03f810b02d101fe18e80eb0072152403f410b80ae29d4259894f0132042c0de84e109be04a410180790a6a06ac0c440bf817e2e1a063c325031101fe0d18189013206f200cc0c700fe0064362855718e2320c0738497021b16cc2db816e80ff031c03d80c7003201fa078c5490346062203fc5cf007203ac18e81a706d2026408581bd0a46128403f84df040614d40c481a30aae31c4632820b18ed031e082803907720684394853b0892113c0ac852304ed00660828019018e02de01c83fd072206f42a3834312fe191c05b8871035e09441ff83990509031e03d8019817203c42ab810d1ac2006412a8b9713ba00940ec80c681e302e42ab80f119c2351c6988d61092e099c3b440f181e21f44009812702db34940ee8b86824f004c18082610382376c6fb866b0ed103c66cb8cef0a1e219c0d68ba481a70e1470a887e818b375c691865b1bd902fe32d8bca8173173c01c82bd024d019e1248e5e807300bc01c80a300ce00e2051c2a905020cbc19883b7014502161d8890480bb152c2a04039810a1b34042805d007202fc05c8d4501e2315a05cc0b9017e021402e80f10d8902fe042805d017e33740148009027102fe01480cf010a01740018009017203140698ce3017e039664281e1018d034e02e80b9010a000c0678039017e000c06280d3005200240f080e481a700a400180091a663284000869d1c4a1c1c271862b074e1fcc06940b980721ce4042c05d007202e40428c2702da03c45f0416d80ba02e404280cf000600e461380c5182602fc61b80cf18722fac13283390e261e242b84085817201740018009007202146828d1f02da03c4625416d8072341406287bf1a41021602e80b902da000c04281d301e202fc0048c3f03c6008c00b8b6883c7099434d869d1c3e1c1c41741d3800603140788c7e810b00e40428c6e82db02e40b6805d03a6000c0628029001237d40f18ccb023e17346f8869d0af9078e01482650d36387c711839283a7017400487bf00ba000c0b680c5019e02e400481d3017e33320e9c22b0e4a0b9421c821d06d217346f9416d80ba02e401c8dd31aea00240b687bf1ba905b66e9822b005200242e783690872113c39282e50d3a05a410e8519096637442608dca817302e437c80b900ba000c0b681d30aae03c45f141d3807202145ee416d817201742ab80cf00120d5c25f8b5c8173017405c81d302da155c0788c4c83a7000c0b6800900520e0406287cc82db00e4374408588a20bac04240b980ba000c05c830b001203c40b6855704460d5c16184a319020bf42e6811f188105b602e80b901e2000c062830b04e903c600184510842257c2438eaf0a760edc0b684b101e2129a05cc30b00ba000c01c82eb0632155c63882cf010b10844af8eaf010a0f1411d8501017102fe05f811f823e081c2588369060e101c22783670469)))) (q (q (ReplayFast.packedGroup 6 0x38c716813b12f101961a28c7e805b00b403f821100ca33e46dc8db7068a08ac11381d518d10196016807f00ca06e402b83ed023a09d41364065842207540c58231045e053c2428057094a019412b8123026a1354031409382ca053c049402d80ae0fb404d807f02ca06bc0ec81e703ca024409d80a9005903c61808db8805b00b467c8db918d2143c5d7402d823a06e4136802d045608346e9402d84da110401686fa81530fb41bd83750a6a14ec2ba837d07d203fc094825704de0a2414782d30466064c0cb80a908da33e2054c11d0372068413681b508821dc4205855b0bf237c203fc05703c601fc0c680f101de1e4c242827b07da0e84113823301520934199844708160fe43a487531c1a1c5425682150ab2096a077c4cb01dd078e0c6807f04f6015c1f681e302c9084627a802082cb065413582b7012503c603f8211009b005c026408b832a0f240b280f0809b015c1d081ad0d1e079c0c3823301160924026421184f601fc0c6805707da06bc0a9826b03c707642ac81e30aae07c66d0803b1765078e6b78c5d0a1e2e6a0d7c057030e079c049418d80ae0fb41768147023a09ec2ac8557060236fa07fc137026a0e9403183e7035615aa049c0570a62024c108819080ff01fc07f4175813607c40ba40ff829e015c26a87970782018c09a8123024a095c07f418b896e148c26588ac81ff053c02b81f10dbe05d411382150e1e380c4f2810680ff0bb40f18485094a053c1768057028e094426a87970782018c09a812304ae0754032c14f00ae0fb41138e2d0872062c07f81af05ba019403f85d90bda0f841f78535031909ee0dc855719f9096612c8d3883a7125c133867103a61f841d385b103b20cb413d89e28593155c6f242bd816e1cc208dc11b1ba90ae66a28d471a9219c413389a08567070c17a40c592122b143a682271c061472021c3b9065a218c0628043043e07e61dc832d03f21ca2158c5571b7d0ab670887510d3a0c8c37142a98ab22f3a14fc3210a490a360138bce82ef156c0bb409b829e015c04d86c2850b19b46e142778ab209da106c2270326065c14682851c8a0834704428d89221d6428584370752009c5b44285804e00b45b642818ab617da13dc563032109e66d485571b4909a62ac826884ef156c63e4275805a04e2136cb69004e04e20d0c3011b2104ae02c812b03420dea134c55b1bc109662ad8d5a84ab155c6b6424b874206b434780a904960d5439041a182a60244135407f80b217b403f837681c700b422080e2825704ac04dc125051a068204ac05901360254159837484a3016428d83bb115508ee2428eb683d707ac5ff421f86620084447415d99fa048467b405582ba087c43b8055074108d601186a10ea61d1c39a823505ce335a11ac5770a9e122c66f42238d3a1a843008525190d067e02d857702fe067a07dc4b500b603ec112420b84c613aa103c0b71a01081624884dc84072de40ffc023014103be27a84b6818310544bf80c10c8d03a66798cd717ea342c3e8838100462df201bc0e901f60d4c01b40c1818209e407480ee83f30bb402b814f03c60f84252826c83ef007c51041f189e612dc290845483df25dc0de85d081ef0bbc07b86ac83c73ab40a786c304720a3413782ad0c19074e338849703a506a6177820481ef016417784b1093e14bc20f8403080e04dc29d80f681530e84125868f035a06a42b6856f0152150c55141dd802e03f41d081ad0d1e08c417c804c831f07640c741db875e336a0eac14f14561b7a0e9c26706c5073e113836e8143002c05041bd8aa214a41a8861d04a100162e68004837315642ad8d1e835f15d402c82dd09a20dda0d1cc010ce22ffa0d0c39b04dd062619e8162830b104c17b41038426040c317409981322f520bdc4910a29058e24780b70fa2058c0bd800d030a0c046cb41858aae09ec6c8417b974a09ec5d3416382c605ec0c1c1c301a105ee05b835b06321afc0b4816f02f6061420b81830aae1b5c6c94185801a071409081790f0e1ae44c48765070e27fc63283a7013a17b20c1cd890aae105a0bdc3a30dae30520b7c00d02db008c09c41638fa20122085c6c3029e071c085413d80f2018c099c135024503c602b86c301e1049e0f08452821712dc26d8122820f0b5c0c840b780321f7419e8107016e042a08fc5c513b102de006848f0032070c18080d1016d042e083800d06b60064085865b038a05e40228e11073e07441c38765074e0cc46be82b90b6624f2085c0190213123c6bd41078fa20064247833d173d039e011808107a6387206ac723044e0112038c1c300220cec28c838d0ef61ae42c5810700e1034e1c2829a81a30044067c849060502b6708829e8097005c00c821f069a075402584f907b614a4056407b838606e2018c491070a01ec4f68030818f1244219406f80ee01ba062c057003217b4198809502aa223a056c47b0a4202b205dc12d03fd02e60e78e110ec902de6c186d71afd00e609e8114806b0bac73784bc8033006422880390e5202e401a80b707f502e600c84510072062c198832f12be0ef42418108816f00bc00c845112fe02ec01a8745023a031401a80b9016e031c2ab83011a11031e68281c11ba100d601a801908a200e419883bd0696004c1978333084a08ec24280d2806b00bc01a40c5869e006201ac01906b6) (q (ReplayFast.packedGroup 6 0xb403f807b1b6231ac5d9878902f101ee282882880f3359c0908d6c800f019c0438007053e05a202fc14f0265001e03d802d01b6015c23480790a7e001c00b805f00ff135402b814f0f2e0f0409e407980f2017c1d0868f09d6079c12b81010465017e2ac855b04ee37c46c7805f179d01e626a85730f2e0f0403f807900c6119410440db805a032633085cb0ae6135406481950326079c0d580790896254a064c6610a96172c43980790ccd01fe0a7807f0d8502c600a800d173901ee03381b9005a01ec12781050742089c02886230ab615646f480c91b1d01ee033807b02d20a7c0bb407b810e11a403d409780762f3a043c06702ed01ee2ad85591b1e37a45e78383050d019e033827904d2019e021807b10c6002402c802d010e019c693857705da0cec39a80971a6e1ee40bf8d3a812f0e3417f841310ee34ea033c863001201642bb82ed012e02c403387b910b5019e112809710c600243118067059a211c1308227195e03261818070812f0bb404b87b9030635aa04bc1c310c600246b38847044e019c26c4087810e010c03d88630012016401682ed01921ee400b809701b608a45ca40db8aee009c350855b02fe357a064c087008601ec431800900b200b400b8577012e21dc0648027077d0326350869d02fe14646a940979716009c08b815b0dea147a043c097008601ec4318087005902c610e82c502fd021e004805901620bb43dc85770ab2156c04340b18012005c2ac80a90ab21494399869d004e0c7c0f68bc681532e8c06a8d84812f010c03d8097005a218c00b80090ab232745c98d2f0c960cd419d837d0e6a0bea04bc04300f6218c0048059005a15dc17685590ab6025c3dc80879b1e021c6f8409790c6002402c85770c46019c6618ca500e2021e19d817e80cf218c00b800900b215dc17684b50a56192c4ab83a50a42097c09b8125047202440338191032a03240cb8227010d01fe1eb807880f7007c431403d88160d92018c2a31a6100b6016803100fe025c03d803c814f0af4142407b82d2029c142849704ce123c03d87070e0a384438c86e30c6216cc19e8d7c814f0b246f1403d805a00c404b8169007a01fc6898d0f1a0200cc0e98d10812f01fc018802d10c601640ac83b90e52002400f8017065a0ccc37684d5016203e404b80a703b20e54054407f80fe00c606d8111005a0374077803d02d2011c0858495002a00c401983010571042e178810b02c6046a088c0dd01de00b40ba40ef81ba036c016886300b205641dc872907e6005c19684390dda135405880f9012e029c0ec8395065a0ccc0ed80ef018a1fe2077c3af1a35037601680dd01b6010c077875f0992044400a812d0ed23682088c7691b4503be06d804301ba00b40778169002a156408883011a8903be06e802d02d215646ae829f1ba9037643180170012010c06e80ef025a0c0469e412d8aae0c0469c40ef8ab603ba079c0270d3903be09c802705510376140881081b700b40b280db01ba03cc0b487d101de0cf469481c304e103be0b48265092a031435f852508721b6c08a813b067a062c07740f3805a036c0b280dd02d203cc19e8d3281e71afc19e8d7881bb218c02c83b90e52002400f8017065a10e424c86ed09aa02c407c813b0a0e25641808c9681b700b40b280db02e605a406e8267092a03cc0888d3d1a7200745a2807a8223099c008807b055a1c1a079cd351a8e0afc6a240dd8a4a1d4448488cd04ce125436d8113099e04b408a813b022238440c6829f0dc61b9c1e58461087213b409d83450382089c06e8e8501e629520c6c18d1ac6007c2b0807a831b10e4220843f18e2062e0798227068905ce016816501b605a4418810784c2004416640db90c60164004801f002e05cc24c818b01b6125412c8d27057e34c206dc4950a4a1b6c3a8869d022a242409d80db0872041c632843f18b9041e08383cf01e5062e5b88ca3004e1a7c03d4173826a35ba0b2c02d02ca05cc0bac03d1136011c0b48175101a05d401989a103161afc67081d319b9062e68486711a0905d667186bf1a1505ce4318729003e10e46698c87018a33c20b2c02d02ca06e42648cd51912339467c8495003e218c67981f3129a102c67b824106fa1b9c3a187410db211cc4a34165837233fa09ac55b1b2d04a65d785571765026e12a8d68808706e4340402d805a015c1f6809b10d2047402180e301fe35042478d2a81ff02dc1808dc881c7081c66c40438086026a054cce9075e343204dc02d00ff09a413c402d80ae0fb40168869023a39ac04d80e3015203fc085812900fe123c25f8b8e825331145bb820519ad042e671848f1a9103fe6998c51171634a40128491076503be62f82b3173902a6071809b00ae0fb40168869023a087c04983a7077a07640f38091030e121425b80a9026e25e2071c0430059026e02b83ed005a21a408e814f0136041c0fc8485038e076408584b704ae148c45683a7015239043a240a98152058c180811a815302a43ac8e6681533904685407f98b6315419d8491041d00b6016806584b2156440a404d80220c02016c02d00ae051c0d282ed00fe038c22d80a9009a1214077879300c902a66db8c691b723674221822b161901960dc83a1035a089c119824500ca02a422082950f961f240b987c681c7015c0a382ed029e05d2054c0650882) (ReplayFast.packedGroup 6 0x3c0f0811d00ca019c034852b0c960e9c1be8203082625c40118557170d01a65b78c870046104c111406784c20bf432c80230e0e12045bc406583c22e1401181ff05fa0e9c2958c90801f33b40078d1d1706018e20980230c21017602a805d053a21dc22c86f5004600342bb81271b1a214c0e181310f4a379c039819706fa064c0c8811f052d017643b818300b32f342ab8bd280af0a746e2404f97e200645fb818517f900ee0058b7c804b00646148c0f0ce6308a010c03b1b61007e43b8c1c803b03f400b838500220eb4173835d0e7a0ccc35a8e0d009e0bfc04e840b017601b2003cc1b0aae307a001c00300320194001801f06b6001c25c824e800f007c1ad8003000e008400e8169004a006402b8bb301aa03ac6d84057803e001c0108003024203ac01dc01910510096001801901d60572010c01f0006008425c835b049d0086003801f0ab20d6c001801d02d206e4075855b010e03545e7401d8006006453a894f035211d422e84f90041001e00380590005001e02e8025003e001c1ad8003003200ec0b484c909d6007408e80f10a4a384402b8497021a1b8a00ec183003900ee02e801f000e000c00c81f700c635a425c8093175e076401d4063800e007c1ad80030032155c6b684b9012607640f8405780320ac200ec35b0032015c6dd8db5003a36f202ec01f000e0d6c02e806302d209842ac84eb0112156c2378bce80c7007c003800308d2156425c809303b2156c04b806680bb007c012835b0006015c02e81690a4a09842ac84eb0ab604740798bce80bb000c510800905021564131855b09d60a3428540578a8600b42e6801900c6050c213842b09e6117423b8479061e163c2f84025803e0d6c0128169020e001a016c2ef0b9a1a9a012c025000628840048057003e001c00c82ef005a0fb40a381c3012607640db86ff1c4a05f410e8d6b00762ec2016c0250006001c01680890586021a016c0190ab601fa00ec263003a125c3d587ad0db6384435181130dce01a42814025803e0d6c012401f8006006400f805d0059018e213846b02d617342a684d50f2e0f0403186650bf217c414882890526022c0ce83050145022e0a7812280bb000c206800300320174032407f8bee36fa02ec00700ba000c03f8019038205c202ec0030032022c02e80891b75022e00c805d0112216203fc57501ee12c4095405d8aea0bbc2e6805c8087376c2ad8da2803f007c03f80030032019400180190086022c41680878ab6021a045c21d10c6002400c81c50bde07d40be817104ae1bc407b84b11d6e380c0a9882304d5007e00f80030032216c044c55b0ab237c200fc01f00fe1034001401f803e01fe0018019005b05dc42f401f8006001c00f802d00b3006402c884b1a79016600c855b108100b602c802d002a00640b8840f010e36c202cc015003200b42ad81710aae103c6d6402d80b2173400c80f70962022c446840903ce10740c3815508b9007e003801f004b000c2e682ef0a8a022200fc00300b20064177801f005a051c012402d80ce35b2012c003003e030c25885571a5e02a4652401f85de17342a2854100b2109c0de805102ae0b7400f8375012a0dcc27e838e803f0dac18884a6800f000c00c8042800700b4001814d014e00b40018007003e0094247814d0dae1d143398348804b0094001801f031202340d84025811a000c016814d011d007e293802d0006053400f87d10026399c35f8169012607640f381e50136087c048880300fe00941e8407f9c8a1db412b823a803f149c001802d00fe053435f816900ae39ac00f84d28137015c0a783d7027901fe0168003029a0cf467340459ae202dc6954007811a00b4001814d000e011403f81091b8101fe0228007011a00b4001814d050a196c2828d80808b001c0168003029a038a003c003008a001c046807f091e13ea03fc003000e02340228163005a048432d8d30808b00b4001814d0f3e000c3e8802d000601140a6845e808b00b4001814d0e8a00b40468003029a001c06a816900fe02c43118093043e079c4fa80451aea19cc0384045838a01144228233043a10bc37540078f8a00b4001814d011a399c0908cef070607243e8808d19de000c257802d029a399c003802d0006053435f87af02d206dc0ec8092800f001c66b408d867a000a043c5591bd101ee0e2858a80cf15642ad8d8e80bf0cec170401b802a0cec1844003800609e4134800380062094001884e800f336c2828ce0800700b4033808702d2023402f80070d02124c2bd862304c2149404d86db1c221d4408981150542090c39583f902760df41d384ef0796102c23080d70006006c2ab8603017a36d200dc07b1ad9000e120830f0006006c1ac409b89260734205848907f20df43a686f303010236033800710bd021e016800700be019c42f86810af6188c06484690136005403d85571b6a087420982c50ea61e4411f869080f700545808dbb043a104c16287530e6a1e4434883f90e2e0bfc24684630479017e003806700be00b40b4885f02ba01ec24982610ed201e203dc22509260984292808d0db61d4410b872b019a0fe202fc067000e017c42f802d02ba11a403c807b1b6236ec28c8383082608da02fc02d00ce001c02b885f02ba13542a2846900f2021c1d0868f09d6092c0f3825700c6017c1194087802a))) (q (q (ReplayFast.packedGroup 6 0x82c00f4015803e005c0038015003e001c00b813900520774636401f803e005c0188509175500c600f8007002e00840188011092204a401189690e9e1a8438387130f562bdc3a987470bd23a3c1318eab06c2040c3b040319b4614245d44015802a00b60288d6e80430134010402586fa20e2010c017000e007c02881ad07421a3c6b7822703b20ad41818dbd0a8a00846d5802d0aea07a46d9820114ee0eba010c2ed028e016c0298cb701fa01d4636401f802e001c00dcbb508b21c1c0e189931b71005e00d86cd003e006c01082f102de1f4400b8b8e8043006c00f87d10022001c00c80211a82353c5c8804508fa191c1d3802306da095c13380e702bd008601080250042008c0088775067a34a2012c02300223524699847d0c8e0e9c70e84cd06da0204242885d02d100863e88b9900422e2a00fc0070036012c00f802500460b52012c7bd1725007e02580850156009400f8d2f0386027c0f080330062202440282cb03f500960088b8b172603040e1862716c500863e88317171d006e00d80210fa20a2c18040218036001c06f8c388037001c010801b004a1424010801b03121f445dd40258312375200dc0210fa200640038025003602dc5db800d01fd006e13186590e0a1c643168e1f0dfe3894383875103c2084c3b184590432086c1138195032607f40cb8299067a006c00a8e170aae00d43e181bf045a257c38d84390e3e27245084025800e00843e88025024e00540658bc0804b00843e8833d024e006a010c0070042012c01280150602006400a8de316862f4401184590d2e1a8437a87130d6e180413f84110432086c0e18057013e04c412e826100d6066409f4025804a098c0258345044e06540ec81bb0e0e116419e8ba2804b007c6c84021810a012c0108015004a00d613186590e0a1c643168e1f0aae084c10a83810432086c1138029032a064c0fe8847015e0a641cd82bb037e08b438d871f02c2059c3f64025802a05b404c40218042098c32c87070096116400f80488043012c19e8127174d007e042801908fa0d0c0608037034e0f6c2e48ab503dd003e13284951212003c10a401b83122e72009c0230081003e0e78114800f001c0078cd517de006c00c8cd919a6337400987d1046a2dda00dc00f000e0cf466a400f801e001c412400f800e003c36b801b1812007c601865b10ee301a00fc6d718120a9460381211819006e00785cb0dae001c19e8877006a052c00d801f091e34b200fc035029605e432d89691715006e6a18b8f1a52008c429400f800e003c00d833d091e300a00dc00f000e0cf43e8814b02da005e3e8848f1715003e003800f00321cc2007c0070d9a001c3a28007028a01540a581b1001e1c1c00b81c31325005e5c980631ab1003e24084591729001e0078681001e001c0128017003e003c02e802101d6060c00d402183860164027802080bb070c0088d631b3203ac0e8839f1b360e341e18d9d12660784429807705b1006e6b28da7039a102c00d40599aca034c6d2404f870e0a6c0274017803e003c01280170386172c2e9801100b2198442382270f52095c3334059838600443118059020a017403380650d1e04e40ec863d00f21c1c1c2805f0d7201ba033c0230f4a072c1c28d6680cb2eb40388b9a80bb358c0388d9a802f188c00881c300ba211410b821d1ad60e143d28bb10d1e005c0ec81510dfe18f202ecae915da358c6cf821d0826088438182610619009600f800f004a172c17480511cde004409c8023009e2ea40328bac80b305a413082cc809f36746d681211b6d00960078011038601440678bb1024e36d200fc00f004a2fcc00f821d0022070c0be86f50d72088412b826117d212d4325805b06fa0f62012c00f004a21dc0278ce500b233d418d8141191209840758517044a0e3427587a516f501660278ce519f60bb402c8b7b09e2154c64440598826004c5488a950c46008c34e86a10b2a25c4389878f0ea61cd40cf838b07121a441fc87171912139419b826119fa1dbc10a86070f6e0a0a027c05116f601640278c8880b3002c01182fd19f1013e32580fb009d009643b80248083027c0204025801e009202bc1c30dea1c1c3898131036608540cb818e809f0df43d24025804a13ac130853d030632ca012c1290046049c0418db4801f003c02b802517ea0cf402786d703d500963e8833d0582009436b85d30c4606246078c25081e01c2012c1890049015e007805710ee0064616801917ee10640684057801e0c54007814510ee015c02c86730aae30ea02cc1831829015e60986731869003e00c833d001e1f4402c80b7008a038c5db80b10046015c36b88531b81015e00c80b70fa22edc02b80e280b30cf400787d100b2017436b806700d2008c08e896900021a8438386b50e8e108c03e8cea80d3019c0118ce71a06004c00086b5071a04ba033cb7916fa2e0409080be80bb003c3e8805d00460474350806700d2008c3508067084633b2034c1e1075a07fa033cce70ef2341a02ec7d116f22df40c28b8480b30cf400787d100b204740b68ba3091e2eea02cc0590dae188c093805d0ba6019c24780711771019e5d08b9d00cb0eb405c405d823a1afc093840f177101660c1812700b1003e007805d00aa006468781e119d22dfc009802305fa323429583a703fd003e02e805510ee) (ReplayFast.packedGroup 5 0x2c000800f802a0c6402140018016156428887130e0e1bd4015800f0aea005402d855b020a04d40008bd4801f003c00c400b8ab21444389802b0d421cd43a985cb002e15ec2a58661039a15cc20583f9090a254c21682570426085c2f9847f0036002c6ba401b80b6097c08740178ab2144438386f500561a8439a801b001e35cc5dc833506ca102c00b401b8b961dec02d84b50a56192c2bb895706fa0c641e384ff0c82193403d8d85050e2f1a009c005001a15642888013086a0c642ad804d00fd004e37a8707001e004c00cc04d1bd5004e1528dca801f07143be400d800a00340c1827c801b0014015808301120012000c3350056027c00980010d420a1c0cd86b10e6e0df401f8377074e02040ff8327054e02d2003c007001e00341df8004802f000435a86b1013e070c2de806b01ea00fa007c007000a00261718005005604e2003c011000a00242188009000a001c3bf400b9b962eec01e81cc80130014005800902d1002e002800b001e00ac43b85330702156c665400f80160014015869b0002387c71282ab0ab9002e00280098a221492003c0270ab22d62002c0050d02001400c800919b2001c671800b19ae12445f787d116ee145418b814a8017012c0028009000e338c5f78b77001e33740f0800b00461a5c0508e03074e29a41968331002e336a007c00b0046039466e40098096006c00c8005000e003c00480e3003a008400f8d05001605ea010c25317e9007e00f803b0922046200fc74f01d100761298b7c80130f54004801d17f62e0c011850a803b1be41ea8009003a008c1c0401d87aa002402d81e10f8616b45b08227032a07f415782bb01da02cc091400f80360014003801d001e341401d80e8801f001c002801b003e011c00c800f145e2fdc5fd8be704c6031424a843906620cbc1db83cd067a2fc45ff80750ce21f84377843b087a00cc40981df0f560d2c05286db098600e2007c0050036007c00c80230042343c647800b0292098443586d91c3e38cc0078c4a8043001400d801f00460cf408e8380803f00645bf8b5117062dbc130849503c21f845c3401d816e031c3d5849106b605a4132864f0c620f442aa81a317f5006e002800718022e24690800b00461a7438382fd03c232540ff8a69074e0eb468d832d0662342c00bc47701c1005613184d71d1d001600b8005038600446028d39024e189c5c681dd18a5001600b8007000a013461040058036082c00380170042005400d80050416368a002cdb90022001410e801f005900160088dbd000a173400e83df005231b200fc0ad05cd00166de80051add006e0088007002e0c0400d4015802a)) (q (ReplayFast.packedGroup 3 0x19ac70e4007801a00040038005005601842888713048e003a000c005001a00040058013005615642858de280170014006800100260eac01585d30d4214444ad8e1d0e6a0df42428015001605e45e18b21163e35ec19a837f06ca075c06c4013802600ac350855b07563874248895b06fa0bcc41c8d96802700ac1d5895b06fa38742428013002b254c0c0825704e5004e015800b0756256c35082f30ab614440bc8d88801700ac1d5802512b50006002800d000e004c000802b0d42002c2ad804d1bc9002e39a800b039a102c00a8d7106ca2eda00ac4b5065214aa005c73510ee35c46e08313176d000628887130056) (ReplayFast.packedGroup 1 0x178003000a06e400081dd06ad0006008800500120014163800d000a0004003802b0756))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27040 : (runProg 6 (evenMask 217) (s27040,get4 s27040 0) p27040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h83 h85 h89 h116 h119 h123
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s27040 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4808,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1236 96),Z5970,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2130,Z7094,Z2130,Z2130⟩,Z3006⟩,⟨⟨(R Z322 u5 5),Z5116,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u32 Z1531 32),Z6338,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),(R Z7395 u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 Z605 74),Z5311,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1749,(R Z6593 u123 123),Z1749,Z1749⟩,⟨(R u112 Z2436 112),Z7539,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3519⟩,⟨⟨Z921,Z5697,Z921,Z921⟩,⟨Z1929,Z6801,Z1929,Z1929⟩,⟨Z2750,(R Z7752 u123 123),Z2750,Z2750⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4902,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1333 u10 10),Z6020,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2167,Z7144,Z2167,Z2167⟩,(R Z3101 u123 123)⟩,⟨⟨(R u6 Z356 6),Z5173,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨(R u32 Z1576 32),Z6384,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2327,(R Z7443 u89 89),Z2327,Z2327⟩,Z3327⟩,⟨⟨Z659,Z5455,Z659,Z659⟩,⟨(R u51 Z1782 51),Z6635,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2477 112),(R Z7563 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3615⟩,⟨⟨(R u83 Z1018 83),Z5746,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R Z1974 u70 70),Z6843,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2783,(R Z7774 u123 123),Z2783,Z2783⟩,Z3864⟩⟩,⟨⟨⟨Z164,Z5007,Z164,Z164⟩,⟨(R u32 Z1431 32),Z6152,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2204,(R Z7305 u123 123),Z2204,Z2204⟩,Z3152⟩,⟨⟨(R u74 Z504 74),Z5220,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1629 32),(R (R Z6520 u89 89) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2347,Z7473,Z2347,Z2347⟩,Z3394⟩,⟨⟨Z737,Z5486,Z737,Z737⟩,⟨Z1846,(R (R Z6696 u119 119) u123 123),Z1846,Z1846⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7705 u89 89),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3665⟩,⟨⟨(R u21 (R u6 Z1098 6) 21),Z5814,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z2025,Z6862,Z2025,Z2025⟩,⟨(R Z2866 u52 52),Z7798,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4148⟩⟩,⟨⟨⟨(R u6 Z261 6),Z5071,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u21 Z1483 21),Z6292,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2243 48),Z7357,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3189⟩,⟨⟨(R Z534 u9 9),Z5267,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1655 96),Z6560,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),(R (R Z7520 u89 89) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3454⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5541,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6765,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2672 116),(R (R Z7732 u89 89) u123 123),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3738⟩,⟨⟨(R u21 Z1164 21),Z5862,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2061 112),(R Z7064 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7828 u119 119) u123 123),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨Z35,Z4825,Z35,Z35⟩,⟨(R u96 Z1245 96),Z5990,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2135 u73 73),(R Z7123 u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R u51 Z3016 51)⟩,⟨⟨Z330,Z5137,Z330,Z330⟩,⟨(R u96 Z1546 96),Z6348,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2302,Z7402,Z2302,Z2302⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z622,Z5414,Z622,Z622⟩,⟨Z1755,Z6600,Z1755,Z1755⟩,⟨(R u48 Z2461 48),(R Z7544 u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3525⟩,⟨⟨(R Z933 u81 81),Z5707,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u6 Z1937 6),Z6805,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7761 u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4910,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1363,Z6110,Z1363,Z1363⟩,⟨(R u74 Z2171 74),Z7149,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3115⟩,⟨⟨Z386,Z5185,Z386,Z386⟩,⟨(R u32 Z1581 32),Z6392,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2333,Z7452,Z2333,Z2333⟩,Z3335⟩,⟨⟨(R Z669 u73 73),Z5460,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1796,Z6644,Z1796,Z1796⟩,⟨(R u112 Z2481 112),(R Z7689 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3619⟩,⟨⟨(R u83 Z1023 83),Z5750,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1989,Z6848,Z1989,Z1989⟩,⟨(R u51 Z2792 51),(R Z7780 u123 123),(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3870⟩⟩,⟨⟨⟨Z186,Z5056,Z186,Z186⟩,⟨(R u96 Z1445 96),Z6160,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,Z7315,Z2217,Z2217⟩,Z3156⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5236,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1642 32),(R (R Z6528 u89 89) u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z7483 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3427⟩,⟨⟨Z747,Z5492,Z747,Z747⟩,⟨Z1851,Z6706,Z1851,Z1851⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7711 u89 89),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3697⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),Z5830,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R Z2029 u119 119),Z6875,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2890 u119 119),Z7802,(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z4348⟩⟩,⟨⟨⟨(R u6 Z267 6),Z5091,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1502,(R Z6308 u89 89),Z1502,Z1502⟩,⟨(R u48 Z2253 48),(R Z7366 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3207⟩,⟨⟨Z548,Z5280,Z548,Z548⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6569,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2404 48),Z7524,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3462⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5586,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1901,(R Z6775 u119 119),Z1901,Z1901⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7737 u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3759⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5869,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2070 112),Z7073,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2985,(R (R Z7844 u119 119) u123 123),Z2985,Z2985⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4854,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5997,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2141,Z7132,Z2141,Z2141⟩,(R Z3022 u57 57)⟩,⟨⟨Z346,Z5143,Z346,Z346⟩,⟨(R u96 Z1556 96),Z6365,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,Z7408,Z2312,Z2312⟩,Z3317⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5423,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1760,Z6612,Z1760,Z1760⟩,⟨(R u48 Z2467 48),(R Z7550 u123 123),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3559⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5727,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1953,(R Z6832 u89 89),Z1953,Z1953⟩,⟨Z2770,(R Z7765 u119 119),Z2770,Z2770⟩,Z3849⟩⟩,⟨⟨⟨Z146,Z4932,Z146,Z146⟩,⟨(R u83 Z1403 83),Z6116,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2179,(R Z7165 u123 123),Z2179,Z2179⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R Z405 u70 70),Z5192,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1601 96),Z6400,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2339,(R Z7457 u119 119),Z2339,Z2339⟩,Z3351⟩,⟨⟨(R u6 Z680 6),Z5468,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6652,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2485 112),(R (R Z7695 u89 89) u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3637⟩,⟨⟨(R u116 Z1035 116),Z5785,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2004,Z6853,Z2004,Z2004⟩,⟨Z2797,(R Z7789 u123 123),Z2797,Z2797⟩,Z3875⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5061,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1452 96),Z6168,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2230,(R Z7343 u89 89),Z2230,Z2230⟩,Z3165⟩,⟨⟨Z517,Z5258,Z517,Z517⟩,⟨(R u96 Z1647 96),Z6536,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),(R Z7488 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3436⟩,⟨⟨Z763,Z5503,Z763,Z763⟩,⟨(R u116 Z1858 116),Z6734,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2556 113),(R (R Z7723 u89 89) u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3704⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z5836,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u48 Z2039 48),(R Z6880 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2942 u89 89) u123 123),(R Z7812 u119 119),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩,Z4720⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z5097,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨(R Z1515 u89 89),Z6318,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2260 48),(R Z7375 u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3222⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5293,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1712,Z6574,Z1712,Z1712⟩,⟨(R u48 Z2411 48),Z7530,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3491⟩,⟨⟨Z883,Z5651,Z883,Z883⟩,⟨Z1912,Z6783,Z1912,Z1912⟩,⟨(R u116 Z2680 116),Z7741,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3763⟩,⟨⟨(R u32 Z1215 32),Z5883,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,Z7085,Z2083,Z2083⟩,⟨Z2993,(R (R Z7849 u119 119) u123 123),Z2993,Z2993⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4870,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1309,Z6010,Z1309,Z1309⟩,⟨(R Z2162 u10 10),Z7136,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z3077 u52 52)⟩,⟨⟨(R Z351 u67 67),Z5147,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1572,Z6370,Z1572,Z1572⟩,⟨Z2317,(R Z7435 u89 89),Z2317,Z2317⟩,Z3322⟩,⟨⟨Z647,Z5440,Z647,Z647⟩,⟨Z1765,(R Z6622 u123 123),Z1765,Z1765⟩,⟨(R u112 Z2473 112),(R Z7559 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3566⟩,⟨⟨Z1001,Z5733,Z1001,Z1001⟩,⟨Z1967,(R Z6838 u89 89),Z1967,Z1967⟩,⟨Z2779,Z7769,Z2779,Z2779⟩,Z3860⟩⟩,⟨⟨⟨Z159,Z5001,Z159,Z159⟩,⟨(R u32 Z1420 32),Z6134,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R Z7169 u119 119),Z2189,Z2189⟩,Z3138⟩,⟨⟨(R u74 Z500 74),Z5213,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1605 96),(R Z6502 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2343,(R Z7464 u119 119),Z2343,Z2343⟩,Z3378⟩,⟨⟨(R Z721 u70 70),Z5478,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1839 u52 52),Z6686,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2509 113),(R (R Z7701 u89 89) u119 119),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3653⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5803,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2016,Z6858,Z2016,Z2016⟩,⟨Z2807,(R Z7793 u119 119),Z2807,Z2807⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5066,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1474 21),(R Z6278 u119 119),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R Z2238 u123 123),(R (R Z7351 u89 89) u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3180⟩,⟨⟨Z529,Z5263,Z529,Z529⟩,⟨(R u96 Z1651 96),Z6552,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),(R Z7515 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3446⟩,⟨⟨Z773,Z5507,Z773,Z773⟩,⟨Z1866,(R Z6744 u119 119),Z1866,Z1866⟩,⟨(R u51 (R u49 Z2587 49) 51),(R (R Z7727 u89 89) u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3715⟩,⟨⟨Z1148,Z5852,Z1148,Z1148⟩,⟨(R u48 Z2047 48),(R Z7057 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,Z7816,Z2962,Z2962⟩,Z4742⟩⟩,⟨⟨⟨Z308,Z5106,Z308,Z308⟩,⟨(R u32 Z1520 32),Z6330,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z7391,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R (R Z3258 u119 119) u123 123)⟩,⟨⟨Z590,Z5305,Z590,Z590⟩,⟨(R Z1734 u33 33),(R Z6586 u119 119),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2432 112),(R Z7535 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3510⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5679,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1922,Z6796,Z1922,Z1922⟩,⟨(R (R Z2731 u85 85) u119 119),Z7747,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3816⟩,⟨⟨(R u32 Z1221 32),Z5951,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7090,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z2997,Z4802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4811,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1238 96),Z5974,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2131 u73 73),(R Z7118 u89 89),(R Z2131 u73 73),(R Z2131 u73 73)⟩,(R u51 Z3007 51)⟩,⟨⟨(R Z323 u5 5),Z5122,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1532 32),Z6340,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),(R Z7397 u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z616,Z5312,Z616,Z616⟩,⟨Z1750,(R Z6594 u123 123),Z1750,Z1750⟩,⟨(R u48 Z2456 48),Z7541,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3521⟩,⟨⟨Z927,Z5701,Z927,Z927⟩,⟨Z1930,(R Z6802 u119 119),Z1930,Z1930⟩,⟨Z2754,Z7753,Z2754,Z2754⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4903,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u74 Z1353 74),(R Z6022 u123 123),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2168,Z7145,Z2168,Z2168⟩,Z3105⟩,⟨⟨(R u6 Z357 6),Z5178,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u32 Z1577 32),(R Z6386 u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2328,Z7444,Z2328,Z2328⟩,Z3328⟩,⟨⟨(R Z665 u73 73),Z5456,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1783,Z6636,Z1783,Z1783⟩,⟨(R u112 Z2478 112),(R Z7564 u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3616⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),Z5747,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨(R Z1975 u70 70),(R Z6844 u119 119),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2784,Z7775,Z2784,Z2784⟩,Z3866⟩⟩,⟨⟨⟨Z180,Z5042,Z180,Z180⟩,⟨(R u32 Z1432 32),(R Z6154 u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2205,Z7306,Z2205,Z2205⟩,Z3153⟩,⟨⟨(R u74 Z505 74),Z5221,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1632 32),(R Z6522 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2348,(R Z7479 u119 119),Z2348,Z2348⟩,Z3397⟩,⟨⟨Z739,Z5487,Z739,Z739⟩,⟨(R u116 Z1847 116),(R Z6699 u119 119),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7707 u89 89),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3666⟩,⟨⟨(R u21 (R u6 Z1101 6) 21),Z5816,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R Z2026 u119 119),Z6864,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u116 Z2878 116),(R Z7799 u119 119),(R u116 Z2878 116),(R u116 Z2878 116)⟩,Z4172⟩⟩,⟨⟨⟨(R u6 Z262 6),Z5072,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u21 Z1484 21),Z6294,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2247 48),(R Z7358 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3193⟩,⟨⟨(R Z538 u9 9),Z5272,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1656 96),(R Z6564 u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R Z7521 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5560,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6768 u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2673 116),Z7733,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3741⟩,⟨⟨(R Z1173 u19 19),Z5865,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u112 Z2064 112),(R Z7066 u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7829 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4760⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4843,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u96 Z1247 96),Z5992,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R (R Z7124 u89 89) u119 119),Z2136,Z2136⟩,(R u51 Z3017 51)⟩,⟨⟨Z334,Z5138,Z334,Z334⟩,⟨(R u96 Z1547 96),(R Z6358 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2305,Z7403,Z2305,Z2305⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z628,Z5417,Z628,Z628⟩,⟨Z1756,Z6602,Z1756,Z1756⟩,⟨(R u48 Z2462 48),Z7545,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3540⟩,⟨⟨(R Z934 u81 81),Z5712,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u6 Z1942 6),(R Z6829 u89 89),(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7762,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4912,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1376,Z6112,Z1376,Z1376⟩,⟨(R u74 Z2172 74),(R Z7150 u123 123),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3121⟩,⟨⟨(R Z401 u70 70),Z5186,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u32 Z1582 32),(R Z6394 u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2334,Z7453,Z2334,Z2334⟩,Z3337⟩,⟨⟨(R Z670 u73 73),Z5461,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R Z1812 u115 115),(R Z6646 u123 123),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2482 112),(R Z7690 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3620⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),Z5751,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z1990,Z6849,Z1990,Z1990⟩,⟨(R u51 Z2794 51),Z7781,(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3871⟩⟩,⟨⟨⟨Z187,Z5057,Z187,Z187⟩,⟨(R u96 Z1446 96),(R Z6162 u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2219,(R Z7316 u119 119),Z2219,Z2219⟩,Z3157⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5242,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1643 96),(R Z6530 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R (R Z7484 u119 119) u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3432⟩,⟨⟨Z748,Z5493,Z748,Z748⟩,⟨(R u116 Z1852 116),Z6708,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2553 113),(R (R Z7714 u89 89) u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3699⟩,⟨⟨(R u6 Z1114 6),Z5831,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u48 Z2032 48),(R Z6876 u123 123),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2924 113),(R Z7808 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4448⟩⟩,⟨⟨⟨(R u6 (R Z268 u5 5) 6),Z5093,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨Z1508,Z6310,Z1508,Z1508⟩,⟨(R u48 Z2254 48),(R Z7368 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3208⟩,⟨⟨Z557,Z5281,Z557,Z557⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6570,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),Z7526,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3465⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5597,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1905,(R Z6777 u123 123),Z1905,Z1905⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7738,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3760⟩,⟨⟨(R u32 Z1203 32),Z5870,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),(R Z7078 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,(R Z7845 u119 119),Z2988,Z2988⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4858,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5998,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2144,(R Z7133 u119 119),Z2144,Z2144⟩,Z3052⟩,⟨⟨(R Z347 u67 67),Z5144,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1557 96),Z6366,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,(R Z7409 u123 123),Z2313,Z2313⟩,Z3318⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5427,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1761,(R Z6614 u119 119),Z1761,Z1761⟩,⟨(R u48 Z2468 48),Z7551,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3560⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5728,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1955,(R (R Z6835 u89 89) u119 119),Z1955,Z1955⟩,⟨Z2774,(R Z7766 u123 123),Z2774,Z2774⟩,Z3852⟩⟩,⟨⟨⟨Z148,Z4955,Z148,Z148⟩,⟨(R (R Z1409 u89 89) u123 123),(R Z6126 u89 89),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u74 Z2180 74),Z7166,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3132⟩,⟨⟨(R u74 Z496 74),Z5197,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1602 96),(R Z6494 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2340,Z7458,Z2340,Z2340⟩,Z3352⟩,⟨⟨(R Z694 u10 10),Z5473,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1818,(R Z6676 u119 119),Z1818,Z1818⟩,⟨(R u112 Z2487 112),(R Z7696 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3639⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5788,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2007,(R Z6854 u123 123),Z2007,Z2007⟩,⟨(R u51 Z2804 51),Z7790,(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3876⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5062,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1456 96),Z6254,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2233,(R Z7344 u89 89),Z2233,Z2233⟩,Z3175⟩,⟨⟨Z518,Z5259,Z518,Z518⟩,⟨(R u96 Z1648 96),Z6538,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),(R Z7512 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3437⟩,⟨⟨Z764,Z5504,Z764,Z764⟩,⟨(R u116 Z1860 116),(R Z6737 u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2557 113),(R Z7724 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3706⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5837,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u48 Z2041 48),(R Z6881 u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,(R (R Z7813 u119 119) u123 123),Z2946,Z2946⟩,Z4732⟩⟩,⟨⟨⟨Z300,Z5100,Z300,Z300⟩,⟨(R Z1516 u85 85),Z6320,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2261 48),(R Z7388 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3228⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5298,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1723,Z6582,Z1723,Z1723⟩,⟨(R u112 Z2428 112),Z7531,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3493⟩,⟨⟨Z894,Z5652,Z894,Z894⟩,⟨Z1918,(R Z6789 u119 119),Z1918,Z1918⟩,⟨(R u113 Z2712 113),Z7743,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3764⟩,⟨⟨(R u32 Z1216 32),Z5895,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2084,Z7086,Z2084,Z2084⟩,⟨Z2994,(R Z7850 u119 119),Z2994,Z2994⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1312,Z6012,Z1312,Z1312⟩,⟨Z2164,(R Z7141 u119 119),Z2164,Z2164⟩,(R Z3078 u52 52)⟩,⟨⟨(R Z352 u67 67),Z5152,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1573 32),Z6372,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2318,(R Z7437 u89 89),Z2318,Z2318⟩,Z3323⟩,⟨⟨Z648,Z5441,Z648,Z648⟩,⟨Z1772,(R Z6624 u123 123),Z1772,Z1772⟩,⟨(R u112 Z2474 112),Z7560,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3572⟩,⟨⟨Z1003,Z5743,Z1003,Z1003⟩,⟨Z1971,Z6839,Z1971,Z1971⟩,⟨Z2780,Z7771,Z2780,Z2780⟩,Z3861⟩⟩,⟨⟨⟨Z160,Z5003,Z160,Z160⟩,⟨(R u32 Z1425 32),Z6138,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2192,(R Z7170 u123 123),Z2192,Z2192⟩,Z3141⟩,⟨⟨(R u74 Z501 74),Z5214,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1606 96),(R Z6506 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2344,(R Z7466 u123 123),Z2344,Z2344⟩,Z3384⟩,⟨⟨Z724,Z5479,Z724,Z724⟩,⟨(R Z1843 u52 52),Z6688,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2515 113),(R Z7702 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3656⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5811,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2018,(R Z6859 u119 119),Z2018,Z2018⟩,⟨Z2840,(R Z7794 u123 123),Z2840,Z2840⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5068,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1476,Z6284,Z1476,Z1476⟩,⟨(R Z2239 u123 123),(R Z7352 u89 89),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3181⟩,⟨⟨Z530,Z5264,Z530,Z530⟩,⟨(R u96 Z1652 96),(R Z6554 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),(R Z7517 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3447⟩,⟨⟨Z774,Z5508,Z774,Z774⟩,⟨Z1871,Z6745,Z1871,Z1871⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R (R Z7728 u89 89) u119 119) u123 123),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3716⟩,⟨⟨(R u21 Z1151 21),Z5858,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2048 48),Z7058,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,(R Z7817 u123 123),Z2965,Z2965⟩,Z4751⟩⟩,⟨⟨⟨Z309,Z5107,Z309,Z309⟩,⟨(R u32 Z1521 32),Z6332,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),(R Z7392 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z591 u10 10),Z5306,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6587 u119 119),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z7536,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3514⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5681,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1923,Z6797,Z1923,Z1923⟩,⟨Z2734,Z7749,Z2734,Z2734⟩,Z3817⟩,⟨⟨(R u96 Z1229 96),Z5958,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7091 u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z2998,Z4804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4812,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1242 96),Z5976,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2133 u73 73),(R Z7119 u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,(R u51 Z3008 51)⟩,⟨⟨(R Z326 u5 5),Z5132,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1534 32),(R Z6342 u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,(R Z7400 u89 89),Z2295,Z2295⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z618,Z5362,Z618,Z618⟩,⟨Z1751,(R Z6596 u123 123),Z1751,Z1751⟩,⟨(R u48 Z2457 48),(R Z7542 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3522⟩,⟨⟨Z928,Z5704,Z928,Z928⟩,⟨(R u6 Z1931 6),Z6803,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7759 u119 119),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4904,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1355 u89 89),(R Z6024 u123 123),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2169 74),Z7147,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3108⟩,⟨⟨(R u6 Z366 6),Z5183,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R u32 Z1578 32),(R Z6388 u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2330,(R Z7449 u119 119),Z2330,Z2330⟩,Z3331⟩,⟨⟨(R Z666 u73 73),Z5457,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u51 Z1785 51),(R Z6638 u119 119),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2479 112),(R Z7566 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3617⟩,⟨⟨(R u83 Z1021 83),Z5748,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R Z1976 u70 70),(R Z6846 u123 123),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2785,(R Z7778 u119 119),Z2785,Z2785⟩,Z3868⟩⟩,⟨⟨⟨Z184,Z5053,Z184,Z184⟩,⟨(R u96 Z1440 96),(R Z6156 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,(R Z7309 u89 89),Z2209,Z2209⟩,Z3154⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5224,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1633 32),(R Z6524 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),Z7480,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3399⟩,⟨⟨Z740,Z5490,Z740,Z740⟩,⟨Z1848,(R Z6700 u119 119),Z1848,Z1848⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z7708 u89 89) u119 119),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3668⟩,⟨⟨(R u21 Z1102 21),Z5825,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2027 u119 119),(R Z6865 u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u116 Z2879 116),Z7800,(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z4236⟩⟩,⟨⟨⟨(R u6 Z263 6),Z5077,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1485,Z6296,Z1485,Z1485⟩,⟨(R u48 Z2248 48),(R Z7360 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3202⟩,⟨⟨Z544,Z5277,Z544,Z544⟩,⟨(R u96 Z1657 96),Z6566,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),Z7522,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3458⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5577,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1899,Z6769,Z1899,Z1899⟩,⟨(R u116 Z2674 116),Z7734,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3756⟩,⟨⟨(R u83 Z1180 83),Z5867,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2065 112),Z7067,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2978,(R Z7832 u123 123),Z2978,Z2978⟩,Z4762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4848,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1255,Z5994,Z1255,Z1255⟩,⟨Z2138,(R (R Z7126 u89 89) u123 123),Z2138,Z2138⟩,Z3018⟩,⟨⟨Z336,Z5139,Z336,Z336⟩,⟨(R u96 Z1548 96),Z6362,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2306,Z7404,Z2306,Z2306⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z634,Z5420,Z634,Z634⟩,⟨Z1757,Z6604,Z1757,Z1757⟩,⟨(R u48 Z2465 48),Z7547,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3553⟩,⟨⟨(R u83 Z967 83),Z5720,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u6 Z1943 6),(R Z6830 u89 89),(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2763,(R Z7763 u119 119),Z2763,Z2763⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4916,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1385 u19 19),Z6114,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2176,Z7155,Z2176,Z2176⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨(R Z403 u70 70),Z5189,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1599 96),(R Z6396 u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2337,Z7454,Z2337,Z2337⟩,Z3339⟩,⟨⟨Z671,Z5462,Z671,Z671⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6648 u123 123),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2483 112),(R Z7692 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3632⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),Z5752,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨Z1993,Z6851,Z1993,Z1993⟩,⟨Z2795,(R Z7787 u119 119),Z2795,Z2795⟩,Z3872⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5058,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1450 96),(R Z6164 u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2224,(R Z7318 u123 123),Z2224,Z2224⟩,Z3158⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5247,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1645 96),(R Z6532 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R Z7485 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3433⟩,⟨⟨Z749,Z5501,Z749,Z749⟩,⟨(R u116 Z1854 116),(R Z6710 u123 123),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2554 113),(R (R Z7716 u89 89) u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3701⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5833,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u48 Z2035 48),(R Z6878 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2927 113),Z7809,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4512⟩⟩,⟨⟨⟨(R u6 (R Z269 u5 5) 6),Z5094,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6314,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),Z7369,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3210⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5286,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6571,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2408 48),(R Z7527 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3467⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5603,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1906,Z6778,Z1906,Z1906⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7739 u123 123),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3761⟩,⟨⟨(R u32 Z1209 32),Z5871,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),Z7081,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2989,(R Z7846 u123 123),Z2989,Z2989⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6002,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2158 u10 10),Z7134,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3056⟩,⟨⟨(R Z348 u67 67),Z5145,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1559 96),Z6367,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,Z7410,Z2314,Z2314⟩,Z3319⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5430,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1762,(R Z6616 u119 119),Z1762,Z1762⟩,⟨(R u48 Z2471 48),(R Z7557 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3561⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5730,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1956,(R Z6836 u89 89),Z1956,Z1956⟩,⟨Z2775,Z7767,Z2775,Z2775⟩,Z3854⟩⟩,⟨⟨⟨Z152,Z4957,Z152,Z152⟩,⟨(R u32 Z1414 32),Z6130,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2182 74),(R Z7167 u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3133⟩,⟨⟨(R u74 Z497 74),Z5203,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1603 96),(R Z6496 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2341,(R Z7459 u123 123),Z2341,Z2341⟩,Z3372⟩,⟨⟨(R u74 Z703 74),Z5476,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1822,Z6680,Z1822,Z1822⟩,⟨(R u113 Z2507 113),(R Z7697 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5792,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2010,Z6855,Z2010,Z2010⟩,⟨(R u51 Z2805 51),(R Z7791 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3877⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5064,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1457 96),Z6259,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2236 u123 123),(R Z7345 u89 89),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3176⟩,⟨⟨Z519,Z5261,Z519,Z519⟩,⟨(R u96 Z1649 96),Z6542,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),(R Z7513 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3439⟩,⟨⟨Z765,Z5505,Z765,Z765⟩,⟨(R u116 Z1863 116),Z6738,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2558 113),(R (R Z7725 u89 89) u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3708⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z5848,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u48 Z2044 48),(R Z6883 u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,(R Z7814 u119 119),Z2958,Z2958⟩,Z4733⟩⟩,⟨⟨⟨Z305,Z5101,Z305,Z305⟩,⟨(R (R Z1517 u85 85) u89 89),Z6322,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z7389,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3234⟩,⟨⟨Z565,Z5303,Z565,Z565⟩,⟨Z1730,Z6584,Z1730,Z1730⟩,⟨(R u112 Z2429 112),Z7532,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3495⟩,⟨⟨(R Z904 u17 17),Z5662,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1919,(R Z6791 u123 123),Z1919,Z1919⟩,⟨(R u113 Z2713 113),(R Z7744 u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3810⟩,⟨⟨(R u32 Z1218 32),Z5926,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7087,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2995,(R (R Z7851 u119 119) u123 123),Z2995,Z2995⟩,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4889,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1316,(R Z6014 u119 119),Z1316,Z1316⟩,⟨Z2165,Z7142,Z2165,Z2165⟩,(R u116 Z3092 116)⟩,⟨⟨Z353,Z5157,Z353,Z353⟩,⟨(R u32 Z1574 32),Z6374,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2319,(R (R Z7440 u89 89) u119 119),Z2319,Z2319⟩,Z3325⟩,⟨⟨Z652,Z5453,Z652,Z652⟩,⟨(R u51 Z1773 51),Z6626,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2475 112),(R Z7561 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3613⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5744,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R Z1972 u70 70),Z6840,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2781,(R Z7772 u119 119),Z2781,Z2781⟩,Z3862⟩⟩,⟨⟨⟨Z161,Z5005,Z161,Z161⟩,⟨(R u32 Z1426 32),Z6142,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2201,(R Z7172 u123 123),Z2201,Z2201⟩,Z3150⟩,⟨⟨(R u74 Z502 74),Z5216,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1607 96),(R Z6514 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2345,(R Z7470 u119 119),Z2345,Z2345⟩,Z3385⟩,⟨⟨Z735,Z5480,Z735,Z735⟩,⟨(R Z1844 u52 52),(R Z6692 u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2516 113),(R (R Z7703 u89 89) u123 123),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3661⟩,⟨⟨Z1095,Z5812,Z1095,Z1095⟩,⟨Z2021,Z6860,Z2021,Z2021⟩,⟨Z2843,Z7795,Z2843,Z2843⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z5069,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u21 Z1477 21),(R Z6286 u123 123),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R Z2240 u123 123),Z7353,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3182⟩,⟨⟨Z531,Z5265,Z531,Z531⟩,⟨(R u96 Z1653 96),(R Z6556 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),(R (R Z7518 u89 89) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3451⟩,⟨⟨Z775,Z5534,Z775,Z775⟩,⟨Z1873,(R Z6746 u123 123),Z1873,Z1873⟩,⟨(R u116 Z2670 116),(R (R Z7729 u89 89) u119 119),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3733⟩,⟨⟨(R u21 Z1162 21),Z5859,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2050 48),Z7060,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7824,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4753⟩⟩,⟨⟨⟨Z310,Z5110,Z310,Z310⟩,⟨(R u32 Z1522 32),(R Z6334 u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),(R (R Z7393 u119 119) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R (R Z3262 u119 119) u123 123)⟩,⟨⟨(R u74 Z593 74),Z5308,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6588 u119 119),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R Z7537 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3515⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5684,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1924,Z6798,Z1924,Z1924⟩,⟨Z2748,(R Z7750 u119 119),Z2748,Z2748⟩,Z3823⟩,⟨⟨(R u96 Z1232 96),Z5960,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,Z7092,Z2110,Z2110⟩,(R u51 Z3004 51),Z4805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z4817,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u96 Z1244 96),(R Z5986 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2134 u73 73),(R Z7120 u89 89),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3009⟩,⟨⟨Z329,Z5133,Z329,Z329⟩,⟨(R u32 Z1535 32),Z6346,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2300,Z7401,Z2300,Z2300⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z621,Z5368,Z621,Z621⟩,⟨Z1753,Z6598,Z1753,Z1753⟩,⟨(R u48 Z2458 48),Z7543,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3524⟩,⟨⟨(R Z932 u81 81),Z5706,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u6 Z1934 6),(R Z6804 u123 123),(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7760,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4906,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1360,Z6026,Z1360,Z1360⟩,⟨Z2170,(R Z7148 u119 119),Z2170,Z2170⟩,Z3109⟩,⟨⟨Z378,Z5184,Z378,Z378⟩,⟨(R u32 Z1580 32),Z6390,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,(R Z7451 u123 123),Z2332,Z2332⟩,Z3333⟩,⟨⟨(R Z667 u73 73),Z5459,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1787 u33 33),(R Z6640 u119 119),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2480 112),(R Z7688 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3618⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),Z5749,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1977,Z6847,Z1977,Z1977⟩,⟨Z2786,Z7779,Z2786,Z2786⟩,Z3869⟩⟩,⟨⟨⟨Z185,Z5055,Z185,Z185⟩,⟨(R u96 Z1444 96),Z6158,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2211,Z7310,Z2211,Z2211⟩,Z3155⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5230,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1636 32),(R (R Z6526 u89 89) u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),(R Z7481 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3424⟩,⟨⟨Z746,Z5491,Z746,Z746⟩,⟨(R u116 Z1850 116),(R Z6704 u123 123),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R Z7710 u89 89) u123 123),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3670⟩,⟨⟨(R u21 (R u6 Z1103 6) 21),Z5827,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R Z2028 u119 119),(R Z6874 u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u116 Z2885 116),(R Z7801 u123 123),(R u116 Z2885 116),(R u116 Z2885 116)⟩,Z4292⟩⟩,⟨⟨⟨(R u6 Z264 6),Z5083,(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R u21 Z1486 21),(R Z6306 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2249 48),Z7361,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3206⟩,⟨⟨Z545,Z5279,Z545,Z545⟩,⟨(R u96 Z1658 96),Z6568,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),Z7523,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5582,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1900,Z6774,Z1900,Z1900⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7736,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3758⟩,⟨⟨(R u83 Z1191 83),Z5868,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u112 Z2067 112),Z7068,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2984,(R Z7843 u119 119),Z2984,Z2984⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4850,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5996,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2139,Z7129,Z2139,Z2139⟩,(R u51 Z3019 51)⟩,⟨⟨Z341,Z5141,Z341,Z341⟩,⟨(R u96 Z1549 96),Z6364,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2307,(R Z7407 u119 119),Z2307,Z2307⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5422,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1759,Z6610,Z1759,Z1759⟩,⟨(R u48 Z2466 48),(R Z7548 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3557⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5721,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1951,(R Z6831 u89 89),Z1951,Z1951⟩,⟨Z2768,(R (R Z7764 u119 119) u123 123),Z2768,Z2768⟩,Z3848⟩⟩,⟨⟨⟨Z141,Z4926,Z141,Z141⟩,⟨(R u83 Z1394 83),Z6115,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u74 Z2177 74),Z7164,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z404,Z5191,Z404,Z404⟩,⟨(R u96 Z1600 96),Z6398,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2338,Z7456,Z2338,Z2338⟩,Z3341⟩,⟨⟨(R u6 Z679 6),Z5463,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6650,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2484 112),(R (R Z7693 u89 89) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3635⟩,⟨⟨(R u116 Z1031 116),Z5767,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1996,(R Z6852 u119 119),Z1996,Z1996⟩,⟨Z2796,Z7788,Z2796,Z2796⟩,Z3874⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5060,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1451 96),Z6166,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2226,Z7319,Z2226,Z2226⟩,Z3163⟩,⟨⟨Z512,Z5253,Z512,Z512⟩,⟨(R u96 Z1646 96),Z6534,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z7486 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3434⟩,⟨⟨Z761,Z5502,Z761,Z761⟩,⟨(R u116 Z1856 116),(R Z6712 u123 123),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2555 113),(R Z7717 u89 89),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3703⟩,⟨⟨(R Z1143 u85 85),Z5834,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2038 48),(R (R Z6879 u119 119) u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),(R Z7810 u123 123),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4536⟩⟩,⟨⟨⟨(R u6 (R Z270 u5 5) 6),Z5096,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6316,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),(R Z7373 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3211⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5288,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6572,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2410 48),(R Z7529 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3488⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5649,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1907,Z6779,Z1907,Z1907⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7740,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3762⟩,⟨⟨(R u32 Z1210 32),Z5872,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2076 112),(R Z7084 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,(R Z7848 u123 123),Z2991,Z2991⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4868,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1307,Z6004,Z1307,Z1307⟩,⟨(R Z2159 u10 10),(R Z7135 u123 123),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3075⟩,⟨⟨(R Z349 u67 67),Z5146,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1560 96),Z6368,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2315,(R Z7434 u89 89),Z2315,Z2315⟩,Z3321⟩,⟨⟨Z646,Z5432,Z646,Z646⟩,⟨Z1763,Z6620,Z1763,Z1763⟩,⟨(R u112 Z2472 112),Z7558,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3564⟩,⟨⟨Z989,Z5731,Z989,Z989⟩,⟨Z1958,(R (R Z6837 u89 89) u123 123),Z1958,Z1958⟩,⟨Z2776,(R Z7768 u123 123),Z2776,Z2776⟩,Z3859⟩⟩,⟨⟨⟨Z158,Z4961,Z158,Z158⟩,⟨(R u32 Z1419 32),Z6132,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2183,(R (R Z7168 u119 119) u123 123),Z2183,Z2183⟩,Z3137⟩,⟨⟨(R u74 Z498 74),Z5211,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1604 96),(R Z6498 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2342,Z7460,Z2342,Z2342⟩,Z3375⟩,⟨⟨(R u74 Z704 74),Z5477,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1833,(R Z6684 u123 123),Z1833,Z1833⟩,⟨(R u113 Z2508 113),(R Z7700 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3651⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5794,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2014,Z6856,Z2014,Z2014⟩,⟨(R u51 Z2806 51),(R (R Z7792 u119 119) u123 123),(R u51 Z2806 51),(R u51 Z2806 51)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5065,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1466,Z6276,Z1466,Z1466⟩,⟨Z2237,(R (R Z7349 u89 89) u119 119),Z2237,Z2237⟩,Z3179⟩,⟨⟨Z522,Z5262,Z522,Z522⟩,⟨(R u96 Z1650 96),Z6550,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),(R Z7514 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3445⟩,⟨⟨Z772,Z5506,Z772,Z772⟩,⟨(R u116 Z1864 116),Z6743,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7726 u89 89),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3710⟩,⟨⟨(R Z1147 u70 70),Z5849,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u48 Z2045 48),Z7054,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,(R Z7815 u123 123),Z2959,Z2959⟩,Z4736⟩⟩,⟨⟨⟨Z307,Z5104,Z307,Z307⟩,⟨(R (R Z1518 u85 85) u89 89),Z6324,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R Z7390 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3236⟩,⟨⟨(R Z588 u10 10),Z5304,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6585 u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z7534,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3496⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5671,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1920,(R Z6795 u89 89),Z1920,Z1920⟩,⟨(R u113 Z2724 113),(R Z7746 u123 123),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3813⟩,⟨⟨(R u32 Z1219 32),Z5934,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7088,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2996,(R Z7852 u123 123),Z2996,Z2996⟩,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4900,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1330 u10 10),(R Z6016 u119 119),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2166 74),(R Z7143 u123 123),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u6 Z354 6),Z5160,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u32 Z1575 32),Z6382,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2326,(R (R Z7442 u89 89) u123 123),Z2326,Z2326⟩,Z3326⟩,⟨⟨Z653,Z5454,Z653,Z653⟩,⟨(R u51 Z1775 51),Z6633,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2476 112),(R (R Z7562 u119 119) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3614⟩,⟨⟨(R Z1015 u52 52),Z5745,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1973 u70 70),Z6841,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2782,Z7773,Z2782,Z2782⟩,Z3863⟩⟩,⟨⟨⟨Z163,Z5006,Z163,Z163⟩,⟨(R u32 Z1430 32),Z6150,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2203,(R Z7303 u119 119),Z2203,Z2203⟩,Z3151⟩,⟨⟨(R u74 Z503 74),Z5217,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1628 32),(R Z6516 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2346,(R Z7472 u123 123),Z2346,Z2346⟩,Z3393⟩,⟨⟨Z736,Z5484,Z736,Z736⟩,⟨Z1845,(R (R Z6694 u119 119) u123 123),Z1845,Z1845⟩,⟨(R u113 Z2518 113),(R Z7704 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3663⟩,⟨⟨(R u21 Z1096 21),Z5813,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2024 u119 119),(R Z6861 u123 123),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2865 u52 52),(R Z7796 u123 123),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3886⟩⟩,⟨⟨⟨(R u6 Z258 6),Z5070,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u21 Z1480 21),(R Z6288 u123 123),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2241 u123 123),Z7354,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3184⟩,⟨⟨(R Z533 u9 9),Z5266,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1654 96),Z6558,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2386 112),(R Z7519 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3452⟩,⟨⟨Z777,Z5538,Z777,Z777⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6747,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2671 116),(R (R Z7730 u89 89) u123 123),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3735⟩,⟨⟨(R u21 Z1163 21),Z5861,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2058 112),Z7063,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7827 u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4754⟩⟩,⟨⟨⟨Z320,Z5114,Z320,Z320⟩,⟨(R u32 Z1523 32),(R Z6336 u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),(R Z7394 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3264⟩,⟨⟨(R u74 Z595 74),Z5309,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6592,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z7538,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3517⟩,⟨⟨Z920,Z5692,Z920,Z920⟩,⟨Z1925,Z6799,Z1925,Z1925⟩,⟨Z2749,Z7751,Z2749,Z2749⟩,Z3826⟩,⟨⟨(R u96 Z1235 96),Z5968,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2121,(R Z7093 u123 123),Z2121,Z2121⟩,Z3005,Z4807⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27040 ok27040)
