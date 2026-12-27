import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s39408 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473689) (lf 90170020102166) (lf 90119)) (node (lf 12215238823) (lf 6862945485923151052828) (lf 9076861044835752968266) (lf 12215238823)) (node (lf 119310502125765) (lf 9372081006510169096264) (lf 119310502125765) (lf 119310502125765)) (node (lf 778273) (lf 7231754255613330292744) (lf 778273) (lf 778273))) (node (node (lf 13624270987) (lf 3277139) (lf 882795691481907236) (lf 13624270987)) (node (lf 3288719405) (lf 8043555122140730982430) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556239) (lf 738678858970333196) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590605) (lf 891787500392595464) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7674638256168252850312) (lf 954870335466537012) (lf 7748542329347709157414) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 7527055302971760164908) (lf 3825541145) (lf 3825541145)) (node (lf 7852466261) (lf 90170758414372) (lf 7852466261) (lf 7852466261)) (node (lf 8121147479) (lf 9076545758776975998988) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 7895909108658213191704) (lf 1126035154961088562) (lf 1286173)) (node (lf 499761) (lf 7822257255745224917044) (lf 499761) (lf 499761)) (node (lf 6241869899) (lf 1157554859760517188) (lf 6241869899) (lf 6241869899)) (node (lf 139104664395965) (lf 747675606824828942) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1006706695) (lf 3522857) (lf 1062931982679687190) (lf 1006706695)) (node (lf 828759099802173576) (lf 8043564128240474112028) (lf 1098993765584846930) (lf 828759099802173576)) (node (lf 1486230763086635018) (lf 9298140911126400680014) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1810593) (lf 9076437670186895654920) (lf 1810593) (lf 1810593))) (node (node (lf 95117487743109) (lf 3375473) (lf 7748524313849688014884) (lf 95117487743109)) (node (lf 16174686381) (lf 8043600158137004769310) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 141296640311308) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 134149546344456) (lf 8523735119) (lf 8523735119))) (node (node (lf 30238247673863) (lf 7822122127965194256400) (lf 135251071254566) (lf 30238247673863)) (node (lf 8254873651) (lf 9371765739143089799212) (lf 8254873651) (lf 8254873651)) (node (lf 1761367) (lf 1107975679092113444) (lf 1761367) (lf 1761367)) (node (lf 1144050111280234678) (lf 108861046964236) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 6375858207) (lf 6641602569237720039448) (lf 9076743947946906239044) (lf 6375858207)) (node (lf 2105521) (lf 8043735278220454035508) (lf 2105521) (lf 2105521)) (node (lf 999920078253867210) (lf 1098987171535028294) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105473) (lf 78072707956750) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133852274697) (lf 3506487) (lf 9002902903167637831702) (lf 40133852274697)) (node (lf 1417261) (lf 9371765730346996776988) (lf 1126029657402884204) (lf 1417261)) (node (lf 51132458688581) (lf 9372026973210245202010) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443547845) (lf 738665113061720072) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 3473785) (lf 9224317882944665042980) (lf 43433863553039)) (node (lf 64325524299813) (lf 8043681222930297585694) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948557) (lf 945833992576573454) (lf 16174948557) (lf 16174948557)) (node (lf 16443662547) (lf 8707502790911056789516) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532435) (lf 7379481334988652527632) (lf 107759522054194) (lf 118208171532435)) (node (lf 12685107357) (lf 8855247898978539700270) (lf 12685107357) (lf 12685107357)) (node (lf 122609976631447) (lf 17248337958) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727731871803) (lf 9396142092) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319065) (lf 9371765728147973521432) (lf 9076707920249398837318) (lf 1319065)) (node (lf 112713432342661) (lf 9371900852629469298742) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853205) (lf 141301337931858) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 9224263827654508593166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 756688309946753156) (lf 3424585) (lf 1098960780236013590) (lf 756688309946753156)) (node (lf 130304007577765) (lf 8043735265026314502172) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849485) (lf 88519813251080) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 9127215112) (lf 1941613) (lf 1941613))) (node (node (lf 927837190414786698) (lf 3359103) (lf 945847186716246054) (lf 927837190414786698)) (node (lf 65424633159703) (lf 9372080983420424912926) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361377491) (lf 1157516373765963798) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205973) (lf 7453223273088327909388) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7969822190145161576584) (lf 7822338300747308433424) (lf 14093533234) (lf 7969822190145161576584)) (node (lf 8523341871) (lf 9371900848231422787630) (lf 8523341871) (lf 8523341871)) (node (lf 8120901717) (lf 1318962) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034554964132026) (lf 7453160223793056235534) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125906229502117) (lf 9372080980121890029592) (lf 1098987168515080262) (lf 125906229502117)) (node (lf 5839052807) (lf 9371873833230728282170) (lf 5839052807) (lf 5839052807)) (node (lf 8523604055) (lf 17249026170) (lf 8523604055) (lf 8523604055)) (node (lf 3375377) (lf 135249460641806) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 747680004871340054) (lf 1597573)) (node (lf 10920724719606218145800) (lf 6641602571436743295004) (lf 1126010965705211978) (lf 10920724719606218145800)) (node (lf 114912455598217) (lf 8855392030659290234956) (lf 114912455598217) (lf 114912455598217)) (node (lf 1056857) (lf 76974940848136) (lf 1056857) (lf 1056857))) (node (node (lf 24740957921293) (lf 3473751) (lf 11006263332) (lf 24740957921293)) (node (lf 3288702993) (lf 7379481342685233922078) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 882794047046451212) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007368016167116) (lf 7748542312855034740744) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3557007385) (lf 1144052856904466556) (lf 9002920926362240368678) (lf 3557007385)) (node (lf 12416639145) (lf 9371729710346070769708) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771155) (lf 891802896977936420) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672243) (lf 909804095509250060) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 6241361933) (lf 6641539518842936737816) (lf 8707755023276515573828) (lf 6241361933)) (node (lf 1564857) (lf 7600977391653600460852) (lf 1564857) (lf 1564857)) (node (lf 67626072694859) (lf 1157559257807093828) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513899808129212) (lf 7748380186566983991310) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1543626759) (lf 3522861) (lf 7305793441184017317910) (lf 1543626759)) (node (lf 15772016813) (lf 6862999529118679597084) (lf 15838593132) (lf 15772016813)) (node (lf 129207314784459) (lf 9298140914424935563348) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105553) (lf 7231799291609604079624) (lf 2105553) (lf 2105553))) (node (node (lf 112711552966797) (lf 3482023) (lf 7748542328248197529636) (lf 112711552966797)) (node (lf 1378133375436881971) (lf 9371765731446508404766) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465169) (lf 1125988426924900364) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946257) (lf 1098953083654619144) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47832447049751) (lf 6641539514444890226704) (lf 9076861025044543668262) (lf 47832447049751)) (node (lf 1548349) (lf 9150503889449974857772) (lf 1548349) (lf 1548349)) (node (lf 47834326425623) (lf 91270270042150) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 7748542315054057996300) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 855771900802154638) (lf 7379508360984463310872) (lf 134153572876356) (lf 855771900802154638)) (node (lf 1630403) (lf 8855419039062914973748) (lf 1630403) (lf 1630403)) (node (lf 1126021967331868874) (lf 17248632906) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056881) (lf 7453367389375915655182) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9740205143287027277830) (lf 3408193) (lf 9076707893861119770646) (lf 9740205143287027277830)) (node (lf 11068316686594672459788) (lf 7822257242551085383708) (lf 1126035154961088622) (lf 11068316686594672459788)) (node (lf 59928551710733) (lf 9372081028500401651824) (lf 59928551710733) (lf 59928551710733)) (node (lf 974959) (lf 7231871349203642138632) (lf 974959) (lf 974959))) (node (node (lf 81605370651179753903570950) (lf 3219847) (lf 135250937036836) (lf 81605370651179753903570950)) (node (lf 103366442524836) (lf 8043708244528061857822) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948497) (lf 10805690382) (lf 16174948497) (lf 16174948497)) (node (lf 1126035163149394130) (lf 6051207673089068548108) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 963857191877664914) (lf 7527082309176361648144) (lf 13288128562) (lf 963857191877664914)) (node (lf 16980091061) (lf 8855256906177794457646) (lf 16980091061) (lf 16980091061)) (node (lf 135804653068487) (lf 1098969579348983846) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204713140467) (lf 1062926485256241164) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1315079681447624741) (lf 7896107267041817853976) (lf 945864780781600838) (lf 1315079681447624741)) (node (lf 117111747289221) (lf 9371927874227233570870) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832804045) (lf 1157560358258262098) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 909805197436993550) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652559497) (lf 3195211) (lf 9224480004834669281302) (lf 900812294652559497)) (node (lf 8707709976289488437388) (lf 9298140883638609985564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 945844441561317384) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792233005) (lf 7453367386077380771848) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44533509398537) (lf 3506559) (lf 1098969576328544294) (lf 44533509398537)) (node (lf 135802102669479) (lf 7822230227550390878248) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929206034056162730178) (lf 945844442500841494) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664330421) (lf 9002749775282748817420) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6107160605) (lf 9371927853336512643088) (lf 1108000964973576242) (lf 6107160605)) (node (lf 12819325087) (lf 9298140893534214635566) (lf 12819325087) (lf 12819325087)) (node (lf 8120901657) (lf 10805428274) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084845) (lf 675618016813301774) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1026915284316102788) (lf 7379409283991684235292) (lf 115462277578826) (lf 1026915284316102788)) (node (lf 113263121064130) (lf 9150566947541339553850) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967070935) (lf 1157562559026380908) (lf 14967070935) (lf 14967070935)) (node (lf 3490065) (lf 9076861011850404134926) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 106662426919044) (lf 3178789) (lf 91269531746326) (lf 106662426919044)) (node (lf 92919941079177) (lf 8043555121041219354652) (lf 14093762642) (lf 92919941079177)) (node (lf 936859236700815496) (lf 8855419052257054507084) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1827037) (lf 6051171642093026263048) (lf 1827037) (lf 1827037))) (node (node (lf 9887652997286160605194) (lf 3440993) (lf 7305793448880598712356) (lf 9887652997286160605194)) (node (lf 7583703057) (lf 7379508364282998194206) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 909815644810723340) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298226494919463764140) (lf 9224281838754483224584) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 151736094523416) (lf 7822104113566684741648) (lf 8707809049979369701414) (lf 151736094523416)) (node (lf 12416622745) (lf 7600869300864496861228) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771141) (lf 1157540563961659428) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775308983) (lf 7305793435686459179020) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 990895282853224588) (lf 7822131139562495524888) (lf 9224263857341322543172) (lf 990895282853224588)) (node (lf 1548473) (lf 9150503893848021368884) (lf 1548473) (lf 1548473)) (node (lf 121510733439179) (lf 1157562556342026308) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243663423) (lf 9076545759876487626766) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 4764917767) (lf 3195187) (lf 882787997719232534) (lf 4764917767)) (node (lf 12550791307) (lf 7822230220953321111580) (lf 16375513198) (lf 12550791307)) (node (lf 8634058124478226456770) (lf 9298276022413756923988) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990885) (lf 675614718278418440) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980976582794) (lf 3277173) (lf 9002920925262728740900) (lf 7527046286980976582794)) (node (lf 1482805) (lf 7822257243650597011486) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 1157516373229092878) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132323012656) (lf 6051171644292049518604) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10256777044238889312262) (lf 8043492064049366286352) (lf 9076897053841562697766) (lf 10256777044238889312262)) (node (lf 8389107771) (lf 8855419034664868462636) (lf 8389107771) (lf 8389107771)) (node (lf 103367511405016791359471638) (lf 891803996489564198) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775554745) (lf 9076707888363561631756) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8191210140627843072142) (lf 7896017195049270280216) (lf 9224434994127162933316) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 9298239976024551850036) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369947) (lf 1098989370558283850) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 9224254820455253835790) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110510650499205) (lf 3522881) (lf 9224317875248083648534) (lf 110510650499205)) (node (lf 15906250925) (lf 9297996768450533867548) (lf 15906250925) (lf 15906250925)) (node (lf 100344827939109294114947084) (lf 141304022384673) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974887) (lf 8707610875103090622472) (lf 974887) (lf 974887))) (node (node (lf 113809185431691) (lf 3342715) (lf 9224434976534976888868) (lf 113809185431691)) (node (lf 134153036538020) (lf 8855401012569777553438) (lf 134153036538020) (lf 134153036538020)) (node (lf 1522266157846528083) (lf 88520216395790) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528305913909) (lf 7748308127873434304524) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1253401) (lf 7379517363785671557136) (lf 1126008766681628722) (lf 1253401)) (node (lf 9298010295745849426076) (lf 8855274920576303972398) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076798002144061571222) (lf 1125991177113255974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067229371) (lf 1125976880844750860) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 160532187676709) (lf 9298113859841822457880) (lf 13288456262) (lf 160532187676709)) (node (lf 8412670170696942895236) (lf 9372062982216054931510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832738461) (lf 17248911468) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 8707809036785230168078) (lf 3211529) (lf 3211529)))) (node (node (node (lf 5033271307) (lf 3342667) (lf 7453232293481722200100) (lf 5033271307)) (node (lf 11879702695) (lf 6715371534432717832222) (lf 11879702695) (lf 11879702695)) (node (lf 8707800064226900869260) (lf 88519813742600) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 882780301137838088) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 82209907429036952849072136) (lf 918841536836894748) (lf 882796793812254758) (lf 82209907429036952849072136)) (node (lf 855785096552431766) (lf 7896026211044618059816) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8929206034056095482002) (lf 141297311399958) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618382004) (lf 7231871351402665394188) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3959676939) (lf 9372080975723843518480) (lf 16375513138) (lf 3959676939)) (node (lf 17114325175) (lf 9372026949020989390894) (lf 17114325175) (lf 17114325175)) (node (lf 14564384921) (lf 135250735710258) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672121417788) (lf 7305649321597894688782) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 30239321546759) (lf 7895918118056491204636) (lf 9224317903835385970762) (lf 30239321546759)) (node (lf 44535120453701) (lf 9372026955618059157562) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967038159) (lf 141304022384750) (lf 14967038159) (lf 14967038159)) (node (lf 3293461) (lf 1125977980356378638) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 11074117765) (lf 3309861) (lf 9224119716864478986262) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 7379481341585722294300) (lf 1062964968163213394) (lf 6789194545579406164104)) (node (lf 1663051) (lf 9372026965513663807564) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 7305550239107557474312) (lf 1826977) (lf 1826977))) (node (node (lf 95117487743115) (lf 3539297) (lf 882795694300626980) (lf 95117487743115)) (node (lf 11879702673) (lf 7896017198347805163550) (lf 11879702673) (lf 11879702673)) (node (lf 936862535504150670) (lf 17248124940) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584210991) (lf 9002956938666584981512) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 6715317483540607893520) (lf 9224317884044176670758) (lf 1237015)) (node (lf 16711622809) (lf 8855247897879028072492) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269854716114) (lf 90170758905892) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144050661371822294) (lf 882782500161093644) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 4228112407) (lf 6715371531134182948888) (lf 9002920942854914785348) (lf 4228112407)) (node (lf 1515697) (lf 8043708256622689763380) (lf 1515697) (lf 1515697)) (node (lf 138003676356819) (lf 945864784204152902) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061709118619870) (lf 909805195020877838) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 22541129293831) (lf 3326259) (lf 7748524306153106620438) (lf 22541129293831)) (node (lf 128655344124076) (lf 9371756723147742019612) (lf 137455329034356) (lf 128655344124076)) (node (lf 8634058124478159274122) (lf 9372026971011221946454) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 133056612303042) (lf 7231862342004387381256) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 17043571204107) (lf 3375481) (lf 8707809048879858073636) (lf 17043571204107)) (node (lf 3557187621) (lf 9150422816960100646942) (lf 3557187621) (lf 3557187621)) (node (lf 14027448521) (lf 1157532865903755278) (lf 14027448521) (lf 14027448521)) (node (lf 140753663295664) (lf 7305550241306580729868) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 118207768879251) (lf 6420241635954756255760) (lf 909834881834975282) (lf 118207768879251)) (node (lf 8389107757) (lf 9372080991117006307372) (lf 8389107757) (lf 8389107757)) (node (lf 135804250415303) (lf 1157540564095877158) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410180837560) (lf 9002956940865608237068) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 270361) (lf 7379517368183718068248) (lf 111063962566726) (lf 270361)) (node (lf 178126521434181) (lf 9297996782744185028662) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241820701) (lf 1157562556744679498) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 8707754993589701623822) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92919001391241) (lf 3260741) (lf 135249997512726) (lf 92919001391241)) (node (lf 12684992653) (lf 8043699236229295472668) (lf 12684992653) (lf 12684992653)) (node (lf 121509793849541) (lf 725157614459142152) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941739) (lf 9224119709167897591816) (lf 1941739) (lf 1941739))) (node (node (lf 113811198697611) (lf 3441021) (lf 9224480012531250675748) (lf 113811198697611)) (node (lf 34638307680279) (lf 9298140884738121613342) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410953392339) (lf 1125988427059118094) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576181) (lf 9224047653772882788364) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119309428007049) (lf 7822320286348798918672) (lf 111058056986674) (lf 119309428007049)) (node (lf 8523341883) (lf 9371864819434403758126) (lf 8523341883) (lf 8523341883)) (node (lf 5973401673) (lf 108862456250418) (lf 5973401673) (lf 5973401673)) (node (lf 138005018534075) (lf 6124994650483552600078) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 99517145063557) (lf 9371927857734559154200) (lf 1062958371093446726) (lf 99517145063557)) (node (lf 5302198343) (lf 9371846811632964010042) (lf 5302198343) (lf 5302198343)) (node (lf 6376087631) (lf 17248977012) (lf 6376087631) (lf 6376087631)) (node (lf 3293453) (lf 9224317870850037137422) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597722763) (lf 3539277) (lf 747687705479266340) (lf 9597722763)) (node (lf 11745419407) (lf 8043537107742221467678) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 1157562552315494408) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 7453376393276635529224) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114910844559497) (lf 878300894926897196) (lf 7453376409769309945894) (lf 114910844559497)) (node (lf 3825655833) (lf 9298239969427482083368) (lf 3825655833) (lf 3825655833)) (node (lf 64327135158341) (lf 1157560354231730198) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 91268860657676) (lf 2023543) (lf 2023543))) (node (node (lf 1270046982769180682) (lf 6641530511643681980440) (lf 1099008059235991602) (lf 1270046982769180682)) (node (lf 516157) (lf 7600878312461798129716) (lf 516157) (lf 516157)) (node (lf 16711885001) (lf 945863684692525124) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245757) (lf 738668411596603406) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100617059377319) (lf 9297870667660967264284) (lf 135253487173706) (lf 100617059377319)) (node (lf 99135164195684672269221896) (lf 9298140907827865796680) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14966972575) (lf 1157562559697469558) (lf 14966972575) (lf 14966972575)) (node (lf 3277079) (lf 738672805616582678) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 17314168838) (lf 3490073) (lf 8707601875600417259542) (lf 17314168838)) (node (lf 1384489) (lf 7379454319987958022172) (lf 9224434997425697816650) (lf 1384489)) (node (lf 110514274869385) (lf 8855365009061525962828) (lf 110514274869385) (lf 110514274869385)) (node (lf 761945) (lf 7305541231908302716936) (lf 761945) (lf 761945))) (node (node (lf 1663115) (lf 3293523) (lf 891802890870865956) (lf 1663115)) (node (lf 3288719377) (lf 6641611579735509680158) (lf 3288719377) (lf 3288719377)) (node (lf 61028197523471) (lf 1157515273583230988) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 9002902895471056437256) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7674638256168252833928) (lf 1144021519950659638) (lf 111061815083046) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 7600842279266732589100) (lf 8120639529) (lf 8120639529)) (node (lf 7852499029) (lf 141298250432548) (lf 7852499029) (lf 7852499029)) (node (lf 66528440148023) (lf 9224119711366920847372) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 237581) (lf 8043483061248158040088) (lf 7453376426261984362564) (lf 237581)) (node (lf 466993) (lf 8043618184630142189620) (lf 466993) (lf 466993)) (node (lf 8255152219) (lf 107762944950340) (lf 8255152219) (lf 8255152219)) (node (lf 9445872513900345131228) (lf 7231871352502177021966) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1543577607) (lf 3391789) (lf 82470754467862) (lf 1543577607)) (node (lf 828759099802157192) (lf 8855220867485170778140) (lf 1108000964973805650) (lf 828759099802157192)) (node (lf 1486237360156401674) (lf 9371927887421373104206) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1777873) (lf 6051207670890045292552) (lf 1777873) (lf 1777873))) (node (node (lf 95118293082253) (lf 3408241) (lf 108862657576996) (lf 95118293082253)) (node (lf 11879653521) (lf 8855256897381701435422) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 1098966829160628236) (lf 5436465229) (lf 5436465229)) (node (lf 8523735087) (lf 135249057988616) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447000599) (lf 8043483056850111528976) (lf 137450094542886) (lf 47832447000599)) (node (lf 16845873339) (lf 8043618180232095678508) (lf 16845873339) (lf 16845873339)) (node (lf 48934106587159) (lf 1157560355171254308) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 8707754992490189996044) (lf 2039929) (lf 2039929))) (node (node (lf 52231030431767) (lf 7527046284777389129752) (lf 9224317900536851087428) (lf 52231030431767)) (node (lf 2105505) (lf 8855392017465150701620) (lf 2105505) (lf 2105505)) (node (lf 1126021967399051474) (lf 1107994370789785670) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056895) (lf 1098956382189010958) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40134926016521) (lf 3522871) (lf 111060741341206) (lf 40134926016521)) (node (lf 59926672416805) (lf 7379535384781250838556) (lf 9076897092324469669996) (lf 59926672416805)) (node (lf 59928551710789) (lf 9372081016405773746266) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547813) (lf 9076536749378697986056) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794823) (lf 3506553) (lf 129753378816036) (lf 43432789794823)) (node (lf 7852171301) (lf 7600977379558972555294) (lf 7852171301) (lf 7852171301)) (node (lf 14027432081) (lf 945844441963970574) (lf 14027432081) (lf 14027432081)) (node (lf 16846348531) (lf 639588120282644492) (lf 16846348531) (lf 16846348531))) (node (node (lf 118209782145171) (lf 7527055287578597376016) (lf 1098986069003108402) (lf 118209782145171)) (node (lf 16980091067) (lf 9371756733043346669614) (lf 16980091067) (lf 16980091067)) (node (lf 135804116164807) (lf 1062940782329954342) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243499579) (lf 134149814779916) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319057) (lf 7379535382582227583000) (lf 9224281872839343685702) (lf 1319057)) (node (lf 125908377215173) (lf 8855401025763917086774) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853197) (lf 1098993768604794962) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 7748542316153569624078) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900803498022609028) (lf 3457353) (lf 1107967979624972310) (lf 900803498022609028)) (node (lf 103915460010125) (lf 8043744272225569259548) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 882794046778015752) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 74774173073416) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927837191354310794) (lf 3383707) (lf 11140481062) (lf 927837191354310794)) (node (lf 93694038668630720082395158) (lf 6715425583125804515368) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410953375891) (lf 88520752775190) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641074869) (lf 7748371178268217606156) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 972878685320454280) (lf 8043708236831480463376) (lf 1062964968028782642) (lf 972878685320454280)) (node (lf 8523341855) (lf 9150548926545760272430) (lf 8523341855) (lf 8523341855)) (node (lf 5973385241) (lf 2105394) (lf 5973385241) (lf 5973385241)) (node (lf 9298289549712696230074) (lf 7748308128972945932302) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 125905692565637) (lf 6346391615862070296604) (lf 1107994367904038982) (lf 125905692565637)) (node (lf 12027664488512367419398) (lf 8043735281518988918842) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 8523604047) (lf 141303082762348) (lf 8523604047) (lf 8523604047)) (node (lf 3408145) (lf 137448483930126) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204363) (lf 3293467) (lf 7231871356900223533078) (lf 1204363)) (node (lf 10920724719606218129416) (lf 6862963500321660567580) (lf 9076897073632771997770) (lf 10920724719606218129416)) (node (lf 119310502109321) (lf 9150539935839179931724) (lf 119310502109321) (lf 119310502109321)) (node (lf 729121) (lf 8707493781512778776584) (lf 729121) (lf 729121))) (node (node (lf 42333143965709) (lf 3318163) (lf 1062939679261081636) (lf 42333143965709)) (node (lf 7583703085) (lf 8043564129339985739806) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 882782501436162060) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007368016167084) (lf 111059801817096) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5704491033) (lf 5756068777307456864272) (lf 9076707902657212792870) (lf 5704491033)) (node (lf 12416639129) (lf 6862999537914772619308) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 909817295487451172) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775538359) (lf 9395650572) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 103364831715468) (lf 6862900447727854010392) (lf 891820485741428804) (lf 103364831715468)) (node (lf 1564849) (lf 7822338320538517733428) (lf 1564849) (lf 1564849)) (node (lf 6107586635) (lf 1107993271278157892) (lf 6107586635) (lf 6107586635)) (node (lf 9445872510601273245884) (lf 91268994875406) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 7453367393773962166294) (lf 2617368583)) (node (lf 12550774923) (lf 7379508363183486566428) (lf 134156257230956) (lf 12550774923)) (node (lf 120410282221707) (lf 9371927890719907987540) (lf 120410282221707) (lf 120410282221707)) (node (lf 1712289) (lf 7305586267904576503816) (lf 1712289) (lf 1712289))) (node (node (lf 6346382602072256233604) (lf 3506545) (lf 111061680865316) (lf 6346382602072256233604)) (node (lf 168228903354419) (lf 7379535385880762466334) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448841) (lf 725162012908371982) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946225) (lf 1107960283043577864) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 47832446984199) (lf 6862900443329807499280) (lf 9224434977634488516646) (lf 47832446984199)) (node (lf 4094124085) (lf 9371864818334892130348) (lf 4094124085) (lf 4094124085)) (node (lf 65426781003799) (lf 141298384650278) (lf 65426781003799) (lf 65426781003799)) (node (lf 13872528070710259286072) (lf 111060070252556) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 999887088878010510) (lf 7527082313574408159256) (lf 135253084520516) (lf 999887088878010510)) (node (lf 1663171) (lf 9150566944242804670516) (lf 1663171) (lf 1663171)) (node (lf 1810525) (lf 1157554860163170378) (lf 1810525) (lf 1810525)) (node (lf 2105599) (lf 7748515294555805351950) (lf 2105599) (lf 2105599)))) (node (node (node (lf 9740205152083120300038) (lf 3440961) (lf 115458787917846) (lf 9740205152083120300038)) (node (lf 11068532865974057410572) (lf 8043618171436002656284) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 51132458639373) (lf 9372081032898448162936) (lf 51132458639373) (lf 51132458639373)) (node (lf 909383) (lf 7453232278088559411208) (lf 909383) (lf 909383))) (node (node (lf 81605370723237347941498886) (lf 3244411) (lf 137449960325156) (lf 81605370723237347941498886)) (node (lf 1098981675520925860) (lf 8043735266125826129950) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8855378520966094717072) (lf 17248141326) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007157) (lf 6124994649384040972300) (lf 2007157) (lf 2007157))) (node (node (lf 963870386017198226) (lf 7822230214356251344912) (lf 1062958370958917682) (lf 963870386017198226)) (node (lf 12684992669) (lf 9150404811357684154414) (lf 12684992669) (lf 12684992669)) (node (lf 135804116066455) (lf 1157559255793827878) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204713140459) (lf 9076861010750892507148) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1315079681447624741) (lf 8043681219631762702360) (lf 9002956972751445442630) (lf 1315079681447624741)) (node (lf 8412670172896167502018) (lf 9150666024534118629430) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353237) (lf 1126015366369067090) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 9076707889463073259534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3244363) (lf 747687701452734500) (lf 1138699)) (node (lf 1433647) (lf 9371927859933582409756) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 10805641224) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639378441600868396) (lf 7748515291257270468616) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 82208726765350394861289480) (lf 3539327) (lf 1107976775717503014) (lf 82208726765350394861289480)) (node (lf 105015642742935) (lf 7896017203845363302440) (lf 105015642742935) (lf 105015642742935)) (node (lf 8043744303020015894674) (lf 1157540563022135318) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 134705544077493) (lf 9076536751577721241612) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3959660555) (lf 9150666003643397701648) (lf 1126015363751493682) (lf 3959660555)) (node (lf 17114325179) (lf 9371927869829187059758) (lf 17114325179) (lf 17114325179)) (node (lf 14564384981) (lf 17247879218) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419804) (lf 6125057700878335901710) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1026919682362613892) (lf 7526983236581629083676) (lf 8707809069770579001418) (lf 1026919682362613892)) (node (lf 117661167575234) (lf 9298140900131284402234) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967070927) (lf 141303619682414) (lf 14967070927) (lf 14967070927)) (node (lf 3522833) (lf 9224434964440348983310) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 9463472261) (lf 3195173) (lf 8707610882799672016918) (lf 9463472261)) (node (lf 97318121824393) (lf 9297933718055750565916) (lf 134154512400466) (lf 97318121824393)) (node (lf 972888033719779464) (lf 9298140910026889052236) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1827033) (lf 6124958618387998687240) (lf 1827033) (lf 1827033))) (node (node (lf 9887797112474236461066) (lf 3473761) (lf 7453367401470543560740) (lf 9887797112474236461066)) (node (lf 91882494582086001678942224) (lf 7527082316872943042590) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609439662223) (lf 945844441829752844) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298240007367613317292) (lf 115457848393736) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 151738242007064) (lf 5829873768000938803216) (lf 945847188595556390) (lf 151738242007064)) (node (lf 16711622837) (lf 7822230229749414133804) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206597) (lf 11007172644) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421719) (lf 7453367388276404027404) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 990895282853224588) (lf 8043492068447412797464) (lf 7748542345840383574084) (lf 990895282853224588)) (node (lf 1548465) (lf 9298077846437966217268) (lf 1548465) (lf 1548465)) (node (lf 138003542139091) (lf 909835981346619425) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634616894) (lf 9224119712466432475150) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4765048839) (lf 3227955) (lf 9002893895968383074326) (lf 4765048839)) (node (lf 15772115119) (lf 8043591149838238384156) (lf 16509747310) (lf 15772115119)) (node (lf 8043708269824413548682) (lf 9372081013107238862932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876163) (lf 9224047651573859532808) (lf 1876163) (lf 1876163))) (node (node (lf 7527046286980775231620) (lf 3309941) (lf 9076707901557701165092) (lf 7527046286980775231620)) (node (lf 3825639475) (lf 7896044219945569435678) (lf 3825639475) (lf 3825639475)) (node (lf 5436416017) (lf 88520215904270) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161132188794928) (lf 6124958620587021942796) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10256777044239291965446) (lf 6641584550441164013584) (lf 9224471006431507546150) (lf 10256777044239291965446)) (node (lf 4094074909) (lf 9298140892434703007788) (lf 4094074909) (lf 4094074909)) (node (lf 103367511432038939215052822) (lf 909818394999078950) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284664) (lf 115458116829196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1318945) (lf 8043591147639215128600) (lf 1098986069003452484) (lf 1318945)) (node (lf 1459212463857270853) (lf 9372026952319524274228) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869853) (lf 1107996569813041226) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 7453376396575170412558) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92919001325701) (lf 3547567) (lf 129752439291926) (lf 92919001325701)) (node (lf 12684992677) (lf 9371783744745506291740) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082885) (lf 137449759055994) (lf 114912724082885) (lf 114912724082885)) (node (lf 581671) (lf 747672312316477448) (lf 581671) (lf 581671))) (node (node (lf 96217938927759) (lf 3375485) (lf 1098968476817408036) (lf 96217938927759)) (node (lf 1098981675520925860) (lf 9371909846634584522782) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823237144659) (lf 141296774529038) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675405039931916340) (lf 82472767504396) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1677910025) (lf 9371765723749927010320) (lf 945866977925742642) (lf 1677910025)) (node (lf 4228341815) (lf 9371783754641110941742) (lf 4228341815) (lf 4228341815)) (node (lf 9076798002144061472918) (lf 1157562554328760358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067032763) (lf 9076897039547911536652) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 99517413531813) (lf 8855401009271242670104) (lf 134153707094086) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 9372080996614564446262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980353181) (lf 1319022) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 945833994456023054) (lf 3178765) (lf 3178765)))) (node (node (node (lf 122891) (lf 3391821) (lf 7748380198661611896868) (lf 122891)) (node (lf 11879702671) (lf 6862945487022662680606) (lf 11879702671) (lf 11879702671)) (node (lf 8707854109071898132620) (lf 1098966828892192776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 9002893888271801679880) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82209907429036952849055752) (lf 981891931620196380) (lf 9002893904764476096550) (lf 82209907429036952849055752)) (node (lf 1107989974287311014) (lf 9371765736944066543656) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1744981) (lf 1098966829831716886) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 7305658327697637818380) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 6107160587) (lf 5829873772398985314328) (lf 16509747250) (lf 6107160587)) (node (lf 12819226783) (lf 9298276001523035996206) (lf 12819226783) (lf 12819226783)) (node (lf 14564368585) (lf 141303753916466) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792886373586534460) (lf 7453223274187839537166) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691323431) (lf 8043492070646436053020) (lf 129755928952906) (lf 3691323431)) (node (lf 48933166964805) (lf 9372080998813587701818) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587351) (lf 1108019659557224564) (lf 17114587351) (lf 17114587351)) (node (lf 3326229) (lf 9076897040647423164430) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 13221601413) (lf 3326245) (lf 882787994900512790) (lf 13221601413)) (node (lf 828759099802173604) (lf 7527055294175667142684) (lf 9003074072938827055186) (lf 828759099802173604)) (node (lf 50033081294923) (lf 9298276018015710412876) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810649) (lf 7748272096877392019464) (lf 1810649) (lf 1810649))) (node (node (lf 112709673787531) (lf 3244397) (lf 9076680879959936892964) (lf 112709673787531)) (node (lf 16174686383) (lf 8043591150937750011934) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728590) (lf 1062938032141598732) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69826572574799) (lf 9224317867551502254088) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 17044108140551) (lf 6862891436130552741904) (lf 129753513033766) (lf 17044108140551)) (node (lf 1531963) (lf 9150395803058917769260) (lf 1531963) (lf 1531963)) (node (lf 1098997070630109380) (lf 141298250924068) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1144050661371822262) (lf 9224254819355742208012) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 6375596055) (lf 7379454317788934766616) (lf 9224281871739832057924) (lf 6375596055)) (node (lf 1515681) (lf 8855364995867386429492) (lf 1515681) (lf 1515681)) (node (lf 138003676356811) (lf 13288874054) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099733975230) (lf 945833992576712718) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 22541666164743) (lf 3359031) (lf 108861718052886) (lf 22541666164743)) (node (lf 128654538801290) (lf 6863008536317934354460) (lf 137455463252086) (lf 128654538801290)) (node (lf 1679437) (lf 9298276023513268551766) (lf 1679437) (lf 1679437)) (node (lf 16443613413) (lf 7453223270889304653832) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204103) (lf 3408249) (lf 945846089083928612) (lf 17043571204103)) (node (lf 64324987412517) (lf 9297996769550045495326) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 891801246435426318) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011597390000) (lf 7453124193896525578252) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 118208171548823) (lf 6641602564839673528336) (lf 945863679390810162) (lf 118208171548823)) (node (lf 8389107741) (lf 7379508373079091216430) (lf 8389107741) (lf 8389107741)) (node (lf 119311441649815) (lf 11140382753) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 9076743917160580661260) (lf 2056315) (lf 2056315))) (node (node (lf 270353) (lf 7896026202248525037592) (lf 8707773038774536716358) (lf 270353)) (node (lf 178126521466949) (lf 9371846809433940754486) (lf 178126521466949) (lf 178126521466949)) (node (lf 8389369933) (lf 14094180434) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 891790798927478798) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110511187435657) (lf 3293509) (lf 137449020801046) (lf 110511187435657)) (node (lf 15906349229) (lf 8855355975473992138780) (lf 15906349229) (lf 15906349229)) (node (lf 130305886871749) (lf 725162012505718792) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250187) (lf 882780298319118344) (lf 16846250187) (lf 16846250187))) (node (node (lf 113811198828687) (lf 3473789) (lf 882796790993535014) (lf 113811198828687)) (node (lf 30239992635415) (lf 9371927861033094037534) (lf 30239992635415) (lf 30239992635415)) (node (lf 133605092925651) (lf 1157562552718147598) (lf 133605092925651) (lf 133605092925651)) (node (lf 134706483601589) (lf 6125057699778824273932) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 828750302635278472) (lf 7896107262643771342864) (lf 1098989367538040882) (lf 828750302635278472)) (node (lf 4228309023) (lf 8043708253324154880046) (lf 4228309023) (lf 4228309023)) (node (lf 8120901719) (lf 111061479538738) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501134042) (lf 675618012786769934) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 125906229469349) (lf 9150666008041444212760) (lf 9003074066341757288518) (lf 125906229469349)) (node (lf 5839069255) (lf 8043699252721969889338) (lf 5839069255) (lf 5839069255)) (node (lf 8523604059) (lf 16510099574) (lf 8523604059) (lf 8523604059)) (node (lf 3326221) (lf 129751902421006) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155211) (lf 3162451) (lf 9002758795676143108132) (lf 1155211)) (node (lf 12819226767) (lf 6641602572536254922782) (lf 12819226767) (lf 12819226767)) (node (lf 52232104534087) (lf 725157614727577612) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104396091597) (lf 7748524298456525225992) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 6493974569610265067656) (lf 878300895061114926) (lf 108862791794726) (lf 6493974569610265067656)) (node (lf 8120639543) (lf 9372026945722454507560) (lf 8120639543) (lf 8120639543)) (node (lf 5704933445) (lf 1125988427595989014) (lf 5704933445) (lf 5704933445)) (node (lf 8523817079) (lf 8707610877302113878028) (lf 8523817079) (lf 8523817079))) (node (node (lf 1270064574955225098) (lf 6862891440528599253016) (lf 1108015258624950322) (lf 1270064574955225098)) (node (lf 516153) (lf 7822239241346715402292) (lf 516153) (lf 516153)) (node (lf 14564270233) (lf 1157540566109143108) (lf 14564270233) (lf 14564270233)) (node (lf 139105067180221) (lf 9002749776382260445198) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 100067236446375) (lf 9371657643955939688476) (lf 137452510462026) (lf 100067236446375)) (node (lf 12101460473106039095304) (lf 9371927884122838220872) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17114587295) (lf 5534653800828964536328) (lf 17114587295) (lf 17114587295)) (node (lf 3293463) (lf 7231862349700968775702) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 1138821) (lf 3195163) (lf 738672809643114518) (lf 1138821)) (node (lf 22542605918217) (lf 8043537106642709839900) (lf 1098989367538335818) (lf 22542605918217)) (node (lf 114912455614601) (lf 9298086866831360507980) (lf 114912455614601) (lf 114912455614601)) (node (lf 761937) (lf 7453115184498247565320) (lf 761937) (lf 761937))) (node (node (lf 1155085) (lf 3342675) (lf 909817289648783396) (lf 1155085)) (node (lf 7583703087) (lf 6715398556030482104350) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330831) (lf 747686058225090572) (lf 61029271330831) (lf 61029271330831)) (node (lf 130307497500845) (lf 9076689871766028861448) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 1144026468625399884) (lf 8707773021182350671910) (lf 14161207443)) (node (lf 8120639513) (lf 8855220876281263800364) (lf 8120639513) (lf 8120639513)) (node (lf 7852433477) (lf 882795697723179044) (lf 7852433477) (lf 7852433477)) (node (lf 69826975031351) (lf 882782497342373900) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 499741) (lf 9371648634557661675544) (lf 7748524331441874059332) (lf 499741)) (node (lf 96718788214909369626001440) (lf 9297996781644673400884) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087635) (lf 141300398407748) (lf 6376087635) (lf 6376087635)) (node (lf 9445872513900345131196) (lf 7305658328797149446158) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 1098960780235522070) (lf 2617319431)) (node (lf 12550791341) (lf 9371729701549977747484) (lf 1126015363751723090) (lf 12550791341)) (node (lf 1486237360290619402) (lf 9298239990318203011150) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2105561) (lf 6124994647185017716744) (lf 2105561) (lf 2105561))) (node (node (lf 112711552868493) (lf 3441009) (lf 8707755005684329529380) (lf 112711552868493)) (node (lf 16174686377) (lf 9150404802561591132190) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 1157559254048997388) (lf 5436465225) (lf 5436465225)) (node (lf 69826438094895) (lf 137448081276936) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 30238650327047) (lf 9371648630159615164432) (lf 1062940778907402278) (lf 30238650327047)) (node (lf 16845889723) (lf 7600977387255553949740) (lf 16845889723) (lf 16845889723)) (node (lf 52232641470487) (lf 1125990077601628196) (lf 52232641470487) (lf 52232641470487)) (node (lf 13872528070710259515480) (lf 891789699415851020) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 86441664369572614550765582) (lf 7822194189957278826520) (lf 129755526299716) (lf 86441664369572614550765582)) (node (lf 9445588753034933305504) (lf 9298113875234985246772) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1126021967399051466) (lf 945866983227408458) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056893) (lf 1107963581577969678) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 8707773012386257649686) (lf 40134926082057)) (node (lf 59927477723173) (lf 7527109337371195686940) (lf 9224471044914414518380) (lf 59927477723173)) (node (lf 42336231399437) (lf 9298276037806919712880) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369543845) (lf 9224110701968642834440) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863536647) (lf 3539321) (lf 11006754852) (lf 43433863536647)) (node (lf 134702591025317) (lf 8043699237328807100446) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948553) (lf 945833995731091470) (lf 16174948553) (lf 16174948553)) (node (lf 16577880275) (lf 9002650696090946486284) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 8043564121643404345360) (lf 909835981346619442) (lf 118209782210711)) (node (lf 12685058221) (lf 7600878309163263246382) (lf 12685058221) (lf 12685058221)) (node (lf 118211661586583) (lf 1157554857747251238) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702428837122097210) (lf 135249326424076) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1351717) (lf 8043618169236979400728) (lf 115462009143366) (lf 1351717)) (node (lf 125907571875973) (lf 9371909859828724056118) (lf 125907571875973) (lf 125907571875973)) (node (lf 16980353243) (lf 1098993766457311314) (lf 16980353243) (lf 16980353243)) (node (lf 3449251) (lf 111060204470286) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812294115631236) (lf 3539273) (lf 1125982378402889750) (lf 900812294115631236)) (node (lf 130304812884133) (lf 8855419025868775440412) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 891801246032773128) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930605) (lf 1107960283043086344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187857) (lf 3441023) (lf 1062940778772709414) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 7379508369780556333096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605092909203) (lf 141297310908438) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461525) (lf 90169349013516) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080612363) (lf 9150566924451595370512) (lf 115456103563314) (lf 2080612363)) (node (lf 12819325111) (lf 9371909855430677545006) (lf 12819325111) (lf 12819325111)) (node (lf 8120901705) (lf 129753177489458) (lf 8120901705) (lf 8120901705)) (node (lf 9372076526007534436538) (lf 82472901722126) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 810742502202318980) (lf 6641539521041959993372) (lf 1126008766681956422) (lf 810742502202318980)) (node (lf 118211393167559) (lf 8043744288718243676218) (lf 118211393167559) (lf 118211393167559)) (node (lf 6375989279) (lf 1157559260491448428) (lf 6375989279) (lf 6375989279)) (node (lf 3440913) (lf 1062927584767868942) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597579) (lf 3326235) (lf 7453232285785140805654) (lf 1597579)) (node (lf 97318121824421) (lf 7527046286976412385308) (lf 9224480033421971603530) (lf 97318121824421)) (node (lf 972891882211819716) (lf 9298113888429124780108) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1056849) (lf 630578722004631560) (lf 1056849) (lf 1056849))) (node (node (lf 42334217707533) (lf 3375457) (lf 90167335862308) (lf 42334217707533)) (node (lf 3288670225) (lf 6715425577628246376478) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 1157532865769537548) (lf 122609439695047) (lf 122609439695047)) (node (lf 8855504637150434525356) (lf 909801898902110216) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5704687641) (lf 5829855753602429288464) (lf 9224281855247157641254) (lf 5704687641)) (node (lf 16711622839) (lf 7379508371979579588652) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 1157536165915082788) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672215) (lf 76973196328972) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120957017759884) (lf 7379409281792660979736) (lf 9002902928456405270596) (lf 120957017759884)) (node (lf 1564833) (lf 8043699249423435006004) (lf 1564833) (lf 1564833)) (node (lf 8255135827) (lf 1157560357318737988) (lf 8255135827) (lf 8255135827)) (node (lf 2089087) (lf 8707610878401625505806) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 7748515298953851863062) (lf 4764852231)) (node (lf 15772115117) (lf 7527082315773431414812) (lf 135255768875116) (lf 15772115117)) (node (lf 129207314800843) (lf 9298239993616737894484) (lf 129207314800843) (lf 129207314800843)) (node (lf 9445732885817342951584) (lf 7748308125674411048968) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7526974222789667537028) (lf 3539313) (lf 8707773020082839044132) (lf 7526974222789667537028)) (node (lf 168229171789875) (lf 7527109338470707314718) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965261) (lf 738678859104550926) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132323242064) (lf 1125974681821495304) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10256632915856673923078) (lf 7379409277394614468624) (lf 1107976775717994534) (lf 10256632915856673923078)) (node (lf 4094124077) (lf 8855364991469339918380) (lf 4094124077) (lf 4094124077)) (node (lf 103367511432038939215151174) (lf 882796797234806822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872528070710125068344) (lf 909804097925365772) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 999903581619609750) (lf 7600869289869380583448) (lf 137452107808836) (lf 999903581619609750)) (node (lf 1728707) (lf 9298140896832749518900) (lf 1728707) (lf 1728707)) (node (lf 6241869909) (lf 111061479833674) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 107761669537806) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9740205152083657170950) (lf 3473729) (lf 945838392502534166) (lf 9740205152083657170950)) (node (lf 90673421238059478307602444) (lf 8855274910680699322396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 88520082333708) (lf 59928551661581) (lf 59928551661581)) (node (lf 909351) (lf 7748380183268449107976) (lf 909351) (lf 909351))) (node (node (lf 81605370723245044522893318) (lf 3277179) (lf 1062939679395774500) (lf 81605370723245044522893318)) (node (lf 134153036562613) (lf 8855392005370522796062) (lf 134153036562613) (lf 134153036562613)) (node (lf 1728595) (lf 1062938032275816462) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 675616913275142156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 963870386419859607) (lf 8043591143241168617488) (lf 108859033698354) (lf 963870386419859607)) (node (lf 16980091053) (lf 9297978763947629002798) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061571270) (lf 1107976778603741222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140443) (lf 1098955282677874700) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 160531650773029) (lf 9371864807339775852568) (lf 9224317901636362715206) (lf 160531650773029)) (node (lf 7822338331541218279556) (lf 9372026953419035902006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832803997) (lf 1157562557281550418) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 9224281842053018107918) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006739467) (lf 3260747) (lf 7231871364596804927524) (lf 1006739467)) (node (lf 61026049777679) (lf 9372026939125384740892) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 17248092168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639371844329504812) (lf 107761266884616) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 82209907356971112272592904) (lf 878288799225069596) (lf 7748515307749944885286) (lf 82209907356971112272592904)) (node (lf 135802505322663) (lf 7379517376979811090472) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929188018558074372242) (lf 10805755926) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 9224110704167666089996) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6107144203) (lf 9372026932528314974224) (lf 15838576690) (lf 6107144203)) (node (lf 12819292335) (lf 9150666020136072118318) (lf 12819292335) (lf 12819292335)) (node (lf 14564384969) (lf 134151224066098) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658419772) (lf 738668407570071566) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1026919682631049348) (lf 7600770212876601507868) (lf 945866979804856394) (lf 1026919682631049348)) (node (lf 117661570228418) (lf 9371927876426256826426) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587355) (lf 135250735710318) (lf 17114587355) (lf 17114587355)) (node (lf 3178773) (lf 1098956382189502478) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 11074084997) (lf 3227941) (lf 747680008897871894) (lf 11074084997)) (node (lf 101716168335497) (lf 9371720694350722990108) (lf 135254024044626) (lf 101716168335497)) (node (lf 972891882211819656) (lf 9150666036628746534988) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1827025) (lf 639585917232857096) (lf 1827025) (lf 1827025))) (node (node (lf 9887797121270329483274) (lf 3490145) (lf 7748515306650433257508) (lf 9887797121270329483274)) (node (lf 11879702701) (lf 7600869293167915466782) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728646) (lf 1157540562351046668) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8523751535) (lf 8707809033486695284744) (lf 8523751535) (lf 8523751535))) (node (node (lf 151738242203672) (lf 6420169578360718196752) (lf 9002956955159259398182) (lf 151738242203672)) (node (lf 12416524441) (lf 7896017206044386557996) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 17248321572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805995245751) (lf 7748515293456293724172) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302559) (lf 8855148807692109463576) (lf 111063828348996) (lf 1302559)) (node (lf 1548449) (lf 9371864822732938641460) (lf 1548449) (lf 1548449)) (node (lf 138003542139083) (lf 909835987185123398) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186097745982) (lf 882783596854001678) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1122313) (lf 3277107) (lf 9224254824853300346902) (lf 1122313)) (node (lf 15772016779) (lf 8855247889082935050268) (lf 16778215534) (lf 15772016779)) (node (lf 8634004080183119200394) (lf 9150566962934502342742) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990891) (lf 6125057697579801018376) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980976582788) (lf 3342709) (lf 9224281854147646013476) (lf 7527046286980976582788)) (node (lf 4094074931) (lf 8043618172535514284062) (lf 4094074931) (lf 4094074931)) (node (lf 7583965201) (lf 141296774037518) (lf 7583965201) (lf 7583965201)) (node (lf 140753663525072) (lf 639588116256112652) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 87421443301523) (lf 6715371526736136437776) (lf 9224480013630762303526) (lf 87421443301523)) (node (lf 8389107765) (lf 9298239971626505338924) (lf 8389107765) (lf 8389107765)) (node (lf 119311441748167) (lf 1157536166049300518) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 8707809035685718540300) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270367) (lf 8855247886883911794712) (lf 1107993268392411204) (lf 270367)) (node (lf 1459212463857270853) (lf 9372080995515052818484) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820749) (lf 1157560357721391178) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 7748524301755060109326) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110511187370117) (lf 3178821) (lf 10067230742) (lf 110511187370117)) (node (lf 11611185293) (lf 8043681221830785957916) (lf 11611185293) (lf 11611185293)) (node (lf 130306155323595) (lf 725156514947497992) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 9002758780282980319240) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124972175) (lf 3391869) (lf 1107975676206366756) (lf 113810124972175)) (node (lf 1499191) (lf 8855419026968287068190) (lf 1499191) (lf 1499191)) (node (lf 185823505580115) (lf 1098966829294845966) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675407238955171892) (lf 8707538819708075819020) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 5972893719) (lf 8043618164838932889616) (lf 13556596786) (lf 5972893719)) (node (lf 4228341807) (lf 7600959373956556062766) (lf 4228341807) (lf 4228341807)) (node (lf 1777753) (lf 107762944606258) (lf 1777753) (lf 1777753)) (node (lf 140204578791643) (lf 9224479999337111142412) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 95119098552453) (lf 9371909843336049639448) (lf 135253218738246) (lf 95119098552453)) (node (lf 1630279) (lf 8043681238323460374586) (lf 1630279) (lf 1630279)) (node (lf 9298154428528259072156) (lf 2105454) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3244301) (lf 9002956941965119864846) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5033287691) (lf 3457357) (lf 91270471270436) (lf 5033287691)) (node (lf 97318524477583) (lf 7379454321087469649950) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 1107974028146950152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 9076680864566774104072) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 79724190736521) (lf 878304192522305566) (lf 9076680881059448520742) (lf 79724190736521)) (node (lf 1107989974287310998) (lf 8043618178033072422952) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48933972369477) (lf 1157559254720086038) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298262528114529304756) (lf 7453232280287582666764) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6107389983) (lf 6198808653873847435288) (lf 16778215474) (lf 6107389983)) (node (lf 17114325167) (lf 9372062977818008420398) (lf 17114325167) (lf 17114325167)) (node (lf 16711885013) (lf 141304022384690) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245805) (lf 7748371179367729233934) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2751782919) (lf 8855148809891132719132) (lf 13556891722) (lf 2751782919)) (node (lf 40136939708425) (lf 8855365006862502707272) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038111) (lf 1157560360539963508) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 9224470993237368012814) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 13221798021) (lf 3424553) (lf 945838390623223830) (lf 13221798021)) (node (lf 792726454291169416) (lf 7600842270470639566876) (lf 9076861049233799479378) (lf 792726454291169416)) (node (lf 50032947060747) (lf 9372062994310682837068) (lf 50032947060747) (lf 50032947060747)) (node (lf 1810641) (lf 78074452492296) (lf 1810641) (lf 1810641))) (node (node (lf 112710479093899) (lf 3309933) (lf 9224254832549881741348) (lf 112710479093899)) (node (lf 11879686313) (lf 8855247890182446678046) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378695822) (lf 1157554856002420748) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69826572574767) (lf 129751499767816) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650343447) (lf 7379400270195359711248) (lf 11140972582) (lf 30238650343447)) (node (lf 8254890043) (lf 9297969755648862617644) (lf 8254890043) (lf 8254890043)) (node (lf 1098999269653364932) (lf 1098968479837356068) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1117028513516011702) (lf 7453376395475658784780) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 4228112399) (lf 7822176175558769311768) (lf 115461874925636) (lf 4228112399)) (node (lf 2105529) (lf 9298086853637220974644) (lf 2105529) (lf 2105529)) (node (lf 138003407855819) (lf 17248600134) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153061709118423230) (lf 9529868302) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 40133852209159) (lf 3424567) (lf 8707754997987748134934) (lf 40133852209159)) (node (lf 128655344107658) (lf 7379517370382741323804) (lf 1099008059236008044) (lf 128655344107658)) (node (lf 44535388921925) (lf 9372081014206750490710) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676933) (lf 7748371176069194350600) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3424633) (lf 9002956954059747770404) (lf 25840603766799)) (node (lf 7852171315) (lf 9371783745845017919518) (lf 7852171315) (lf 7852171315)) (node (lf 14027448465) (lf 909815644944941070) (lf 14027448465) (lf 14027448465)) (node (lf 16577896691) (lf 7748272099076415275020) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782161559) (lf 7600833256674315042832) (lf 13153894450) (lf 118209782161559)) (node (lf 12685107381) (lf 7822230230848925761582) (lf 12685107381) (lf 12685107381)) (node (lf 122609976631495) (lf 11141390374) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 9224317869750525509644) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319071) (lf 8855256894083166552088) (lf 909835983762571334) (lf 1319071)) (node (lf 117111747322053) (lf 9150503894947532996662) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241755165) (lf 17248698450) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 9002902898769591320590) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261177481) (lf 3342661) (lf 1062931982814380054) (lf 110512261177481)) (node (lf 15906218125) (lf 9371864809538799108124) (lf 15906218125) (lf 15906218125)) (node (lf 112713566560397) (lf 738678858701897736) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056427) (lf 891787497708077064) (lf 2056427) (lf 2056427))) (node (node (lf 783713206245908618) (lf 3506557) (lf 891803990382493734) (lf 783713206245908618)) (node (lf 65424633258023) (lf 9150666011339979096094) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211795902611) (lf 738678859641421846) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028053) (lf 7231862344203410636812) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 972865490711134344) (lf 8043681215233716191248) (lf 1107996566926999602) (lf 972865490711134344)) (node (lf 8523341879) (lf 9150539919346505515054) (lf 8523341879) (lf 8523341879)) (node (lf 5973401625) (lf 115459526115378) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034555501134010) (lf 7231799294908138962958) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 125905424130181) (lf 9372026936926361485336) (lf 9076861042636729712710) (lf 125905424130181)) (node (lf 47833655336967) (lf 8043708259921224646714) (lf 47833655336967) (lf 47833655336967)) (node (lf 6376087583) (lf 17248993398) (lf 6376087583) (lf 6376087583)) (node (lf 3211535) (lf 9530359822) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13624254603) (lf 3195219) (lf 9076545771971115532324) (lf 13624254603)) (node (lf 105015105872015) (lf 6862963501421172195358) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 1157503178955145228) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091565) (lf 108860778528776) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674566190327676371080) (lf 878304193998700596) (lf 8707755006783841157158) (lf 7674566190327676371080)) (node (lf 3825639449) (lf 9372080988917983051816) (lf 3825639449) (lf 3825639449)) (node (lf 7852433491) (lf 1157562553255018518) (lf 7852433491) (lf 7852433491)) (node (lf 69827109511255) (lf 747674511339733004) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1270064576834273290) (lf 7379400274593406222360) (lf 134148204118066) (lf 1270064576834273290)) (node (lf 516145) (lf 7896026217641687826484) (lf 516145) (lf 516145)) (node (lf 16711884953) (lf 13154656324) (lf 16711884953) (lf 16711884953)) (node (lf 139104664527069) (lf 9076536752677232869390) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11678318759) (lf 6641584557038233780252) (lf 1062960570116702282) (lf 11678318759)) (node (lf 12101460473106039078920) (lf 9298239987019668127816) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 778333) (lf 6124949611188743929864) (lf 778333) (lf 778333)) (node (lf 3408153) (lf 7453223278585886048278) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1204357) (lf 3244315) (lf 9076536757075279380502) (lf 1204357)) (node (lf 10920724715757726105608) (lf 9371702679952213475356) (lf 1107996566927294538) (lf 10920724715757726105608)) (node (lf 119310502125705) (lf 8043735291414593568844) (lf 119310502125705) (lf 119310502125705)) (node (lf 1056861) (lf 7748263089678137262088) (lf 1056861) (lf 1056861))) (node (node (lf 42333143932939) (lf 3359063) (lf 945846087204618276) (lf 42333143932939)) (node (lf 3288703017) (lf 6862972508620426952734) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300615) (lf 88520081686540) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127393965) (lf 9224263824355973709832) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14094090387) (lf 1144046259834699888) (lf 909818391576526886) (lf 14094090387)) (node (lf 12416639157) (lf 9297942734051098345516) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 1157532867380150308) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 891789696731332620) (lf 7986667575) (lf 7986667575))) (node (node (lf 761885) (lf 6198817661073102192664) (lf 108864805060676) (lf 761885)) (node (lf 1564861) (lf 7822320306140008218676) (lf 1564861) (lf 1564861)) (node (lf 6376087627) (lf 1098986072023400516) (lf 6376087627) (lf 6376087627)) (node (lf 9445872513900345000124) (lf 7453232281387094294542) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3506477) (lf 1107967979624480790) (lf 4764803079)) (node (lf 11745468555) (lf 6715425576528734748700) (lf 9224471030620763357266) (lf 11745468555)) (node (lf 120410416455883) (lf 9150566961834990714964) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777825) (lf 675614714251886600) (lf 1777825) (lf 1777825))) (node (node (lf 112711552835717) (lf 3457393) (lf 9002902910864219226148) (lf 112711552835717)) (node (lf 32439284441139) (lf 9297978755151535980574) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 1107974028415385612) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 9076861008551869251592) (lf 1974385) (lf 1974385))) (node (node (lf 47830836371463) (lf 6346391609265000529936) (lf 9003074048749571244070) (lf 47830836371463)) (node (lf 137451705696443) (lf 8043699245025388494892) (lf 137451705696443) (lf 137451705696443)) (node (lf 65426781003847) (lf 1157562554194542628) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 9002902897670079692812) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 105014031999119) (lf 6715425574329711493144) (lf 13154238532) (lf 105014031999119)) (node (lf 1614019) (lf 9371900851529957670964) (lf 1614019) (lf 1614019)) (node (lf 1126020867820241098) (lf 13557309514) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056889) (lf 7305793436785970806798) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9740061028098951421958) (lf 3375425) (lf 909809595483504662) (lf 9740061028098951421958)) (node (lf 59926403915789) (lf 7600896313666168111132) (lf 1126034055449444462) (lf 59926403915789)) (node (lf 59929625469003) (lf 9372063014101892137072) (lf 59929625469003) (lf 59929625469003)) (node (lf 1099008066820014244) (lf 747672308289945608) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 43433863667727) (lf 3187075) (lf 134151425392676) (lf 43433863667727)) (node (lf 134702859460773) (lf 8855355976573503766558) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027399313) (lf 1157540562485264398) (lf 14027399313) (lf 14027399313)) (node (lf 16846315731) (lf 9076437672385918910476) (lf 16846315731) (lf 16846315731))) (node (node (lf 819742003801809042) (lf 6715425569931664982032) (lf 945864778902454322) (lf 819742003801809042)) (node (lf 12685058205) (lf 7896026214343152943150) (lf 12685058205) (lf 12685058205)) (node (lf 135804116164759) (lf 91270270533670) (lf 135804116164759) (lf 135804116164759)) (node (lf 1702429936633724986) (lf 137448349712396) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 29140078370853) (lf 7822320290746845429784) (lf 8707809067571555745862) (lf 29140078370853)) (node (lf 125908377247941) (lf 9298140897932261146678) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853149) (lf 1157559258746617938) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 8707773007988211138574) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294652502148) (lf 3162443) (lf 9224470997635414523926) (lf 900812294652502148)) (node (lf 130303739076749) (lf 9150566931048665137180) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 909815644542287880) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 7305793433487435923464) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9346855575561) (lf 3473791) (lf 91266847490086) (lf 9346855575561)) (node (lf 101717107859607) (lf 7527082322370501181480) (lf 101717107859607) (lf 101717107859607)) (node (lf 133605361344659) (lf 882794047717539862) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664461493) (lf 738667312084975628) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3959676957) (lf 9298140877041540218896) (lf 1098993765584617522) (lf 3959676957)) (node (lf 12819325103) (lf 8855419035764380090414) (lf 12819325103) (lf 12819325103)) (node (lf 5973286937) (lf 141303082745906) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 8707538820807587446798) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682631073957) (lf 6862900449926877265948) (lf 9076897071433748742214) (lf 1026919682631073957)) (node (lf 963883583378350274) (lf 8855419042361449857082) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523603999) (lf 1157560360003092588) (lf 8523603999) (lf 8523603999)) (node (lf 3457297) (lf 9003074035555431710734) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597587) (lf 3490079) (lf 7748380190965030502422) (lf 1597587)) (node (lf 101716168335525) (lf 7822194192156302082076) (lf 129756465823826) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 9371900864724097204300) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 106390194915959185433296928) (lf 5534662808028219293704) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 42334217805837) (lf 3408225) (lf 1107975676205875236) (lf 42334217805837)) (node (lf 7583703081) (lf 6862999530218191224862) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 891801246301208588) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368015970476) (lf 9002920909869565952008) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5704687645) (lf 7379382255796850196496) (lf 115459861659686) (lf 5704687645)) (node (lf 12416622761) (lf 7527082324569524437036) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 945846092506480676) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672183) (lf 1107962482066341900) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120958896832669) (lf 7526983234382605828120) (lf 9076689904751377694788) (lf 120958896832669)) (node (lf 2105535) (lf 8855355988668131672116) (lf 2105535) (lf 2105535)) (node (lf 8255135819) (lf 1126007669787672644) (lf 8255135819) (lf 8255135819)) (node (lf 69827243729007) (lf 9002758783581515202574) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 2617434119) (lf 3162419) (lf 107762206408726) (lf 2617434119)) (node (lf 15772000395) (lf 7600869292068403839004) (lf 137454792163436) (lf 15772000395)) (node (lf 120410416439435) (lf 9372026969911710318676) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925349) (lf 82472499068936) (lf 1925349) (lf 1925349))) (node (node (lf 7527046280383705464964) (lf 3178869) (lf 909817292064899108) (lf 7527046280383705464964)) (node (lf 168229171806259) (lf 7600896314765679738910) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448785) (lf 747686058359308302) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991998988336) (lf 9224479997138087886856) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10256777031044749778950) (lf 7526983229984559317008) (lf 1125991174495911974) (lf 10256777031044749778950)) (node (lf 4094124061) (lf 9371873825534146887724) (lf 4094124061) (lf 4094124061)) (node (lf 103366625961301253300994070) (lf 1157532867514368038) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554777) (lf 9002920912068589207564) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 999903581619609742) (lf 7822230218754297856024) (lf 1062957271581818948) (lf 999903581619609742)) (node (lf 1613893) (lf 9371927873127721943092) (lf 1613893) (lf 1613893)) (node (lf 6241869901) (lf 141300801060938) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 882783599672721422) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92918464454789) (lf 3506497) (lf 9002956946363166375958) (lf 92918464454789)) (node (lf 11879686309) (lf 9150422815860589019164) (lf 11879686309) (lf 11879686309)) (node (lf 100344237589254090412032012) (lf 141303753916449) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974919) (lf 91268592222216) (lf 974919) (lf 974919))) (node (node (lf 96216999387275) (lf 3309947) (lf 9076861023945032040484) (lf 96216999387275)) (node (lf 134152768102564) (lf 8043744273325080887326) (lf 134152768102564) (lf 134152768102564)) (node (lf 50033618231379) (lf 1157554856136638478) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 7231799293808627335180) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 963870386419851410) (lf 8855247882485865283600) (lf 1098987168514752562) (lf 963870386419851410)) (node (lf 16980091037) (lf 8043618181331607306286) (lf 16980091037) (lf 16980091037)) (node (lf 8191327264458147414166) (lf 1157560355305472038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204713140411) (lf 1107962482066833420) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 160532187643941) (lf 8043735262827291246616) (lf 129755660517446) (lf 160532187643941)) (node (lf 8412634141899923931268) (lf 9298276005921082507318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353229) (lf 15839010924) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 115458251046926) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106507) (lf 3293515) (lf 7305658340891777351716) (lf 106507)) (node (lf 11142328850567594819598) (lf 9372080982320913285148) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8117504253868195217548) (lf 1062938031873163272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639378441399271468) (lf 8707745983091911983112) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 82209907429036952849072140) (lf 878304192388087836) (lf 107763280150566) (lf 82209907429036952849072140)) (node (lf 135801968320663) (lf 7600878305864728363048) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929206032956583854226) (lf 17248206870) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513076) (lf 747674507313201164) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6107389981) (lf 9298275985030361579536) (lf 901170) (lf 6107389981)) (node (lf 12819292319) (lf 9298239972726016966702) (lf 12819292319) (lf 12819292319)) (node (lf 16711885015) (lf 141303619682354) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 7231862345302922264590) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368103) (lf 7822131141761518780444) (lf 9076743951245441122378) (lf 1368103)) (node (lf 1646665) (lf 9298239979323086733370) (lf 1646665) (lf 1646665)) (node (lf 14967070879) (lf 141303753916526) (lf 14967070879) (lf 14967070879)) (node (lf 3277077) (lf 1107963581578461198) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 13221568645) (lf 3260709) (lf 9076545764274534137878) (lf 13221568645)) (node (lf 97318121808009) (lf 6862972507520915324956) (lf 137453047332946) (lf 97318121808009)) (node (lf 972891882211803272) (lf 9298239989218691383372) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2105567) (lf 7231763262812585050120) (lf 2105567) (lf 2105567))) (node (node (lf 9887797121271134789642) (lf 3514795) (lf 107763145932836) (lf 9887797121271134789642)) (node (lf 11879702697) (lf 7822230222052832739358) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 10805673996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 945830695921139720) (lf 7584211023) (lf 7584211023))) (node (node (lf 151738242203676) (lf 6641530507245635469328) (lf 9076743931454231822374) (lf 151738242203676)) (node (lf 16711622825) (lf 8043591158634331406380) (lf 16711622825) (lf 16711622825)) (node (lf 990910679573217476) (lf 1062939682818326564) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204310192311) (lf 107761535320076) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 2080563215) (lf 6641584554839210524696) (lf 8707773037675025088580) (lf 2080563215)) (node (lf 2105533) (lf 7822347327737772490804) (lf 2105533) (lf 2105533)) (node (lf 122610245066955) (lf 909835985037639750) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711701987074490430) (lf 891790796242960398) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13745036271623) (lf 3309875) (lf 7453376400973216923670) (lf 13745036271623)) (node (lf 102266259734666) (lf 9297969746852769595420) (lf 135256305746036) (lf 102266259734666)) (node (lf 8634058123378647646346) (lf 9150666042126304673878) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925315) (lf 738665109035188232) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 3252619) (lf 115459727441956) (lf 1171471)) (node (lf 64325524299827) (lf 8855274911780210950174) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448525) (lf 882794047180668942) (lf 14027448525) (lf 14027448525)) (node (lf 140753663525040) (lf 7231763265011608305676) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 100615582834835) (lf 7822176171160722800656) (lf 891820483057057842) (lf 100615582834835)) (node (lf 4094009373) (lf 9372026947921477763116) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415315) (lf 945847192018108454) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315055288) (lf 945832894944395276) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 270365) (lf 9297969744653746339864) (lf 7748542346939895201862) (lf 270365)) (node (lf 178125984563269) (lf 8043618185729653817398) (lf 178125984563269) (lf 178125984563269)) (node (lf 8389369941) (lf 1126010968322555978) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 108861181181966) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110512261111941) (lf 3227973) (lf 134150485868566) (lf 110512261111941)) (node (lf 15906218149) (lf 7822338307344378200092) (lf 15906218149) (lf 15906218149)) (node (lf 114912724082829) (lf 630578723279699976) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 9076545756577952743432) (lf 15906726091) (lf 15906726091))) (node (node (lf 113811198713999) (lf 3416479) (lf 1125990074984284196) (lf 113811198713999)) (node (lf 31339772796951) (lf 9150566932148176764958) (lf 31339772796951) (lf 31339772796951)) (node (lf 185823505596499) (lf 1107974028549603342) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664576213) (lf 675616917301673996) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054252200188107210760) (lf 7600959357463881646096) (lf 1062960569982206002) (lf 84628054252200188107210760)) (node (lf 4228341791) (lf 8855355985369596788782) (lf 4228341791) (lf 4228341791)) (node (lf 5973401685) (lf 141300398063666) (lf 5973401685) (lf 5973401685)) (node (lf 140204578791611) (lf 6051207674188580175886) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 125905692598437) (lf 9150566928849641881624) (lf 137452242026566) (lf 125905692598437)) (node (lf 47834058006599) (lf 9298059835337991585850) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087639) (lf 16375881844) (lf 6376087639) (lf 6376087639)) (node (lf 3260685) (lf 9076743918260092289038) (lf 3260685) (lf 3260685)))) (node (node (node (lf 614411) (lf 3490125) (lf 8707610890496253411364) (lf 614411)) (node (lf 12819226791) (lf 7895963155152276619294) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898083468) (lf 1125988426656464904) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 9224254817156718952456) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059465) (lf 981891931754414110) (lf 9224254833649393369126) (lf 114908697059465)) (node (lf 9076653869361651826838) (lf 7822320299542938452008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51132995625029) (lf 1107967980363235350) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040562678857908) (lf 7748380185467472363532) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6107389963) (lf 6346382606463792283672) (lf 129749754937394) (lf 6107389963)) (node (lf 17114325151) (lf 9372080992216517935150) (lf 17114325151) (lf 17114325151)) (node (lf 14564368537) (lf 891820489163980868) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245789) (lf 90169483231246) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691307015) (lf 9150296715071022415900) (lf 134153975529546) (lf 3691307015)) (node (lf 12101460473106039095364) (lf 9371873840927309676616) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114587343) (lf 1126034058066739316) (lf 17114587343) (lf 17114587343)) (node (lf 3227927) (lf 6125057705276382412822) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 882795696314450053) (lf 3457321) (lf 10066739222) (lf 882795696314450053)) (node (lf 828755251310133384) (lf 7822203199355556839452) (lf 9224435001823744327762) (lf 828755251310133384)) (node (lf 12175256455500821782538) (lf 9372081008709192351820) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2105565) (lf 639585921259388936) (lf 2105565) (lf 2105565))) (node (node (lf 112711552835723) (lf 3285391) (lf 7453376408669798318116) (lf 112711552835723)) (node (lf 11879686289) (lf 6863008537417445982238) (lf 11879686289) (lf 11879686289)) (node (lf 999912930287337614) (lf 88520082178060) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856700463) (lf 9127706632) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 7600761199080276983824) (lf 134151559610406) (lf 47830836387863)) (node (lf 8254906427) (lf 9371756731943835041836) (lf 8254906427) (lf 8254906427)) (node (lf 1098999269854716100) (lf 1157559255659610148) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1144050661371592886) (lf 7748524300655548481548) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 6375596047) (lf 7895963151853741735960) (lf 945863681269973060) (lf 6375596047)) (node (lf 1450145) (lf 7896161325630509187124) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029675210) (lf 108862456578118) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153061708849987774) (lf 1062927584633176078) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 22541666230281) (lf 3473719) (lf 891795196973989910) (lf 22541666230281)) (node (lf 128655344124042) (lf 8043600157037493141532) (lf 1108015258624966764) (lf 128655344124042)) (node (lf 59928820162635) (lf 9298239996915272777818) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676901) (lf 90169080578056) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 3449251) (lf 9076743930354720194596) (lf 43432789811215)) (node (lf 4094074917) (lf 7600959365160463040542) (lf 4094074917) (lf 4094074917)) (node (lf 14027432137) (lf 1157536164438687758) (lf 14027432137) (lf 14027432137)) (node (lf 16846332147) (lf 78074720927756) (lf 16846332147) (lf 16846332147))) (node (node (lf 100615985488019) (lf 6715398548333900709904) (lf 1062957271447273522) (lf 100615985488019)) (node (lf 12685107373) (lf 8043591159733843034158) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068499) (lf 11141128230) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979451) (lf 129751768203276) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319069) (lf 9150404799263056248856) (lf 9002920943954426413126) (lf 1319069)) (node (lf 125907840344261) (lf 9371864823832450269238) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369885) (lf 1157554860700041298) (lf 8389369885) (lf 8389369885)) (node (lf 3326211) (lf 9076689875064563744782) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 9224434968838395494422) (lf 110512261243017)) (node (lf 97318390243469) (lf 8043708243428550230044) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629963) (lf 747686057956655112) (lf 130306960629963) (lf 130306960629963)) (node (lf 1925323) (lf 909801896485994504) (lf 1925323) (lf 1925323))) (node (node (lf 927828394321764490) (lf 3539325) (lf 909818389160411174) (lf 927828394321764490)) (node (lf 65424633258007) (lf 9372026940224896368670) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410819158163) (lf 747686058896179222) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028021) (lf 7305649320498383061004) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 972878685320454294) (lf 7600977371862391160848) (lf 1126010965704917042) (lf 972878685320454294)) (node (lf 4228243487) (lf 9298113871936450363438) (lf 4228243487) (lf 4228243487)) (node (lf 5973385289) (lf 141301337702450) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501002938) (lf 7305586271203111387150) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 99517413499013) (lf 9298275989428408090648) (lf 9224434995226674561094) (lf 99517413499013)) (node (lf 4899528711) (lf 9298086856935755857978) (lf 4899528711) (lf 4899528711)) (node (lf 6376054863) (lf 16778535034) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 134149948997646) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171595) (lf 3227987) (lf 9224119724561060380708) (lf 1171595)) (node (lf 855780697969049742) (lf 7527046288075924013086) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 43435743043599) (lf 725162012774154252) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057627309) (lf 8707754990291166740488) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674638256168252850316) (lf 927848737702264884) (lf 9002902911963730853926) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 6641611587432091074604) (lf 8120639541) (lf 8120639541)) (node (lf 5973385285) (lf 747687708901818404) (lf 5973385285) (lf 5973385285)) (node (lf 69827109511223) (lf 9002758782482003574796) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1270064576834289674) (lf 7600761203478323494936) (lf 135247849963570) (lf 1270064576834289674)) (node (lf 499769) (lf 9371765743541136310324) (lf 499769) (lf 499769)) (node (lf 1794139) (lf 17248583748) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 9224110705267177717774) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12215189671) (lf 6715371533333206204444) (lf 9003074068540780544074) (lf 12215189671)) (node (lf 114912455614661) (lf 9372026963314640552008) (lf 114912455614661) (lf 114912455614661)) (node (lf 778329) (lf 630578717978099720) (lf 778329) (lf 778329)) (node (lf 3424537) (lf 7748371183765775745046) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p39408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe140d181ad15514cde44a87ab0f5e2f443d88bcd0f5a2f4c48186290c4a187c9a686650cc62c845df933726924d14236847700fa02944a981bb2682145c2ad8569178a270426e92a9268d4cde3d587af17a218941d1839d060a4d2c99b534998da1eac3d78bd1178215843d68bd30d9a1e8439688c10f8e207c45e87c50fca1ec45e6934d0cc62efc3328b21112a18a430f83a1072e4d2498f847704d20efc0e28dd904161bdc0e98af2a63f0214052895303764c7a9a6c8951ba14d2e181830515e6017c4e05349851e0a44579805d12a54d1e31283a3073a058a9a2c8950f561ec45e687ad17a60ef49a1cbbf0cc637429a0c8950f561ebc5e887b1179a1eb45e987a10c52189430f83a3072e147c0c786cb14821cb499e8183117a199433187c516422efc3f28477014a254c148931f896a03ca44ac7ab0f5e2f443d68bd30c4a187c44a863d0c763764366851f1781225632c87ab0f5e2f443d887ad0c4a187c344931f112a15842b28bc117760ef428b533f852212d43594335866a1dca44ad31f0f621eb432c86890d161eac30f83a3072e4cfc9a0889514814d0633087ab0f5e2f443d88bcd0f5a2f4c3d0862507460e742df833b0ee64cf446a838306060c143e18af31382228c0b186b300be12c45dd533f8f561ebc5e887ad17a6189430f86cb0d9a14645e0533d867616fc3968773267722ec996c8d711a94c7e3d887ad0cb21a2434586610f561ebc5e88bcd17a61e8430f83a3072e4cb45798303051e4ce499d872d117622f43e187c511aa22943598605096a1dcc4a9833b014a4c7a99dc7b10f5a196434487ab0f5e2f44314862507460e742ad85610aca15a45e28bc1177627041de815f0a8a103299cc7ad0f561ebc5e88bd3073a0e5c36586cf059a2dfa99bc16313814cd631483a3074202940815331a6620eea999c3b326632174997d29503a11f0668a8d7f0f82072242dc8191037222c42d47c190361f041dd532d8f621eb432c868b0f561ebc5e88bd312060e7499692cf16fe1b3c32c87b10f5a1a2c12e8ca4a65b1b0431c4bc99b5237843d5861f0c2e167c6de858917914cae6f093299b5216246de53279bba4c963248dd4a647347c15c8d6ea643187c1d1839703214c7e0c88a40994b32943d5861f072e0e8c98ec1910306290298dc07508414c6626b88818006220444f87b8a62f18a4312801b0026105a98ac153000601343d987cf918e1f3a989c54511054c4616181d0a61f1ec43d686590d114c363d585f70c594c2e1b481aea6130a740e9821894274c24198832d14254c26505833914a14c1e1c2872b25ca212a982c38f0c2e06ba981c34725f54c060df85cd031d4bfe0fc827ea5fb0d0497dc1bf031d4b9e1b692e6957f2afc2d052ed8d7e18e2646c3a7097217ac97b92ed0c5a109c2b983d29913322464683a4a5f3185c30c83a48d771ec435d52f78b82170c1e952f5884e125a979c84907094bb625c92ed0c592afe27584ed0d8e1692544cabf018202fc5444abf957e02f45aa52f1874e0f42977c6bd0e3506ae0de81aaa5db100424b52eb8d861c62974c7cb11314b9e0fc82f0a5cb1f1445e4249870a092442492e391ae208a44ac0a903211f263e488950c1d21de44b8876904b209445488da91c3238c4704805900a1fd646487f4a5c3080410c52dfa182162c85a52dd8af21cda96dc4d502fe4b6643f8807916e201a96bc07b0021349e2668106990719543484c81990632041d24d259a4a349c1d252d583a6088a969c6c30c714b4604f8010a59f074c1a282caa59b18fc322846c82b707040ad41a9837a06a2965c3bd082d4b2632a8638930f06f40e08986a58f0ea4008529789ae4a5c3fa52c58c7a18e20b0c1c102c14b0e0de836903511f763ee88c910d14b0621192bf90d621fa95ec80b2577222c46752b98cba18e295bc65f0c714ad645b87dea5670eac32f84388a4b1494291860ea563106c22743e787520f9a3cbc7a30f2d4abe1c288a711522132956c87f119722dc46552ab80f609540554b778c8618e2443c8e3110d220e1d483ec8f7b135444186d50f7a22ca3fcc89f0ff12d663d887ad0f562ddc5b8866316b14aa6314861f0022005c0098476a54f0e841cb801d254b006c13452a3a4d610923dbc7b700054a869348806a53f01e493b47c18f8221723ddc0030f7a1eea94ec19702fe0334402929b91921f7294cc6bf0dd94a5e464887c90d722dc435485590aa231c41752958f82206a949c64d1ba949f63d887ad24f94a461d5801b08ba0f4a947d26110f54a360379252a4ff1ec43d6927ea4af000c92b81d0a517231c3f6528980de060c0be52878d9e1b34942c2ad24f21352941c88b11054a0644f8880a4ff095c345527d88b61a2293dc4d7055e49e6441888b106d49de00d8010a4eb060c08b527385b633e2938c82f1023231c408526f85760ab23e9c8c70fa520d644f8834a4db108c935c00310d649a645b87b6a4b71c145ba4b078f621eb492d8b06a4c7498c1db5267911621ba932c4430845498e4339261918e215292fc7af0f56150c38c525d80f203d4070525b8f621eb4333866916dd2c1e5838663160949660e7800324af204446387b2a4ab01dc123844924a7060c04b525180f20042927cdaf0b163702926c54509e130fe3338669187d134629084d0a4970e841ce81f90435) (ReplayFast.packedGroup 6 0x235431f87c304461f8c01a80f2a6c71ec43d586290c3e0e8c1cb846f085602046208191260a29b40b48adea6c30a14359535f810200429aecd9d1b5211f46ea43358d9e0cd26f3cde71afd4d6e1d0839d25a94d6605f860f01de1f1c44947e78c1e1ffc45f88908f8f1f1c3f353578f621eb43d58ae10cc62b7a9aac7af0f5a1eac35e87190e361bbc29082d505624d4e2699279a4f20aaa9a1c7af0f564d0a9a8c6430ddd4d3e5908010a69b1ebc3d5839d071e0bc417986bd2687152c38c533787420e5c1348b2101594cd63d887af0f564d0a98fc3dd0771379e99a8c6c9acf1ec43d687ab263e4cdc62449cd9ace379c1ce838f13994d2e32181eaa6634cc457e53499b1a110c6da53458f5a1eac3148625082e30040208c6ca6874ce43318c47267b1c0c61c53398f5e1eb43d58c4b0e0630f299bc66716714c7e3d887ab263d4cd61fa8d9c95f71ec43d589dd15f62ffc998c04518d949ce6b992731a9d4c7e3318669166d4c761ce8397059137961dd885b90b6073a6a2c27903f91fae3e587ea983300fc6364905920a358a5dfc19719952416482839d072e0b2448287ab1a2a0ae45ca4b2b80f602ba482cbbf0f561eb460f87b1183224149a78b2a920b09544824ca585aa0aaa60ec39d072e0b32607c7af0f5a189430f86ef0de21b0428b4bd18c520e8c1d080b5016601e40804bc98746187c1cb818e96b318a41d183a100ba040a4e6cd4505e60b740d14905977e1ebc3d58c1d0f5a307c3d88c191ba2199459589050c8607846ec86cf172924165df87ab0f5a307c6e88905139a37643b48de114bb4ae43619326939b1eac4828b590c721eac3d88c190f5a307c5df8dd10cca2cac48287af0c4a187c1d1839d072e1b045e48b950de22f44953819303d60f3c52e8109139a017c0b14bd18c4a187c28b4bcd8ab61cb25e4c6c11b7a1eac48286db2692303c27d8d7e96b31eac3d88c190f5a307c5df8dd10cca2cac1148b590d3237525dfcbbf178318ec9874bbf977e0ac43d687b10d1e09043d587af183a307c6ec86cd17824c3c31e8d15266235fa5e0c7ad0f62095c3474bbf8f5a1eac3d78c1d183e2e5445386cf1bb12eee1db885b0399229e3d887af0f5a18ec37786350d111a4e3e388a68d1f1a4c317868e96ff0e741cb82d281330e841cb809903be004c13440998c520e8c1d080111642074c032809900fe03fa590c3a1072e01ec1344af3844607fa51cc7af0f561c6a431c72d07fa230437bc8a910c51bc637b86310de1254e086810b1471240e00c8010912b004c00848218c2e0e8c1c781ac8f83005c1114561802a00420d1c7b10f5e1eb43d587a10c4a187c5e98bcd17a24cdc5dd84b10aca15843e081a316420a2c33286b3114a1f14430889510420ff244ac895010a1eac48189c1266e2eec31483a3074200d4020810312a522563d587b1179a4cdc5dd84b10f5e2f443d68bd303462c8433287a105161acc45187c310461f0444a8de50d9e2dfc19c839d072e0934520c1c505a5068e3d587b1179a22543d68bd303464d0a410c3af0a3d068e3d587af17a2240c4e0830503724cdc5dd85650f622f342588bc9104202a40528a4112a60a4498f87e50fce1f143e387ff109a224c0d1815690432f243d587af17a21eb45e98bbf0d9e2dfc48189c1060a1ec45e693371776159425888950c52187c1d0839708ee09a41d781c503a60ff45798865051e082c3e58820977f1eac3d78bd11206270418287c10f622f3499b8bbb0aca12c444a87ad17a61e84314861f1bca1cb433188c1177e1f1c4318bc907fa2f041d7847697931eac48189c1266e2eec01a8041266a254a481c7ab0f622f343d68bd30f82225499c8de50cc62efc5e485611206189430f83a3073a147c28c815f254e0414008809f19492f263d587b1179a22543d6935117a52f0604287ab0f622f343d78bd1266e2eec2b284b10f420c1439688bd0f8a2f040dc87e51482028c4a9829101e52f0604287ab0f622f343d78bd1266e2eec2b287ad17a61e8499e93450cc6254c0528bbe8f831b2c2b084f30f561ec45e687af17a24cdc5dd8565112a1eb45e986290c3e3744332866316422efc5e08477010a0294054895314824d1418182ff15e62dfc0e987c097831eac3d88bcd0f5a2f4c44a87af17a24cdc5dd8dd10cc62efc3328b210d9615842b2839d072e143c3208bc1010a117405280a91792254c52086bf268a1bbc181934d15e52f063d5861f07460e5c98e8c988ac31eac3d88bcd0f5e2f4499b88950f5a2f4c4818bc10d9a15849a592a726a32c849a7c6651ba14d2e1e886411bb115863d58bc10c3e18a444a87ab0f5a2f4c3d88bcd266e2eec9a58bbf08ee02143d78bd1073a0e5c6e886651642029405489531482158418182ff15e62dfc9a6c1d305914d2e33183b11b014d263d787ad073a0e5c32086f707a600741645337912a1eac3d88bcd0f5a2f4c99b9342a683029c0085337a66e00d43d586290c4a187c1d1839d072e105c1de8bc102c627040859340a68f01f400853458f5a1eac5e985bf0f622f3425a829103761ebc5e887a107464d122b0c7ad0f562f4c2df87b1179a12d414881bb0f5e2f443d083a30d9a15849a2c72d117a1f143f2889101de183c0cf80b7260a2aa29a0c18f1481068e08c87ad0f562f4c3d0861707460e3c2df833b0c1e)) (q (ReplayFast.packedGroup 6 0x424e6cbc1157a05a45f647c58c3e0e5c1d1819101361ec43d687ab120a1a243e28c190cc62fca3e2c09b0f5a1eac5378a6b14a61d043318de885f7311c4b6861f072e0e8c0c887ab0c524abc32c865f08e6241417d8d67183237a46d5858f14d50bee30f8629255e197c32c8473120a1ebc3d6862f0dda1bbc623896d072e0e8c0c889250752026c3d58625074208a413481df03a600440fe8a6d17664d3428b8107026a068c3e283cf0282273420193350cc6040c17d8df91872310a957c925075208f4926863897e7310c0b78bf294db4934314861f0c2e0e8c1c78c2f035a09342378bb314d949361d083971963190c31d8268988f1eb43d586bf0cba1d724b6c9250c52187c30b85a50b46197c360823d188e32c4320896c9963187c30b85a50cbe168c3608c49875218e2623c3a916ee29b2620c3a90f5e1eb4314861f091e10cc21c862f0c6a195c1f486ed077a11da61cc58d03063252617c3a9020a1b04926492580fe249256fc7ad0f562b7a60ec7ad0f56187c30b85a50b421954363875c92d31ec43d68a06924b25a40418924940f18ec34549258c520e841d180ff0c3e0e5c0c887ab17fe11cc4828d671832327450389249833060c64e4bff8f621eb431d86590d152d4e95786b292d30e8c9828629074203fc30f8397000a1eb43d58617073a020c117822b16a62ecc1348a6d0c7611bc126821b0b421d844b48bf1880601925e0c16f02ce2b6a5d9c6290c3e095c9a68473120a2ecc3e289cc9767187c1cb83a30322026c3d687ab0cc64d5c537816717e52d4e04186170c52089c24d822f07520fa40fe8b530c82093420186390d7e25a25b8c32124f52d4e314861f08de29b40eb81d3181d29b61d08397178209a2512c7ab144a1eac5b5816f16a5281e045808d142925a630b861f0b3e18a41d083a301fe1eac64c8da918da332c6de8de101ce16244b449859a82377416e8d6285f71eac50389251832261204dc7b10f56187c1d1839701360bec0c88a6c966f100c0314adf8caa1d8251cc68f1ace32724eec33b0b7e1dbc99d872892db18ec23b490789b2145a424c0830021210e03f8010907719141e848239ace241217dc09b05ef060c64c4137864e08f204dc7b10f5604dc4ee809b10850a06454881e8137026c41d839d072e3074164864304aa07a2124c54305e9026e41d87ab0f620bec56f82f7026e2774314861f07460e841ce839705920b340e286430422074c3658b37013609240d1811d040209343e28281028e002c0c780ab04f204023e2c7af0f564bba140c7ab0f5e1ec462386250c2e33e42a8933c849b1ebc3d6850f0d821bb2124c7ad0f561ec4624833905f62b7c17b87af188e04dc4ee8305037202143d081f916e20d7c140824881371eb43d587b118922cdc19c883b05f62b7c17b87af188e04dc4ee83050ad206e404289070f4218a4312839d071e105c5ff8de707d20fac4b681f916e20d7c14083851092212c3e187c5104622f412687291ace1be448282f50136050c008496d8f5a1eac3d88c4906720bec56f82f70f5e311c09b89dd060a15a40dc87a10346080408e835b147225b4144804115f70e140ab884b0fff22fc3ff4a398c520e8c1d080d7020120ee1d0839d0032004c1118013026e4d9a17dc7cd026e1ec43d5890707420e741c782fb10760bd409f80110032004c98b822315f520ee17d82f70c2e0e8c1c782ef03590bee0d187cd05ee1eac3d8890705f6004400c80131075254e425838490770e841ce8af285f71eac3d787b1188e185c1d1838f05f61c0c61c814103591f361d1807926090bee30b83a3071e06b408c82f703de1eac3d787b1188e04dc4ee83050ad21eb462487a10c3e0e8c1cb838f05f6063c3658a6d0e5216fc19d88b911761f343e1883b11aa0b943b783530e760c9c5f842f78f621eac48387af188e4da417b807b0022254c56f813f0282068c61c871f0e064a4c6a749538f561ec417b9369120e01ec008813713ba0bec36587af188e0c142b487a112a61f0c45d872c92a71eb43d587b118920e5c17b9369120e01ec008861f0746063c536833b0b7e04dc4ee82fb0d9604143d0861711aa1dbc0b4873b0b46310217dc7ab0f62189430f83a3073a0e5c08282cd0a32063c4a98c2e85ef4da43d587b1026e2774483839d072e33bc9b28cb100220bec5d982cd0f621ebc3d687ab0c4a185c1ce838f0c860bdc17886ed0346048c61c84dd147215425d9c7b10f56210e5d987ab0f62187c1d1839710850bee3d587b1026e277430f83a3072e4c749b142f78f621eac3128617073a0e3c35e86c105ee154417d5369826e0e841ce8019002608649b3d31715f532c603c929319614d9667787ab0f6204dc4ee861707460e741c780b703622b7c08e82f103454d8e5d98843831e042453647cb8ffe22fc3f242fb9872048c0d14137813a4d8c08c87b10f561eb462487af188e1e8409a8bc9027204dc0828adf14da30e40d1871f0ab61c0c17d835b1b9235cc0b48167250e1ca494988c505ca1f2c4215363813e1ec43d5890725ad238e471883a813f18941d1839d0026058a04ec3a3073a18940af409b8f5a1eac3d88c490f4218a430f861707460e841ce9363010a027c04e8079013601f459b8a6d260a25b42368339051206dc2df8adf096619840b48c410b4a1cec32a87710d16) (q (ReplayFast.packedGroup 6 0x2ce63c7874693f7198c48248239b6a36ac3c78822939b187c30b85a50f621eb46f18daf139a27ec4844b2580ee2c8e2c78424960b35d416d8cfc95fb2bf4670927305be34aa581c747255a135a57ed27305ba0b8467244138f5e1eac2098afd0dfe1bf45a34afd8f561ebc20981a30e062d924c2c39d071e0bcc4c281a295c31eb40d18bb70e7a2ee2537c7430e82014a536ca5318461cfc6104a538f5a1eac5ee8be10e7a2f7a51cc1691645288e582869b1605285634d8b6693f732842248de293c32c8c39f8b328d4b278434fc6a50d3e026a4f0c7b1144a1a6c5a8816f144527362c78df09287250c4af80c7125d25c6314861f08e6185c2d287b10f5a31f465f8cdb199e163c2248908928b25b449880c7128925b605f80c1151524266098c110cca2c9a46ac9050f621eb460188bd8d362c943328c0491772d545fb869d17e9229654489568fbf065c01480cd000649a43ef46d78dae1b9431c4863853e03fa430c5ed0f3d104e5a5925b16c5104620886230825207e25b92f4900712fc2e1862c8d631ea435847ed898e03fa3f4c7ad06261b7c39a4193837e064a3e6c33b0ee104f609e830b07051f1631e83ce8e4f18f41e946eb8c22185423945258ada17c425c862c89bf000c9508178895b01f421943838ae2057a029c0531bb21eb43d5839d072e0e0a1e8c3cd07a218f423943a384f208fa1c1c2cd1ac60af45da42f78cb218fc93f420b8606082a147c2cd03d90a2e362925e8323117403e80ac831f0e8c9824099912e1fa202dc291096a03ba029c3a30c3e0e5c0c7805280b316bc95840538f561eb43758bb512120e8c314862507420e741c1805302c6105c4f08c01268a379c4b8896d18da0644080804502a601e457e8cef044604140ec801080a71eb43d587af1896014c2b48305006a0e0c53781b70d9624243d083a30c2e0e3c4b6872d0216230c61988971006055c08c80590026016c00884df035a310c0b48ae080b71eb43d587cd00f22efc57040598f5a1eac17b8a6e80a700d41c187ad0f5629bc0db86cb0f5e312c04d87a1074618a4312839d13c2057c029840d00b6017c0c8897115fa021414884b5060603cc4b687e90a8a225c61e88c31799014e1d1839d0c4a1eac3d689e102be00d41c186eb176a29bc14586cb0f5e312c484809b0f4218a430f8c01096215944b686c1020a1bb4279805315fa0a3c181872d117a230445f88a9114a207c359820b0cc2026459c8d67048e307c64c846d00fa4aa2029c7ab0f5a2784484805300b200444b8806b05ee01f43e68079022a36a45708ccb0fda05a405f88c710ce10921c1c7ab0f5a1bac5da8a6f036e1b2c3d78c4b01361e841d7824d095a300425885650a4a00d43e283fd07060c0c182886115fa278445f80590fca25c40c180f28a4b1eb43d58dbd074618a4312861f0c2e0e841ce816318da2784022804115fa25c4111935b020607645e8845d1b5216842c58c42895b09341d787ab0f5a29bc0db86cb0f5e312c04d87a1074618a4312861f0c2e0e742928163082a27840c883050ad202143938c1f095a16f46de872d117622f446b88bf10e62244227860f083216142d08c428e4f1eb43d587268a4b1eb43d587af18961494181830515fa017c4f04727877a042c61945258f5a1eac3d78c4b0e4e27842b48403006a09340db86cb01361e8431286171b7a1cb408588bd118630cc45f8897077a22444018c1f02ae12b42de81190a4a153c61e4727880600d412681b705161b2c3d687ab0f5e312c04d87a100b625c414884b51b7a36744318ddd0e4e1af445e86ed117e0ef43f28c1f011603ca431c7ad0f56189430b86f90a4e153461e46eb8f5a1eac537828b0d961ebc625809b0f420e8c312839d05620bfc60786f1075e04244f08163006a1f1460083bd114e1baa3e2c4b10aca218a375c28b181e0e8c1ce862502c6005c3d687af0de21eac53783bd00b6017c60f89712696022c99b80b511a90a2e3d687ab12121ebc1d18625073a0e3c31886430c7627343e28a1513f61bac59c934f020a13740af871913c20bd414546eb8f561eb44fd86eb176a190c1d1861f072e294c0c78a3894a71eb43d583a1073a088c5298afc94731f143218a15048218ec32086290c3e28e4236807d01561eb43d58a6f13f61bac5da8d15038e042457e805913c1294e0e38d1494731eb43d5809b183e199c6e847c58c821eb43d583a30c3e0e5c92687c503262ce460f88d5011e29ba50ac7ad0f560e841ce9317013e004c60089e104464cc24fdc397073a190c3d687af05921bc24e6c64112db1eb43d586250c3e145c6198d7f09f636f2145c28b17a525a613c80e2924b15140a448d58f621eb451c890491470ea400b8403079d1f16314861f08de11dc32b8968849b1904126428b8f5a1eac99c828b18791f0e35e935509e61bb217dc6bd0c710a2e0918cf883230e5c1c782fb064e0bec1d486bf0f8a1afc39d86cb075208b404d8905095a187c1cb83a303221ec43d687ab0f421a3c6b38c1914de28542dd876b051623543e188a30d651f16314861f045a2ffc23984770cbe0f063208638845b4934116863885f7187c1cb83a3032224943d58c4712da0bec3188635047e1f141e083ed939a29ac529817513f50f061d486290c3e185c1d1838f035a4c1406d8c4107da0fa423781410782) (ReplayFast.packedGroup 6 0x1f6c43853c38ae2058a9e0c76f277f4cb497953bd8a56134a9ddc4430776108c279857f09dd4ee616a81fea76f025c3ea87b6a76b04148114d9d9b3a07b29d9c4f309d14ec61a482cca75f00a461953ad8a0a0eea9d5c7b9101205ea9d4c345052a0e929d3c02118654dae3b2875d0b8a4daa64acc9519260e929d2c4f90da94e8e16e82aaa743100c110539f8a9a05229c3c44908863bc299ad38710ae21ac2108479266a220a9cec2a10d754b3e29592cea7371724239539989760fa29cbc0250f7d4e564358422a7270c3c11053918a42220a9c7d27f1b094e362bf84d4a717006492853898a0a4de29c3c3b307de0fac99ac52126694e16269938387de4e0629083eaa6ff12dc24d52e1a5c207ea9bec81b07754dee01187b6a6f3110c1dd4c338f6e4c744358c32a6ef21541565375855e4dce41a87b8816b02d400280b0a6e309ac3ef48618ec61d741b88860a6df1d943ad83430f154db60098066a6d70d243c5536985be0aba9b3c40307d54d962bf84ef09e64d8e93f83baa6c3190428783d2a6af0edc619cc3308414d5699f84eea6a7164c2cc862ca69f1d8c3c583870f3d4d3632083cea697143c9a2c4ed267f001c1e9533d8d8e13c299cd261076d4cd6269887f10f621ac930842118660eca998c3ef07d14c7693f83b6a62f008c3dc530b89821aea984c425260b4afc26a52f789fa134a97ac58b19414bbe95f8424a5d30b7c94f52e79102134a96ec4f309a94b3e170802f02654aee3ed885ca567220c1f5847907de498c21052b1802e100c978476187fe0fa23afc7610c6a1d7a957c20503994aae25b83cea5531fd409952a1901e0e1294fc2bb055549fe9308002a4fb0b5410181fea4e708440f2413182a6008c09887f90f7149a601087baa4bf1eec41b82aaa4b70c2417a524d858a083c9a54df1857a0aaa6f5c645117d37a626181009bcf1d2431c4de3841a07f26d7c88f105d11a623483d29b57039c04a4d9d85620ab26c2c44309f60eea6b3c2d5040133e62908ccf88f2220a65fc58b07d20fac23c85211943109495f889e98fb0efc1f44c4b840607f2623c0230f75310e941881898830d343c54c3d8572306261cc4fd057a4d4a619c3ef08f20fa23bbc6bf0eee1d8a611c4fb116d308601080e70f6e1f5404a4c1f857630661558bf1a4e207421e0c3a70d7e0f025e0c2b90042495a5bbc2b1048207b24eec4f909a5235e3e488e8919319141e948c78c8a00741e948bf803a07b245bc4d3251e0eea458c6bf16ed22be2248420915320e4438489f8b16135a44dc69311191a962bf86a487a30e9c1e848998f4a277244bc30925cd222e39d8bc090a7005c5f847cd8f4a1f3219ac7a7066921163d493608e5b1e9c396472b8f4e1caa392c7a70e491e4e3d187928f2b1e8c3ca40eb837603aa076c1bb01d91ca63d387288edb1e943b640f3837603ca077c1bb01dd1ab63d486ac8d671ea435941578372055a3b7c7a50edd1dce3d287728ed71e943b547718f4a1dc2357c7a90d5d20a64298828901f225c40747bf908a1efa41cc84510712036422880c8fe721143f947db908a1f6a405c88b10151fee44587fa8fe3222c3f847d991161f6243ac8a910e920ae454882a907b22fc41e487391ae21ca449c89f1161202644f88088fdf227c3f74891916e226a3eac8b70fa90a4e46482928fa323243e8488f918e22ba307c8990c1d2236449860e909f2244307484d911e183a416c88d0c1d0e1642783848f6721341c24293905a0a4a001c7b300051efe3df80028f6b1ed40014c13874e4a7a078c1bb01e106960da81a4903f17ac40f48618f562182602c7af25b9218e0e188628fdb070c3f64191803606421c1c1c1070520ee00e883a8f8b0e9c3e244ad875612b2393c3a70e4d016e0dd805a98031ea499f4bf7874e4bda5fac1bd26152fce187930897db00649554be1861e4b3a081c1c3020503f60e180fc81f7070c07d4101838604021e7c3a7079d03fe0e180fe831b06fc0c6418b837e062a21ac3ab086906c60de81b0835b06f40d646b98f621ae235bc7b10d6d1ad63d886b4879b0e9c1e643d3874e0f4a276c3ad09d913ae1d684ea89d30eb427443cb874e0f2a1f5c3a907d50fa61d483e889df0eb427744f1875a13c2218c3ab086110e61d5843882c707040b1415d838205720afc1c102bd10ce1d58432886f0eac21b4bdf8cae49f23c5c7ad0f151ce63d787388f3f1eac3cf47378f5e1cda39ac7af0e691cce3d78732835f06f40d7479d8f561e723cdc7ab0f351e663d587988f131eb43c447878f5a1e1a3c2c7ad0f091e0e3d68782976701ec5d9413d838204f25eec0832565212e10483851096207645f881c90a30e1430792e910a12f4e2e8846c908f211c1c24bd1870a214c4284bcd80f203d4057449f81ea037224cc49f0c2a12625e3c7ad1be2346c6f18d851bd61da428282c317492f0630f8617072e0e3c2d2832714a52efe02b8842977311741344bb5976a36724b4c07f12d10e8e03f83a2976b192c6ea486f8e8e4aec4374bb38cb2097411e47b98f72000a536c2790401294e5298a6f14d92d963b48dd894db1eb43d58a6c96c7039c0654b618576072a3efc0730fbd2c165828d5296ab1b345b048cd913e2332570cdef1ad60b7c67840a1814209a20d1cae114de1eb40d18ae10e7e2f1a5a8c2250d15)))) (q (q (ReplayFast.packedGroup 6 0x2dae6ec8bb5076636a4116863d03261ec43d68659261e1a2c21d846b048232640388b6b07d2100c6368c211546332a5b5c2f71a2a08b431e930f08d632641d98da900e21ec43d686590d16090421d847916d6219c408931096d70ecc2108da8845b2dac1168dd896d719641d987b10f5a18a430f863b17fe1a245b4c25d08dd08b699386cb1afe0ecc6d48bb5051636f468f822d0772378442c8589250213525b3cd1f1b122d7e28284fd1af52d5e5da828b0c3e185c2d04b5589360fa25a8c63b0c7108b632a83b30c3e185c2d0822c914f1ebc3d688a7077a1bc25a6c24103992c1631d873b0766064c3d687ab0c3e185c32c8bff0c720894360859f169a29bc5824b4d8f5a1eac5ea8bfb0e7e2fe25a5c6590f812c165ec873d17ad289621d83b687672ed45ef83b31afd1c5667e87df19b50ece0c9865707660eac3d887ad07420e3c51283ef07d20fac247827f05ee2c14344863908764c9c38a828b03fe080c3658d1f1ac6345415d8de4960b28941f782f707d614841d986cb0f5e1eac318932705161c6c16a8dbd1a3e358c68a84d3057649e2512c3b30cae1b2c5ef87b10f5e1eb43d586250c3e289434586310c7e4c9c14587190e36145429082d5010608f418d8b490afe2c145ee4b499b7a49ec6b14a258f5e1eac51286310cae4c9c30f8bdf0c4a0ecc365828b0a2a1c64342863f010610d4582c3e5073a1b2c1cb82cb1a3e358c68a82bb170d289612086570f5a1ec434483b305ee2892551c2790825289621d8a2515452b7e10181cc9547346c1db8d6b10ba0aec9974a25887619243658ddd1a2a0a2c6b18d1f05764cca1d9cdd90c762f7c17b8c0e845b064c3d887ad0f561d6c56f863116a1064e0c980830cae2ed41d483b3047608fc50a822d1bb2064c5ef8d7f1baa28545da81930cae020c1d483b3047608fc11682f717be14145124a5380e61eea512c6250c3e0e741cb82d30a3e0f24352c7af0f5a28920c9cdd50f621eb45da83a90766196431c863d0c52187c50a846f0d1e0bdc3d58617072e2d7c551822b00fe064c3ae8c1d09361a945298de095470e741d081fd044608fc0fe82010c52185c1cb838f1546126c19383a90f5a1eac30f8617073a0e3c3ad85a105160bd42a28105177e0faa551c3a90f5a1eac30f8617073a0e5c1c783e91106015c0088143064e0bd43ad828b0b41285632c825d00f608ea4c2c13f03591f0631f86388d47017408044a7894e136e996884c88272d7c6ea43b39baa0ecc1e4c6a30d32026a1d9c6310f5a1ec431a8689076611ac5da845b082607f4100868b0f5e0e741c784db0d7a0bd41e48403077a4d6c37843c9875218a430b83e907d61f0424d81430792210a26dc6310f5a1ec431a8689076611ac5da845b082607f41d486250c3e26141f587c109b614623e0c6290c3e0e841ce883b0f820f424c2c3b3176a104c0fe83a1073a100c17b822287670ecc6bf4413876618c43d687b10c6a1a245da87af0f56189430f841300a62dd450a898505161af455187ab0c3e185c22d859f26562daa4c2c41313092a8e6c4851516a9104e2098a158d86375432686491a9d104e1d98dd5176a0e741c7841305e60a2c50a8aa30c9a34ba551c6310f5a1ec431a86890c3e185c1cb838f08b6167c1939329169e1cfc5b44a158c9a354a209cbb50f5a2a8c209854b0a8a28545a68b051bc1104e3d787ab08261c7c6ee4a158766375431887ad0f6218d43448bb50c3e185c2a58545142a2d243c78b051b1a116c6da859f0b122da25a4cd531bf20b746ba4b059baa0ecc31887ad0f6218d4344861f0c2e1e3c39e8d8d08b6167c34a8b6695470ecc6ea86310f5a1ec431a8689176a1ebc30f861715460a2c35e8b4916ae2c1434a8b6f16da1cf45a58b671aae116c2cf4b579ade33d416d8d4a96971cf45ab8ceb05b634e25a4c7af0f5a2d2c5a68de11b7a37646b1873d16ad2a8e3d88afd169126f64de811f1545347e28284fb1b8d344616681ea876737541d9820116bf19346a043b3873a0e3c5af86c3076607f41794b5fa7d60e5c31a8083047e0e3c1934b5d80da36aa597c3eb0e2a2cbc2a286c887671b0c16a93e90d8e18c43d687b10c6a1a243458bb527d6080c6ea82410876095c041823f06360ecc1f783eb0a42308c6af8c3d1a210ece5ae83b30c9237225aecbbb1a3d0ece27c83b310ba4a5441c81cd055e340a59ec06d184128965ae8b5f0d9e2cf250acdc90f1e3732352c7b10d3e1a9450a8a24a7d70ebc31887ad0f6218d434486290c3e11bc12e868aa7d30ebc3d887ad0c6218d434586890c52187c9f4846f04ce303a9f4c08327d1303e1ce83970592303a9f4c6bf071e0e5c31a93e7864e08fa9f2cde10f1e37725a4c69516914f8e1dd885d10b220e494082af14de13525abc73f250d2cbe1ce838f05e9288e3d887ab1445239e34988e6965b08440fe4b098d362d5a511cb2d14462c22596c69f0f621eac596869d165d4f8632b807d08c610d25efc63d17bd2f261d0839d0446004c07a8bc901594f7e32b8434a7bb0c3439b53db8c36184c2bb8571157d4f662e085a4a7af020c11f843501b64f4a9eac01d079d4f4e1b981aea7a3017c18a8162a79f15cc2b583e6997332dc65c862ca79b038c06f93cb8532040a6b3c26b1acd4f2620b86150aa14f1e1f783ea99df33bc67683a4a78b) (q (ReplayFast.packedGroup 6 0x2e92598c6fb1bf129ae3678b8a9133198c3328b0e8d9b2e2c3318ba2813b046404e861f072e4bec66580530c3e185c2d08a6b11321b346de8da900ee18a430f819319b624142368bb50f5632fc2c583bd185529ae6d4807702322ed431286170df2154444184791b7a276629592f49133187c30b85a100a61f0c6d487ab1132162c6de489994d627641828569113124166728904964f1ec43d6866b164e2ccc3318b308cd709043d887ad187e19aa59ac01d03d11f0e5da8b871b521cec30f86170b3e36f42c49327032637443d6839d072e358c3e18dd9059a1da415e8bac8f87026c3d787ad0f852ca601193149643064c6df84431af52be65388af1023e26624e6c2db055525c640d83b89213152c179488b97d6059c53448238a8a13c2402c0e510a51c5657c8c148cd71ec43d6890887ef0e841ce8397071e19ac2248c89088619aa04dc6290c4a026c40283f70c8a105c10884128cd7064c6c0844519390fde5da8b350c5219ac30b880501360e841ce821b0446015c5908b2900fe126c989888305160fdc02e8b2b0c6218bc0c987ad0f562dd4100826b04621d744e689711046120444587149047064c4118db896532ca45da4b35900a0e7404d83a104462ed4590805f043619ac318862f0f5e1eb43d586290c4a187c30b8397071e2cd4005807f093616840d788830eb60c9c11c81f90e36051c2a84b35900a0e7404d83a104462ed4590805704362ca633586330c6218bc3d687ab072e0e3c11d823d00222c144418b7f0eb60c9a590c09b100a064c1ce83a10446017402b83f70c3e0e5c97d9336900b19ac4028da893f7004c5e648c1a4ce2062402c66b0136064c314861f07420e7446086410c8611b410d8805013619ac314861713f62d545da49fb83260e5c1d0826916422f22460c09b0cd6064c314861f1182191496681db1baa37446ec8d7f0886241434a89fa95f31ebc3d68c1b0cca2ca24fdc7b10f5e1eb460b8c150d9e2e3a460c09b073a18c43d787ab072e4c9c38d924b059634546ea87b10f560f246ec8d6305762d0c34a8b40900b19ac31786290c2e2ed41f4849b160a1b4603f823a8607162c26a409b9baa026c029869506050fde33581930c52187c1df846c8607026c4fd8bb507aa336c402866b0c62064c3d887af0f5a1eac314861f188a309457c8303166a1be438c83e517fa15946d4872b11821bdc1fb8c1708da190436843f78956110c1fb4b358c5219ac30b87ad0f62026c4fd8c2509362ed466d88051baa064c30f8b350c8211b460b932526912cd633581930f621eb41d083970da2305c5ef8b49010a11241348d0d048e2cd25a4c7ad0f62306402986310c5e1eb43d583eb19324f946098b7f0eb51b4633581930f621eb4314861f08da0f1c368409b8c5219ac30f8193180611b466d8dd50136198c34a8904813719ac318862f0f5a1eac5ab8b4918062ed466d9327013618a4335861f032611b43d886170516167c6bf8de108861cf46084c7d90d6302603b84249807190466d866b0c6218bc3d687ab1bb21da46f08b578eb62d5c99349fb976a336c6ea84791812331c6018c7d13f5331e60486411baa11e45da88050f621eb4029869b07d230661e186d18da230b25bfc66b0c3e185c27185a08da31eb43d787b1188a37643688b7f17613026314866b0c3e064c2368cdb1baa302460c4cb5a5ca213a60cc6a100a5302660189fb8d3627ea601cdd50d42026a5b8c4f907712dbe41a82aa900b064c6e88805169319ac6d448058c8a37546bf8443169220149934b498c5219ac30f92cd120a1ec430b849526ba1a5460148058c5219ac30f92cd120a19146bf86430f62189414585151a3e1a54604466b9baa201433582410e7618bc1cb838f010604da335c80519b6332c31887af0f5a1eac993871b05aa19ac6728dbd196a19043218d7f1a2a358c9f18cc7183129be2c68b708cd7332c6de93270cd6201466d8ccb0f621eb45a48a6f0e7a1a5459a8bef044a0f245b74b498c621eac3d787190a42135c43f8891169219ba335c8050c621eac3d793270e32148466d8ccb0c5e10ec675857f09ae21fc4488b490d2a19aa5a4c7af0f5618c438d82d50e32148439f8b4899d7020c21b4ce58136198c0294cc7856213cc3784cb596ca014a402c7ab0f5a18c431788050eb63782402d3271bc21ebc3d586310e361c64290857f199618bc3d686250c2e1d7418d8cfd0a9e185c1c781ad05aa0e741788ce519d632d493d8805198d32d64028cb499d7123c4b44805832e00a4039817f100a04ca672cceb24f6339267ec63126862ed266dc1931ba12c0e3c78b0299972e1c5da4c6d80e600a494e4c218e7a2af260ec07326392ffe041823c97f7020c11f4bf980fa117421a4bdf8326191a5eccdef051637025ebd2931a7234d45eac077197d2efe12a801903d12e1e145932696eb0e741c7828b0a8a0bd21d9c43b11460eca5b6c6f90f252dae3618550960b18a430b827909352a8e00a821100cd0bde00a82f6914f0ea495c43b39b72110c6c8422da52634ba0c9cbb50c5208b41d9861709362a8c0c9422da66208b217bc21103d1093616181ce845b08b45b5824d1b7a0ecc6d4863d074e2ed432c82f7261e2ffc1e08d15087611ac1208de119322c142c480710806229c2118c6d0562219c43887d310221efc04a80390391) (ReplayFast.packedGroup 6 0x8ec1b3823c8743170c2e484ee873b02cc056829f02010e5e014929b0fea033467c813280a7014c9d4438f80a64d4a17fc05310050b460298524859f014c64642c180a618b215bc053074908b61688391059d064e35c86b505360276128823a8137014c11d81fd0402094418483a480a7014c04d809d075629720c7d27f077104de94a81cc813f14841f140538826027404183b30c6a0e5c1c793e7013a020c1d983ab031e004466d8de10326189430f839d072e4c9c37c86bd0d8a04dc00d8019013e14541668b67178e014c6e393230459014e3d887af0f5a1e843b48053174a30b461889d10f221aac17f81b90ad21cac4628bd105820adc681413787664c9c35e8397176a027404183ab031e00441d0838f0c6a04da1d0c3b3032618a431283a1072e4a9c134801503aa105c59781fe87ef222c56c418fa64e336c1d986bd031e2d946f0422d8c4a187c26685190f621eac5b38ba70d2a2e8a0c7c18f04590f265d289b7021628da116c3b30d7a37620c7c3b30d7a063c1ce8397059a358c15e86250c3e133428c87ad1665063e13c8cdb176a0ecc0c786f90d7a1b145ec8dc71bc2357c1cb838f064e0c8411641a382d229420c7c3b31bc21eb41ce8397071e063c6e486c1059a37d46b983270ed20af41908b84831f063c6f087ad073a0e3c1e48cd31b8204140d18cf115c20bd43b48197154d0f266f0878f00a61da46de81a3876637841ce8397071e1b0427381051ade33d417a832705be068a1d9c09d0756026c95b42d3903622ca145cc4309a908b63b480530f621eb434a8bee82c320e415640d590b60ee2052c21103fd02765638bb50752027406a8b43014903560c986290c3e11cc00d846c814b02746d4809b0f5e1eb4312861f0c2e029400d80190a2e168406a81612532189430f851716ce371c2c58c0682c3189430f85170f5e1eb41ce83970d962d7c1698c0d14d6302a06ac7ad0f56187c30b85a10ebe027405280190036336c6d4809b08862c841168d070b162c9c33582250402303c6ab82d5183e3622052c7ad0f56187c30b80a5160e189404e8193072e0e841348015254e18a40ea8417176a08940fe8bd6814b02740528cdb120a00145da83a901364ae432e823d0eb22c9c06a87b10f5e1c5206acda90b162ed41d4809b25721b0c37d8dc8814b336c6d484491931027666d80a5120a02745da83a90f621eb43d586290c3e185c5a1801100fe16843af822b04622c9c927849b0d3e288c46a86690cce3092052c09d176a0ea40c986290c3e4b5c239409d813a029499081930c52187c2398bb5075236a404d87ad0f56189430b839d072e04142d0929325721d7c35f831b0a320b341e983f701aa0a2c1f583b302c234aa1d9c00b0c52185c5828a5b03fa126c09f8b5901b905863d78d4b02c20af45c8428b976a04140a183e514b62f5a06acbb50f5a1eac30f8617020a16843af9293110614840a1814101aa08941008d39184608b206ac61f0c2e168466d8905164e22f492740a580162ed41d48da901361eb43d586290c3e185c1d0839701aa027408285a125264bec95c865d0ebe1b0c35f831b014a0fa4441814302820a2c0b08969040207fc11286a301550a2e6b986491ad502961ce8397059a189430f81050a3202946af8d2b1ade2c1427e86a5079235aa052c61f020a185c2d0800b1b52336c3148161160a296c24d823b05aa04fc120825501ba2a0405286fb12090586312861f0a321eb469c8d4b0b1613f49438c28813b02745da839d071e4a4c5a48ce111062bf417a8a5a81ab026c5da83a925721afc3618b430c4a187c30b839d072e168497d8519059a03540b08dc90c92493a0b0c58b1b5103563d78c2714ce043c5d5409d976a0ea43d787ad0232027406a816105162cc461d428b82c2035466d8821013a04645da83a90f621ebc3318b31186d0586410809d0232336c3e18bb5013618941ce83b302c231e40a987b10f5e1eb44ed866313bd035666d882119ca035438286f9013a04643d787ad073a0e3c145866305ea2f3a145ccdb1042339406a87050df2027408c87b10f5e0e741c782f51795035629087c3176a0354291843f0516275c6fc443f9b9a2bf46e440d58f8614845aa8bb51106336c4108ce50bc236a42238449087e02743d787ad0f4218a430b87c9111a23a43e3879306fa0d8c1b0849b016e03bc06a866316e6035c4b740d58f621ebc56e80d512d52d566288c4f15fb1ebc3d592ea93af2ed41d48b429043187c563809d023236a43d786171692332c2d08dbd1042162c61a4821976a18a430f819315fa11b408c8625073a2b1c5a483eb08060584410809d1b521ebc30b85a11b7a162c4eb811f15ad2d265da83a91663026c312861716862dac95c4afd8f86378404e8119176a0ea404d87af0c4a185c1ce838f16864ae436182f50aa22ef44418a5b15f9276616a85211871027604e87c3176a0ea44ec828b16622d0e04d8b418d8e4ae24eccbb50752026c4ec8ac716131b0c95c4ac78f8637824ecc119073a0e3c17a8bb50232185c312855113b12a066b98df5183e348a4ecc88314b62ed408c86170c4a154444184791b524a4c69c8d4f00ee276252dcb050401296652c8ac502ce2f6a45ec7b10f5a22f4563816914b529f64f18a8102de29f2583c5a10ebd1a7e34f8b070f621a7c5844b3389fa))) (q (ReplayFast.packedGroup 6 0x51c16a925f1aa902e600381c1037a08246448c970026318c0a98ce7028e00fc00280191676189c30c839b03860e54315862114ea355416482b915222b9405c81f901ba32e2104c005000e325c00c8013167606f40e089b9007e28640848a3d18b6052410489e91406317c329865118ca152c63a4209837a325c00c839b072a082405d8d74841300fc146830101d61f9440e81f5041128f664b8005000e00640098b3b143204244dc803f073606f41ca8a3d18be280c4f4811b1aeb0b245484a03838606f40398a02947b00140038c970032004c4dc803f145719346384a19800a001c64b8019002626e401f8b3b073606fc1ca8d7518c1280e4b78c5893d3070c0df87bf00064c7442e881108760ee405a810d048207424dccb3b073606f40df8395073e07044dc89e91406086450c81f9028e28f408e82c9037e28ac15c8ce2943306fc0de89e916760e6c0e1839501ba286405e8cb31aeb0b2415c8a2a96770e6c0e181bd037e0e7c0e08c5d02a600fc66e8147167627a4501821903f203746bd8a18967707040de8c5d02a633740a3803f0736070c1cf81091aea2b94548821903f2037459d8d7b817a32b26bac39b072a0b22576c971106d26e6085810901a9241e3138621120d25460e181c115da26e401f89508eaf1d5c3ce4c8f8ca6323a6b9c10b09a5322600d8c9694eb0e6c0de81bf072a0e7c1c68c89003a006c640821918aa29d46424c89873606f40df8395073e0e346448d2d18c60064682821914eb0814501816514e935be231807d0d1e1d4c21b4d6b842a32840344c35897a30d26b4c30f060e07fa6b1c6310c6a0d141a486909abf1fc440d87bb022a00f601e83b89aaf006413381ec9aa7163426b4d4f80c2019c263886295bb00b423f8add0f6d352e14884b50d611f2e182856902ae1f2c078484f887a11044274d4186120a5c0fc82209a730c1439441b18bf606c269ac58d09a934be2b9856b07d509962d385a50bd614f444142638c22187424d426184ca098415b425f84be098c15b4d2b89a6348e94783b89a3f10041f54d1b80f209f406e836f04013456040848f086934361d483e505a24f542e4883a9a0f2f249cc86b89a070fa4441856d082d33f614d87c317920fa267ac65b25a533c6175820099cb14a42694ce18fe6217266dc4c70201334e2e992fa999712ec35a4cc78c8a07aa65fc0151932328618581fe993b095411e4c9980c21fb45514c8d882e0faa63cc3770bf606ba628c5c50f1107660ec81fc989f2e1c18380a4988b08f411f8253049e310e13b82b6986f095461b4c3f89761f0c11d824f04ae1aea61dc2570c7e1a3261cc64305f530de11d823d074a2f6261ac29901ae03fa618c25504ae11da616c65f06ea0dac5fd4c2b8af215d441d4c298cbe0db41b28bfa984f0dd45b24c258ebe1d9435f878a97bf007432280830cbe2f3c0f681e9047a0cf45ef4c1b868608f260cc0830cbe23264648474982f17a4160856d0ad620ea168c2d10be220ec2b582c09193007432288c9086e4f542b985eb0b8212e41604c158cbe11d45ee8c1187d2220c597c5e9165d303e2618102981b095c31f8690981717d49e94bd9803209545df8bcd17b207b2603c33d056d300e3b486d497ff16249844bfd89b61dba5f7c26b04752f6e11e823b03d207b45e7833d17b52f6619e8bd897bf197c52d823b17b70d9c5ecc297056d2f5e3f98116979f07b418781e8979b095400c8bbf061e07b25e5c80d10e12f2626286b8978f00541088baa977b45dc7cf848122ad2ee68a483f522792ed62e482c0975707a41a281ea974f152c0a547b18c7e19641298393047a00140f683490f6111d6041843488e311d430e84709723094c5f68019068e07b25c3c01524e52e165f6801901660794261821102012dfe38d87210ade1ce25bac5f70f392dce1a080aa96d7116c5dc4b6787ea0eda5b2c5f70f3d2d7e18a814696b308540fd4b578b123282540ca8107452d562ce933c969308fc19f823a968709c415281fc9667296c24c47f7832e04cc06692b50fed2cc62c882c0965f15b417f4b2789021092590d2bf09ad2c1e32c86388e170c349ee87390e162d42582c25b15fb0c8c11e4ae190ae2b76435931a946f07f451b823e816309745d992fd01612b1e22c840105812a9e041865f17f62a060fe8a3784760d941848a3694d708fc51b823a828b0dbc0a285f5036129761b785f90932126c0d884b9028a0faa3eec4250fba033252dc65f17fd28de14e833f056d288e28283b893fb13543f9888493bf337462d89db8386070400a821100c1275e0e181bd12dd274648283ba92df09e406e496b88760eea46ac8d500e632ca482d28f09a9235642d8279117b34a43268d6890b7070c0de80dc904335643298d2890071a2c34683490b9e1e1a3e1c4bb05361ae23d8c6910f5f1a2c3d6c4c10d711eae26286b48f4317d40d547918ad61d662f882c08e2b167421b470586d217bc0d640a1853e0282352c07901ea004c4fd80ad0d470d2c97d40fd820603f414c86d08d3f0c3439c466b8ade1cda305c6030c12182c39f8359278118b608285470d8a13b2314c3170e711896971824a8c3f17d40a2836f0359185e22d93de8a4b000401b80928a470d343438788888f15f418c8162887f152c44144138afa1ce21d9c99715d2042c4fe43a580f6) (q (ReplayFast.packedGroup 6 0x2f843c586e902162b2a9f2ca670212264a5f0ca67065e059c46b81bd037e2f9456c87cd0ede1b3c33286cb15362f8453e53e3808212cc9efc18301e54f760de87a927834ca456a53378d762b52533c993037e0e54310933714d21e2c53393998dbe1b74519810d14c1299e3108395037e4cdc53487890f161afc0de89f306ae23cc4c9862b073e299c35d8a6527321d2c9e0832b14661b9c31c53c1837e070c49182910ad20c143d386cb03664ea65e888c50e594e76458821aa73306fc99b8a690c420e543c4878b26bb1afc9adc65d0ec94d4e37d8792a66f06f40df89f306ae264c198933714ce1d9c182856926a61d7c3d281bf0386248c30c81b30c560e7c1c686bb14ca0a445e888c50e561be43cf535391ae377a99bc76711ae4cdc9a4c75f1bbd4d0e3718a60a66f18641c6879f0ece06f40df89f31326235c0e087090e1e1c3451f814d023a33ec999c65d0ec5235e30c838d0e761e7446b5331838606f44958291156d293e0de81bf157205a452741a3837a06fc0d1497b837a06fc0e0897b02d2262a02dc18300b54c9e533816715ad2f960b385bf15b1264e0de81bf0382264c0b3898293c31e9c1828569196a1caa46bc621072a1cec3c481c3037a06fc31583ed264a1cf44aa932711ae0a2414889e1273a2f9a46bc1bf149618841ca873b0f122fac2df833b037a2ad42f383630f4606cc315839f11ae2f4447587970df22f94995c6bb17cd2f960d981c1138a070c4aa8627073612d442885690e6e2fa246bc1bd156a179c1b181c1138a070c4aa87a30c4e0e6c0d982f9060a0bf45db8be917064ca45f384b50e6e4a7437c871117c61e5c5f2855711ad4ca6315839f0d754c9e0de81bf07da18841ca873b0f124c9439e862b073e1aec34a8be6a543047417c92a103494c960de81bf0e861cfc1fb473d837a06fc39e81a383462aea991c6190c5601fc041849aa643070c0df8395073e09a403d801b01592c8e22e801b17f210dc68a82cf079d21be29392f68f1f01dc190858f16461e3c43753158016196c2ce871509d21724987cd2f05814c2608783baa5eb192c86252e3852a09a2966c5c725f54afe1f4888307de148469546a38b8e1a8a63ecc7d10fd4ab6326865323a132369438c8ca54f15dc0b152a58ab2177c30744758cbe11d294ec3130dc61ce294cc29f0205144e03987be8a23144428982c0a527116c21b528f80661efa6ecc0751bb11f76240826d0fb94a1e1f584b9110549fe0ae85710aee13a293cc34505912d4635e8b50a4e71b0c32a8764a49f10dc25b8438a497195435f87750ec537e600b83cc9beb170c2394def89761ae26f0c7b90fde20d408b8ddd82de0ab26ecc02109024a8a292c8710849044e29281129bab13ec6e8c3b910b237369408d8c9b930054421427384f609cc15b4469803611a26e3c45d0865370642e888509f610766c6841d077536fe15c8dbd83a236e61568db5848236ae18d823c9b53196c9b74d9188024bc23c8c4b70d8e0e84363933d0f2213ba6c6c4fb09a936262a1888290770e9c41d4d838fde205a6c0c01324a135fe2c48d7b89aa4ab43a2477d869a172c2e7877d07a6231c9524d758c2e17ac21b4d478d7e18ec95c4ce7800e02b265cc31b2509323e12381cc9913070c0de86530c9625bc6a34c75837e07044d0810b141126761cd8395073e0e34640806d1959235603588d4926f24dc020899c92130e6c0de838d0382051c484814898cb01cc0378c7a978b018c00a821a97870c6c1564ad383860704568c01300c5274e0de81c117862b4408e89d293ab06f40e08bc515a604744ea4bf18ca6352259dc4fb13a125763b487bc923b19346cf485b80d6257442d8a3d1239216e037885b00e631ea572c1c3037a037a48ec85b038606f4035807300de247463d4a918ca634da48ec96f123929d631381c30c5607040308069002e103251ec1c3037a28ae24780de93530ae44d44a03840601824dcc7690a0a0b0c36a485b90b601cc664485b92ba01ac0e1865f037a216c13c89b914052866329864b1a8d280e0e181bf03220214313862b00d602b468a8013081e02e45018d770c96360a501c9cb07ea27a66cf864d1a61272e5158c5e939336641fa89c3840a2eea4dcc42701bd25764ae807700e632f24d4cbf10559266e3268cd092bb01ac4eb807712b9263615c82ac92fb316c1028cdc92bb34cc3268dac924b06f40e081051249256e16d8d30923b323c642490f9a66319c9578d0a920f34dc3298d988413189c30c862b0c4232e427d8cc28173070c0de81bf0382001c64480b9123a243c496810b12b20824483816912b908260e181bd125a0704487839b072a0e7c1c6814912b6047c677418f86761dba05ccc97191206f40df81c1017225f44c68165000e006400981c1037a26340df897d041226e40e081bd131a06fc4be89cb1352043c4e389071392270c4cd818f024e00e462d49c387360e7c11149a987360e540e089a89373318c68289b913860c6c4e58ce7188e008c41b80030f9e013410182051a5a07fc16a8d5505720aa24e5c1c1037e25f41cd81bd072a052448389c7021e26a616489a8938707040de898d037e25f40b389c2937307040de898d037e25f4104c169139502e664b801300323224003800516760824631803702a6339c05c89b9057235524dcc1c1037a) (ReplayFast.packedGroup 6 0x6fc4f383630bba189c1cd81a30e7a16c46a5876a8667063c92586cb0cc2189c1cd81bd037e05bc0ba88d707da1d0c2ed8359066627e4198876d1a97234c47087930df21cda199c1bd038206fc4b986dd0dbe0cca65ac1bd037e063c92588d707da264c9cc932495ab06f40df8a6502ce2b525f4c62b073e1ae254fca9f17d10fde0de81bf07ed3086313839b072a18840858109059a14645c04bfd84ae08e25dbd2752516000a54fc1bd037e4c9a51dc1bd037e2edc54f816914752d960de81c1000e05225adc07d086d1a0632a86811bcd2cfe3b1875f0d862d924b1c1c3037a2b244b180bd16b52c8601492a295eb2a6c4a680bd167d2b6e362854309e1290632b807d08c610da514c0bb0f7527c620780b891af18641c6879c8e972c842114741848208f2373c3050ad24c1a372c79d0c17182c3a0873f15b5182e6108ab484174cb43b8418f91ae0e54310818f0f164d2431083950f164f920c7c6e5037e082c0c78175038606f40b78913265227d425a82910f5207044b988d703661b2c37389f90b620cc43b788dd0f92158c2ae856913de27c44fb86e30e1a27941f682fd0c151b9e0df820b031e05d40de816f11da0e5431087890d7e1d2c37392b88e9718841ca87890416063c0ba816f0e961974612474b837e06f44f28621072a1e2447681c112e61d2c36b810d13dd1b96105818f02ea06fc0de816f11da07044b98619072a18841c685d70bb6161c2c285d913e20fb44f6879f0f3a1c4c528865b0c721d8c3c586e50dce0cce4f7810d13c9063e0e181bd0c560e7c199892b148218ac1cf86bb041625ec0c78a4f0ad206cc0de81bf0666279c2d98a2915ea0fb42ed87c91156070c4958ab70d2a352a57ac20b12f6063c52781bd037e0ccc4f385b30c3206cc1c68af50f3e1be44f04be18fd64f7a57ac20b037a0ccc4bd85d70b0e16142ec8ab3155e06f40df89e711ea18641ca8621071a1e7c3ce871314a2196c3b186390f161b9c55d4a518c3218ac24a85431b49063e51481bd0666082c0df8a5115ea063c2eb85db15661c341f64a29837a0ccc315839f0f5228a257ac1bd066606fc4f3820b12f6189c2b18ab1253a2aee0848a8e94a306f40e1892b0c560e7c520c4b51451063e10581bd037e0ccc4f385b303661f2446e818e94531aec55b418f841606f40df833313ce16cc4bd88d70c4e0e6c0c786cb0e71063e0de81bf13ce0e54310818f15761e2c36e872982162ac2199c20b12f606fc1ca862102d21ca43c58333149e222e36e86df149204345144333837e082c0b49329149a17740de833307da1e8c0e1891b096a18841ca87290f161b2c3c48c250cb625ec18285690366369c396858119691ca619988d726910cce0df820b02d218ac1cf83330d762932199c20b02d218640df838d0f3e1e7437c86c31116293c39485b114a21d2c1994729841625ec2b48305038606fc0b4891b096a1ea42ee81b3072a18843e488c30e521b2c3c5933291170e340df816912f60e6c0de8395073e0704387870d1476053408e8cee866706fc47783950c4216c42d68a5114921b5c3c5420b841618ac1cf932b0382082c4e2833317d215a41828a41037e292c0e18955037a2ad40d98291096a222c0c2805a911707044e281c312aa06f455a819d03320d7c1ad87cb169e2edc304c035007e350457a405b80b612d414881a1830e214202dc2910342067c1c2809900b50cce520820b038227140df81c312aa06f455a88d70c4e0ccc304830105f20bf457a8bb717064ca43878be707da12d42f38629038227140df8a4b037a2ad40d986cb0dc61b7c5f1888b0b72158c5fe4a41841618ac1cf87a926551826105833b066618240e089c5037e292c0de8ab511ae189c1cd81b325e64cb40858be314821ce219dc1bd156a06fc1b1835b07da1c3c5db4333837e082c52581bd156a0e54310833306762e0c9f4888a95af042c5f14a6781324f8a520c6cb0dba222c2df876e8c13070c4aa829126522f9a105c8d7038606f40d981bf1326299c0b3832f1262082c2ff86090c06158c2ae856915962b3c56b87e50e1a0fb440e88eb17a20a449e048eb8c4e06f418082fd14f22a6c3718628903b189c1cd81bd11d6237c3c986f90e6a1b2c36e93e68e1b18641c6870d0f3d1f960de81bf06a60d64550870f07d9082e0de8a6702ce070c498832f13260e6c0d981bf072a2f8453c803f051a0c0499b83ed26522b543d484b527ba0d4c550870f15ae060c07981090fca2a6c972881d0e5a082c3658a40a7bb0c04146803f070a02649ef533793260c040e181bd02ce24c4146803f065e06cc315839f0f460d641c28183013203cc25a933697c306f45338167038624c44c988d7036606fc1ca862127ba2f841bd82f9060a0bf45508ad715364ca456a84b50e1e0fb49ce86f90e222b3c2f0879311d21f245f293e98dbe1e2a9cec62707361cda387c619071a1c3c3cf4be194ce059c0de88f7037e2f841aa835306b22a2c55083ed273a4f9630c838d27c94e760fc839b072a18841cf87890f161d2c9ce53e58f3e1e74361933297c3299c0b381c3037a24c4315839f17c20a4499b4be194ce059c9ee81bd065e235c31381b317a2237c9f28a9b17c22b5c31486cb0dbe2f949f3c76f15b12f865338167037a4f9454d899303664f74197932915aa2f4446f83950c42))))) (q (q (q (ReplayFast.packedGroup 6 0x211c4a988e10ffe1e4c0ab86f90ac61cd436e8a60863f15a41828afa863b1864315838d0f3a126c17ec6810caa4c8c21b4199834a06fc02d81bd13e6070c49181a1017a28840cf80b701d6292c1ab81c1130623cc0c7839b03660e7c01a803f140a0bf454f87a7060a211c4a988e125ca0c7c32a819906760fb20ccc1bf073e0e343c986ff033106960df805b037a27cc0758a4b06ae07044c181b3072a18840d241a181d606fc02d8a4b037a27cc1ab81c1130606cc1ca86210342069639d831d0f0e1b2c46b83ed0f4632d454f8569060a4ea20d0c0eb037e016c52581bd13e605c40e089830386248c0c781a1006a00fc01b8a050f7620640d2832d065628440e68a330cee2fcc0e983a3195906960e081bf00b6260c07581c31246068401f8a0505fa2a7c18287a7149606f44f9803506ae23cc0c7839b03660e7c1c28953101e4b9418f8655034a0cee3a482f98f82088a0d2c18f037e016c52581bd13e60d5c0e08983073606cc1c683ed24e6179c0d292a102320be218fc1c1037e016c4c18a0505fa2a7c1828569072a18843c386cb0e590bf60e081bf00b6260c31393990c51068607580ef037e016c52581bd13e60d5c0e18923031e189c1cd81b301e202640d082fd153e1cd407987e9249628cc629832b07090bf60df81c300b6248c07781bd13e607044c1839b071a1f2c08c811d05f30bd451f41a1837e070c02d892301de03c43f088e10132292c0de89f306ae07044c186f903422a7c3e5811d023e066c51f8a630f261c5c1f641a181d606fc02d8a4b037a27cc1ab88f3031e06cc07981a1070a0cb41958a11146619dc34181890e1218e20d0c1bf00b6292c479818f037a1ea43d18c5315aa0fb432a87490cf218e2079c1c1037e016c4c182f905fa28fc519870f031103ae07781bf00b6292c0de89f302e20d5c0e1892307ee03cc2fe85bb0b6e296453080eb27ca0fb43af81a1067603c43f0831f11c22db219dc1c1037e260c0e18923008200dc52a931d065f0ef46c7431f81d606fc02d8a4b07ee0cc43d281bd13e60d5c0e08983031e1984313839b03661f8c04c932d070a1db418286cb0e6a2a7a0d0d3e50ebe06f40df80f301d6016c1fb85b714c216ec52c89f30386248c0c786270c3218ac31080b7032e02fc67d8a5f093a126c492845b0a2d066697f8a3e81e70fdc07980eb8e7618641c681bd037e0fdc02d80eb149503ce0df805b14960cc43d280ef037a27cc1ab81c11306063c3308627073606cc3b888d311ba237c4708bd105f20c1417e8a3f153e28cc38783ed0bce1e4c3e486f90ac64d0c39a40ef837e016c52581bd13e60d5c0e089830386248c479818f0cc2189c0d9860d0c0a12bc25a8a5915aa19fc338867b07ee284c077877111be2f4417c8305147e1c2c54f40ef8c3206f40df838d0e7603ae39f879d07d9016e0c78661038606f402d899302ce24c40cc81a101de0dec18f83550fca2a7c2b480f307ee2f943e688d911b6237c3ff87c7065e2f840ab818309521f7c075432f80b6059c0de81c31262264c0cc81a101de0d54545835306be2a82079c05b1326059c0cc81a101de06f40df835907da0d5454583531542070c498832f031e19841ad8ad501e629f434181bd11ee18641c6833a81e712d4044824b104e0264079835f806a00fc6a08a7886b706f447b8619071a19e419dc79d16121e7a0d0c1c3037a016c0b38931031e06fc3d487a515aa2b6433d867d158a02d40458c4c8333070c0de805b02ce24c40c78619037e0e34144829114fa2b54339867d03321e743cf819d8d861d8a0ccc1c3037a016c0b3893105222b540c781bf051229f433f8ac5011619f41fb875f0c162ecc65440ef837a016c0b3832f132606cc0df83950c4203bc2ff86030aba158c2b48acf15962a7c38688eb07da2f4440e873b264a1b743c340ef837a016c0b38993031e19840df80ef05f20c1417e8aa1153e2a6c38783ed03120fdc5f293250f9a234c47081990bc22b3c388939c83331e4c37c939c8313063c31383950c421fa436f92730f0d03be0e181bd00b6059c498832f132606cc3d992f3070a21d43498a67033203bc0d0805b02ce06f4560818f0cc218ac1cf81890d5e1ae456a41898bfa02dc0de805b02ce23dc0e18931031e198430c81bf0c560e342428ac90936127420c865707ca2b3c2f083ed0f3a1e7c36187630d022b14045845081df06cc02d832f25e606645e888df0f661f1c0e181bd02ce24c40c786610c3206fc1c6818901de17f4044808b14fa296434383f70ee21cec3724199838606f402d816712620cbc0c78661037e12bc25a8a5915aa19fc53e80890c4906263d988510f8e0624077405b8382271419d8a9f0ad21e9c56b8185038625540de8ab503662fa45f38291096a016c0ce819906be0d6c3e58b4f0c1228ea19dc62707361ce419d8ad716a606140e18955038227140de8ab5031e19840d981bf2496235c1f687a317d22f9c148805b17a2180c2b188df17c61dcc36e8bea95af07044e2830505fa2a7c5c1929d0dc62b5a94ec1c1138a0c1454f82f91476189c34f4da58d8e18e26a5c62707361ce25a9c6cb038227145a9810917052d4e1cd83950599136e3b984af09b5226e14884b516a5222e33d873c8ed712d444d8c0086670ccc4bd818f24961b2c33081bd037e235c1f6888b037a) (ReplayFast.packedGroup 6 0x6644f58283034229f2141c08d0495066633081bd037e19ec0cc89f4834b06f40df88ed072a18842d885af0b5a27e44f589ef0cea1a0436b8786833306fc0e181bd1802244a0c4c1bd037e03c41f680eb00b603a40b781c102ea25cc2b488ed0f4e063c30c838d0312066453e832d034616c42d789f913d61a043ce41a391be19840de81b3037e183c3b880ef13f106660df81c3037a244c0d981990c1e12bc25a89eb0cfe27d20ccc1bd037e068a0c4c0eb00b603a40b781bd038206fc0ba8973060a070c48987a7031e06cc0cc8a7d0312068e2d885af13f21a1c4f54189837e06f402d80e902ea06cc07587a702de070c48981c112e60c140cc8a7d01e20fb4476818f0c320e340c489f9034319dc3418de70f390666196828917a10626075805b01d205bc0de81c1037e05d44b983050ad2070c48987a7031e19840d983310ee22f4446e829105121f244fa8a7d095e19fc4f540f181d6016c074816f037a07040df817512e60c142b481c312261e9c0c7866103661d0c2ed835901e227e42d883310ee2237446f87c917a212bc25a828913d627d433f8a7c81e303a41ac805b01d605bc0de81c1037e05d44b983050386244c3d3818f0cc206cc07885af13d619ec34389f514fa0cb444d40f1831e016c074816f02ea03bc1ac85db0e8603ac0de81c1037e25cc2b487a7036620b4470935281df06fc0e181bd122612bc25a89eb0cf627d2074c0eb0f4e016c0c78661038606f40d981bf12f615a407886cb249603a40b485b31256235c1f685db01de010425981a503321f241c0828911ba1dcc53e867d034503be02d81bd037e063c078924b01d205a446b83ed0bb6070c49585b30d9603ac4bd85690f4e06cc07784af0f92230c0c440ef80b603a40b481bd037e063c078863b249623d446b83ed0bb616cc075897b0ad21e9c55680ef033219c40848a8f021618e436d8ab0833306f40e1892b03662adc99884b5034103be0de8aad1556189c3158035082e0ef439440e9831e03c4925805b12f6070c0de81bf1236279c0b980ef008200dc52180e90b5e16b42c18a45263a0cbc52440e980b606f40df89e70386246c4bd818f01e2492c46b83ed06c6177436580eb060a15a43d381b301d2066446188c50f922f4425784b5148a293433f867b142506662b481898df634e2074c1bf0386246c02d897b01de00fc50081bd13ce063c078924b11ae0fb41b185dd01d615a43d3866103660a44144828301d229345058a17105a1f2433e88e311ba068c19a828c81df06f40df818f01e2492c46b83ed00b6279c2ee81c312361b2c075897b060a15a43d38661036606241718a4d01de0e041448a0b0cfe19f452284db034503be0df81b312f6070c48d81bd13ce17741718a4d06c603bc257819911162912171c291096a03ba0c4c1bf031e03c4925805b0b6216bc2c08583034629146db868714b503c60df805b031205a44bd82e30b5e16b452482f9031e016c17185b1034606240b481bf0386246c5f48a4d096a0a4447780eb12f60c142b48661037a03c405b8197017e055c5238801063a1a4c1f686950d5d0be60df82f9148903c60e181bf123612d414880f1013222ac60042f9838606fc48d86270c5600d402092cb14850b8e0e181bf00b606240b4891b17d229342ee80eb12f615a43d3818f0cc206cc3b5428d837e016c0b481c3123605cc075897b060a0e6c1cf8035006e08846a087bb03de28ec41b811d055a0b8a077c0ef0c1e1fac0784199838606fc48d8661036618142578a450cfe19ec50981a317a2237c3b8418980b625ec0c78627038606f40df86211256279c0c483ed05fa0be425784b5155a2adc33f867b14fa1d7c0448ca9021611ac28f8ab0831306f40c48a73038624ac02d818f0c320e340cc84af096a2ab455b879f0f3a19c433d819c833325ec0de81c3125600fc14681bf13ce19845f088ad18022fa455b41898c560e7c0c4805b037a06fc4f385b3038624ac075897b060a1e9c0c78661036606641f682f905fa12bc25a84a9155a2adc557867f0cf61f0c53e81a3150e0cdc3b88361277d0bf602d81bd037e0fb417c85db13ce16cc075897b0ad21e9c0c7866103660e5431087c911ba1f340d187870caa1d943638c2085f30e54310873b0f0e1cf20d2c041096606865f0860e8333016c0de81bf13ce16cc075897b0ad21e9c0c78199037a23d40df89e7038624ac315839f03421ae455b41a18c320e6c0d9839f071a12d43078be10f3e1e7401a86550d860be20ccc1bd11ea016c0c78619071a161c2c285d90bae2abc559879f0f3a2944389865505fa1d8a0c4c6b9266103ae02d80eb02d206f40b78ab90382262c0c4810b15621b8c55d418980b603ac0b781bd02d2352c55c40eb80b6189c1cd80eb06661ce2079c54b07d503ae0de81bf149e05d44fb405b80b603ac0df8a4b0386248c1488be915a903be0cb819f0fce055a075c1bd037e016c4f981c11306070c4918a4b11e6063c1cd839f01d6068405b8197017e297c18e80f306fe0cb41958a111466062454f856901de055c01a803f25aa2812077c18f037e016c0758a4b01e60cb4508867d15aa03bc33088010d261aca079c1bd037e063c02d88f301d6068405b89f30386248c05f8a5f063a0fb43d181a5033e065c52583570382260c313839b0366066418f8a9f01e6)) (q (ReplayFast.packedGroup 6 0x15fc21d89d0948f00c44408ce490af4e5442b40a9a5f602a42e38b5a82b7056c0af857b00c9291605580af0ba24bea2a7c2b725f2189c2a74a439036499c9ab4a3f90364a0c51ed385077128ae5158f8a947715141f54a37840a387222bc07d08ae0b042438434945719447f04a21888630ca50bc64d1fc9284e2468456940b02ac6f480b2940309fc11f49f98e563e224fbc3130e712076231881d27c127d60df81c3015524ae0c0817c868f0d1c1a2892b07260d1c1a28101015527ce2b5851e93cf00c43dd49e1886a17ac2d1495d8b12257240ec5eb103a275e30e849c939b0d1419e8a5a938b33941fa8d2293631da43a2489183a219bc44888148cef19dc2828fde934f15fc2718993999e30224c5d3730559132e24c84ca92df0fd498e442190e20f6421049539f7a13e47da4931847a24c497e846d016524c611e92fd125702cc26180aa8ce30d9415b445788ae19c2477c07d09c614dc21b846111dd182627d860891bf0d9446f4923870e0e4c1c882f515e523d631888f49237101c1f548f78c3a098c68148f38ea623ca347c68f01660d0c66948f58a6a34bc27648f386861e1a477c07d0eb310e4927875891db2bb415648eb85ce2d7c0ff48df86ce080246bc8d7056d237630886130a3d236e30e86230a3d235e17488ad842a07fa449c85d0771208e5be8a8d023e269a3f1c5ef03551cf639e8a99023a26c23b5c30b02bd1cf60948123131119de396876b0fc60ebc318873d0cee208c4628f9d1126235c082854506c613b469788ac91af3f7c7b292e91fc1224e41b882f10360eec1dc843b07de0fa43f08fde8fcb3f843248fdc8cef150c1f583ef0cee23141dc80d510ba080c41c87e48cef18c47bd8f6d0d5e0af442e88591072224c15586770da5234e14c8100918b0b0c15c8fa2915b170428f48239efa19247bc476b8ed63ddc39e888b0586208c156831b1765208e1618837105e1fc440d8811022a0ee40e78fb702a20fbc101936d104519ce03d86729137073c5b7881691173e5c3258fa090a30dd43ce4829830202ca413d3db02bd203e4078fb690470fd470e481d8bd602c425e849c901f192c3278fee8fc71cb43d187e31f9d1fa6120831b14b51f9e94a88390ee51f8e3f18fde8f8f4de4221885d0f8e37923f1c3af0c8e3ddc16187e310ba4a5441c81cf04061f960ff8ca51f391f8e16183bb077210ec1f783eb07d214843f0887b09a51f86408888f039e074436a820304821d9c0fe87cd8f861a3a3e5c2bb0ee51f1e41c876c8f6736bc36a47a38ee23eda3c8c58b08451e3640c877d906e1dce3b681ce8ee3192c7ee476d84064ee4155476b9f7a192c7f647518c5e21ec44288110e9320e46df47438ed235ea1edc88510ba134c1ed83b88e7f00bc387473d875e191a39ac53b07d51cb63948f8a8e5719347e947298c9a3f72391cf8b0c9a3de238ac5c10b9210da389c70f110a227a387c0770f7d1c362c58d8c8e17162c60447098a0a3352026c15100991bfe31988948df709045f746e78b3a0d6c3c884388dcb170416046e390ba1aba36fc3ef01e51b6e2c5807724d91abe9e383b88d2709046d582a88d0f07cc15546818576273228ec8811a69146e28e861b0a3519fe16a82a88cfb0c6c135823e8cf32f0c11e467785aa1c8c38e4675855e1d1c16a878d0e4119ce12c82668ce3118416046298b46016a306c2bb0c170c842c692848c1314147ea45ff8afe17fa302c4350c07304421c45ff887610da2f3c1172622060412080b28bbb220426a409b8cb2026a2edc211193116fe12a8b848b631ea43b545ad83721b9a2d4c07515b90a362e4828c8b4f06e44f0458580fa2c8a2c1c4a5254915761088cbe8a4719546b744db8c8a343225ac3a7182d02c603d80b089530d9c5ec42d1874e0b42251c3ff158d121651b82008827197c9eb41a5896e06921fbc45b1ae90fb6320877c870b09dc0fe40fda53203f21c0caa704010dfe1388de286fb19049a54059894601621bdc65917f903ae2b480ea843f195c949421d843e0e6410e4379810228aa1b1c10510450d8603e8dc686bf1974582435b8cb61c521abc07f13ad0d5603f896e86a716fc3e6433b8cbe33aa078c63f01e10cde0408a3c866b18fc6ab41b186ee06c2199c5790c510c6618c841286630e9c615432f8b9e148a196c65f17f50cae2bd93d0863f19149ea431d87564ada17ec1ff0402083c1068c4285f30c540af42e3897a03fa146c5170c4611da144c34d0507172c3c442678cba2bf20d9c2b9039d069630e862309720f3c1e686410a31068e2d486110b4d06861778200833b159439541998b8a1e1a0c7c5750e7106261a187510f0d03c600c826703d103be7db8fdd08fa3f12075c3050e5503a605b849c80b718640de81bf071a063c07883ed00b61e743cf86550339016e0de81bf01e20fb402d80e902ea05bc0c780ef01d6161c0e1891311da235c32a87490d0218e44f5868314fa02d40468a5b192103be39d88d681d706f40df80f107da03ac02d80e902de07040ba89730ad2070c48987a7031e198430c81b3071a06241bc81a501de27e43b888dd0f9212bc25a84a913d627d44f68671167e1e72077c18f01d61e9c02d80e902de05d40de81c1037e25cc2b4818906f203c41f681a5034620a41be81c3122623b4330861903660e34077888d0d26) (q (ReplayFast.packedGroup 6 0x4c9e3ec8818a60f0ae440c869324fa06ca97fcadd22014ba607492cb8c9647d2210d31d0f7e10827f7c07126c51a4e317800b103220dc34981d097b313ec5ec88929aeb19841d78d2b8d96191a672c4f907bd22de0168033006232d2074c8b700e601bc07492ca916f33945be88b725e9339667292e9020a34ac016803300623fba695cd2b0c8618fc67280e90f7e2174785916d25fe45c2695cce5116e4222672cce5005a00cc01892e9020a32d2672c003251634ac6ba92e919ca190c69581050c5e415c0c18c171fbe2b74329911e99cb4ba408288b719ca00c48004ce580064a2c45b8d2b19ca18ec8638d758a0a35d2672c3af116e339432352ff889a4eb260bc19700161ee426f8809063605ec11f857f182d30067e78add18014be69098643216d4aee95d8096a5ab45b431d9170997f18ec7a148b7a52622dc0828cbf260e00b40198cb4a5530ae455748b7916e4c9c97c92ff116e4c9c03792a925aa1eec40c913b1bc618f48b152f9805a00cc8708add1f354aa699392ff25524be2994c247265d4c9e45b9307005a00cc992cfcf15ba443a983d2ff00de0ae43dd8aaea5ff03a445b8cbf1e66041476952f9a27a190431e917122da0b0c97c52fd8bf206b297cc06f25e7091c92b52e9916e297a972d2130c824672954c8b701d24aa47994cbf997e4a4a96ac505176d021e2828117010e0eea965cebf15ba194c77c52b78d960ebc0e28646a553484c45b863b241e01bc0c1844d048e4eda65fccbf057201bc952c9e7155d32fe08c80e91e160ae465f8aae916f22dc94952a1a27a4a763229088a527192c8b75273858645e2938c4fb07be1efc1ed51a59f462b748744bb780de0b0c5db4fefa0122b747ad4dd59baa3e727f2c44d00de4d8a6f4c06f0f7d379e7778add1d69378e12393109bab2b748714d2b8c9603a47a043e1a51620ba1efc3e107be34aa6e8c2bd1b8f060c5184daf83160d041a5823c9b071134037931c9aeb0af493a4bd1805a00cc7bb8add20e92b5e7588add1db522de5e888b715ae2b16562863f0c8a469256bcbd101d233943258f41246213e40378d75005a2b5a6bac62f001635be9b187bf1aaf10ec442938d086d352e829863f2001350608c8106916f03a432588b71e8134e67bb8d0d8c8a3eb245bcce5116e2b1c32292f496db2db486348b78c961134037923109f222dc1f0936299d701b43df4ce58c864bd2670c23b03ae07f2669d2710559333e15d878c997f192c3298b4f1e8201bc4f38cb5a0222b747b24ad995b23f6a1eec3dd09a5329627e927497a3192c0058bd10c820ae45c287510fe248c427e8c99822e1354269816d07c22aaa5e8c65300162e146298b4f17a23eb24b8c97117f5314e27d862f17b21d44627c85d0bff36342ff83ba989b01b498e4c4389f60f6a064d29b019130ae0bf880b106d30860b587be91db14144764c178872304613584790fbd3006329910e8d034dcc3404bf3847611861d2846125fa30025f3c62f00162fa4039819708f21edc92b8439100e09042bf823d063605fa074c0e917e62f9c317825508c2002c64e92fd04760e9460087c38c5e002c12a823b08c2327497e8bed05320e940038add01ea035c21c859d064e0e444e6822103c9148e31793e1148209745d98a150bd61f0c23085230b4530065f6829904aa001c005827f140a16fc62789cd05992ff621d937c91db0af4476468f800e002c23193e104ba2ecc50a87c30d1d2fee15d8aae81d303a452f4bf38c862f9e5f392f497d301cc317800b17d12fbe318872f0e312f9e5f38add17d7194c325911c97d3495c37d87de97cf0f543d186530c9644748b78be5969e2eea5f1c2b924ad2abe40c8837155d2f8633e82ae96b70ae45674461800e002c2308b5b0b8e02ca5ecc62f0e934a543a44add80162b725e8cd7d15aa43ba5a7c02d14a51a968d4863b234903a63178b4f0c8a11745fc8b5b0bd6133400381a507aa03a43524bbb85721e325c2c837103218bc6df4b8384020c240fe4b7d8c8a2b1a5a7cb4f158d2dbe954883096db19148d44b5f8c822b1a066c47901992d4e0168512969f2cfc56bc00b0ca6192c56b8fdc967f00b427d851307b52c8e3259230960b0bbc0524afd85b6447a57dc8851b192bb61748200819b4a6c3fa80cd1ace04ca56ec35715a92b666e78ad522352b5e88e8dd315ab18bc540c279150229b2567d29510722aba565c27903412b260fe82010612088a528d3b522c91a9652886410d4a2b1e32591a68d4b1e8c352862f16b615fc3258e9f07ea3752352c62f0d49294697a864b0c5e29449184ac5a12e18f48614ac1875e19843234abb89f2374255cc06300c20fbc1018bba956b049493d4ab390fa49ec3fa817102652ac617781fe955f002c3178dbc815302bc056834b01512ab633b8faa95571efc52ccde1110a135252ac62f14aa1a9607a800700162d6c52c86a4954f162c03b844310ae3612550c1151b06093254fc3f514452a6e27d83b8953300c42948712951f162c03b85dc9517162c03b84fd0bb90be617c8064950f184430e849494f30b0c282811514e733841dd415b82b60182533c3f51d25298e324921494bf192c9084a598b8e02b252ac45d08c6191a528c4fd16b615fc26a887b251620442f3c00700160b0c2f34a4f86e606b2526d2f52145292e21c84351493) (ReplayFast.packedGroup 6 0x4efc6a08be917dd515e0de81a904ee12125f7d415075e18bc0058fdf1992515c3f28605090a00d42a18277191a4c545ba8beea8d32734a33cd69059151962a184e8a8af5054318862f0016332470e8605091a121c9ca87e51663150c9c68b3109d120a621d882897d301cc01487bb05724c1c5f3925717d21a4c120847905be515c03980290f7220240cb862f001608f411d831b04d605fc3ef841b27e94fe60ff81fd05aa4fe2a2bc8830a86442a9dfd457277d517e1239255264e0742a2bd45700ee03a401487bb28ca2eeca2f5465a8ae00a4289887108864c6c24093c0a8c70c6c26f546181d243f456e8fb8a8bf43fc31d90fca8bb01cc014945b8f762eeaa2bc0e92372515c9df5459a39e18ec8e95457857200a45f3545580ee2882a29c49309160b022a4c5490926220a46bc2710c62235c9c683230ef20b042ca9332a8a312048e4544f8c9a484298ac883250e18c498a544d903206ca98ac48d2629512e22193f4a8930fbc5ea45f58bea037aa23c5e71df12e1651f8b84a88b0c6c5d98eda985730ac157441d90364a0c20e5443947e2eea42bc8570775510615e9438a87f193491449938b16264aa1ec58b00ee50ee3df8993910a21c444f8521132531f62c58c7d1b1950e608a8121055550de3df93dea86b09aca19c4810fbd50c613888d6a85f0aec567542d858649d23bbc3230eed50ae8538c53229d50a60378ebaa84f42bca12c64d20e150060749400a84703a47d98add21f15086123941ca81350247cc48d784ee235aa0fc075271d507603792baa837008c70852bb889a060c95d83ba89a3221442e9363077210ec1f7843707d615fc2685419889a01b49b15417a82e45ba33ec62f001600a403981970f724d8c404843b086e10d42bf847902fe19f43ef54178c9a438aa0ac62f2827002c9f2541188864cd299cc17f063632726abcd5726c5284e22193388c0718bc0058d290c063e0222bca130b36165422b540f982a3044242540d8cee3ad2a05c64d20d5502656e9407a1be19348ac540580523072a01c64d229950068a6864d21b94ffe0748029005e3e5c56e90dca7fb05fc09482aea7f720240bf53f984d60e5a99cc79117aa219c1f79338a7ef193486253f580ea4eba9f9d10327e319348fa4a138872284c21b53efa55a43ea96dc19725b54fb63268f40a7d74f8c39653e981d243ea9f3c0e923a54f9619b8602a7c7123c19b8c14a7bf221442e8a3c947f13ec51f53c7a78e43129eec0e921454f6e005881b250617fa9ebc0290a254f5668c86031ef14f460b984d697c30b6c017862f001601cc0cb87bb0f6a20dc5f08396a78f193483a53c181d247429dad3b523a14efe07490fb276f2b747db53b59fba374c2478c14a72b18bc0059394a75b1c741b8c37116e94ea629c83eaa73b091c59e5399899a35029cac715261d4e3629c891aa70b18bc00587151a5e145a301cd15091e180a932c0770b1649923c8c0770f214df680d810522754d4e810810522c54d2e42c92810e194d2627e84d4a5d314149b152c188864b02961cde3264e4952292c07708fe2d4c29252a586d206b20d8c6310c5e06c2074c0e9252532d68b08105203d326684a81051ff51f8e318862f26dd03a607486450fc64bd2074c0e9158d300643a888c96bf1eec5fd47e396be2fec64c87e3169e32d40828c0099332d7c27e82bb00162e143a887f1193132d63298cb48d4b1a9493ec6410c7a48aa154d27d05511f8e5af82bb25d201dc95241b18fc64b0c0d8876496872d0c35b4b5f81d2192c5af9230a6774cec31f864323fd4cee856863b2161352e99d863f1a960414907533b9a96041485b497192e218fc31d90c6a65b42a40828ffca0074be45ecc10517a340045b9c64320ad2bf6855864323ed2a7e9a18105116f414c31d9056909f410c08291e8884306dc0dc811087e7446c31d911e87bb05fc2bf84e881d72dcc52240e981d20f74210884f0c7e18ec1f990b7218e041428280eb20010fce427863b01d20f7421083f305724d0c08288b720ae01dc3dd930715fa1a4a427c0e907ba108442789710a0a03ac907810520a52a2e85c8105200503ae03b82bd00621c3c4f38003116a20dc94586d50da60aac1568117022a0b7c19080eb26760d4a4b8d34b2185213e07483dd084225c41f9c50505722fec5ad87f11036499c45a8117022a2a7c1dc83bb0daa1b4c0db83f30f4a0c1454581570ffa1ffc996884f06a611ec5924a8b80ee279a4b8c2b92686041445b80770f764c1c349911b05b6414a2d7c50512e105ae08b816b055903a621080e9000e4cc42eb8505057a2d6c5fd885d0fe22a7c1dc811507de0544745806324ea2d3c79580f51f890f769a48bd907ba18fc2d78bd115150f765ec863b0c7e4d2427d800b07ba431a5ecd34926a62f629b6d2830f194d4e27d83df1515370656e8f7697b34d2427d842100164d2c86183dd9b821d441ee8bd8a697190c9154dc180162d6c5c28dc10f754d2621080e9266216bc2ebd1f30c7e42aa2d7c2bd09f6002c5ad875117b22e1442e88b510de363426983f10fe20eec36985d70b5e169c08a5343a41e18ec9095337a20a2b747e35331a3e618ec8fb52c180ee162c960932589f20c0a210d2e900ee110c2d48421006200cc9988cb5020a4c92998c4fb07bd4cbe2268a7394e649d2995c1831459)))) (q (q (ReplayFast.packedGroup 6 0x4dc2043c087005e29e4121815505b625c46f8883700ee1eea0aac63f14f245b2096c2db24bd021e0178a790c8618fc1218be705b6021c99d9415025a3f9a043c505057a37c44188837105e1fd43f8881b0f76223c08b811508420eec1dc80870daa16f40aa83ef09561e9422883eb10e61484426819b02652f9e53c86430c7e45e48ab8505282a19f47cf4b9f867a0b3253ccb9f019a110c6a093f514f201dc22186432566150c5f3864924612f9e8988add1fe529e653c8b9f019a280ca2a4a79973e033422193f50c864694a2a8a7915ba3e725cfcb9f17c300bca2a4b9f83de2dec5f093f303de4faa096c62f00e6065c33e87b9182e1fe4085812c96f707bca0b48558a0a37c442a9378955b065c26f46e385b64dd2090c2ad106e20e43f887bb0dc6045426e811b02422a5c30f8b7a954719248624a799406438a52ac64922dd280e282937910ba1fcc50145d78a0a0af49bb937888c318bc0059363077210ec1f7843707bb138c1f540cd81d203341ee864308c218fc89390fd220a1414a0a867d1f1911861ee80cd1a8211842eb93f311df505439645d78c8603a487f8f8521f2437428287c3057a4cbc779446187ba190c066862f001600a423090df221201cc0cb82bd0a0a1edc9978de1100e4ce477a44618c86447c282867c87bb03346a0824301d218c4317800b20de41c467f9415182a3dac23c848d090e00a433e8073032e1f7c9ca87b70f6a305c13588070fea042c11f812f063614841ee40cd819a23bc52a863f08c24cdc31f85bfa82a3f6a230c5bf0a0a19f412185d6819b23bc52a80cd14f2375415e850515ba3f1456e86430c5e4cbc2304aa18c5e002c6704461801633242308ebe94f3190c56e8fde819b00a42df850500e6065c9eb87b510ba0332230c48504aa118464e45bf8052190c3178073032e1ed49fc81db041a075c01480730f7220240cb80b7001608f411d831b04d605fc0bc87df0afe06040c184790b7e10e47974a5591de090c6e082430c5e002c8558d13281d23be074800b0fc2190c4779145229e35642828ad50cfa3e5a477c8ef134f01cc4d348ef8fc2190c07493e7057a23bc01489a6940720e4a2049a781d24eda477c5050f721efc3f7885d022a0ee40a8815307de2a8c73e47e184864f72066c3b907de0fac1f4852101991cae161850514e51a3e36594150cee3af2301d4150e55090e0e282430d1e1f844778603005e0b0c2828a55176e01dc55094151e12280c4d38e5e94071b2c0e283af000e03d4501843b16560974323460391de1a3c121860300ee0b0c2828a55004629e4539c44514e529e60e280071bce2a8456e8e4701ea280c21d8443165609748724a038a0a0b0c0038a791bca05445014aa18d96503252ac505176e141416180070f761efc001936310322174945843b049a0ee408a85e704060fbc0a8815314a9180e47787e104861b2c0e2822d0d1e002c1618505154250543018bb728192a867cc90df1ab62b52301c1190c5e002ca0a86031966515c302848d090e4e5454b8125024e046c5bd8b9f027a26ba477c68f048600a49eb807310ba23bc001928b0f76206400382c30a0a2edc126936307720454101820508760fbc0a885e714ab019c6ff48ef805201cc001928b0f7620643da93d710ba065c3f0868f0486001c1618505049a0ee408a820307de05440a993f900ce391a3f0c68f04861b2c0e280e9058614144778bb70fc23c1c03980771f2e451456e8a5521ba39744d3c20502a62a82477c68f27fd1f8628280e9176e4d8c3dd80031e0e10ec40c928b0bcd1a4e94a88390f951a0601786808d1f090c36581c527320ebc34786930fc207bc0178b5f00de01dc3268aad134e4fca3f0c2430d1e2fec3f882bb0d960714477822d0fc216bc28283ef022e0fac0b68ac189c613745d049a78d9607141168bfb0fe20aeca0a867718ca16bc2828c1507de045c246848707d605b49ca84e317411f865fd87f1285e21745af92b70b5e14141f783bb0fc20fa2477c2430d261a3c36581c527320ebc4d3939904861a4c3478bfb0d962b0488781c5075e2b744778fc3088a290a560d4151f9d27e6a0a89f88fc310ec15d8505022a045ca1c8121105e307c40887e1011e511a347cac104864ab43498bfb0fe250bc42e82bb01d251842829275077610ec347942300ee2d7ca1c882f1022179c790468f81d21a3c3d18add1de52b0612186cb038a2b02556c8ef282a47b24d3c06f00ee23bca0a92fe91df2ab475e4693805201cc5af4493800e03d468d849303f2019403084070ed5124e07a800b24ba037424981ac8487090c477802f0d26269c96a8f9d282a51548aa49a791de07bc12194008d2723bc0f7824328021a4c96a48ef848603a496a8dd522921a4ea25915500e600a43178be70cfa043c60b4243848623bc349807300ee269ca0a93f0934f3f14074864d27691a4e16d802f0f760ae434948ef81d2212e32691d085b303a4318862f0016366c8eb8f2123aa0d6c2ce88ef087613a427983ba8487090c1f982431a824efc5f48add05af3f6c31d8fde84874efca3589a7048509162218a428487440c03b84431866008c5218d3b1a7e0ae440c86930366074416c82d70486091442549a7a8d635049df8be9260e2b7440d92670c623f149bc89a70fca13cca32546b9a824efc5f494150e5a) (q (ReplayFast.packedGroup 6 0x49d498886d3030a0c0401d82870ad2055c31287fc89a316bc27d803d14261ffca0a84d11f3a00ac87147ff807a455206dc43f02aa036c0d042458c62152c0aa82ef04891f862eb824d252a0482347d0470c9a4032268c62f00161efc268467d8c92409a2ebc5d70cfa00f431f916c8cfb00f484445d7888200f42d784fb14264afc8aa9415091a45bca0b864922e605549e981a08b5f00f40438cb4888300f40438d27196910862a1902687bb10ec19d424598f21c82105c47918f903362a183ea807b0f74282803d0572091433080cd00ee021c2d78acf17f60fbc438885d116a1fc46af83e907761b543698115022e11e42208569060a055c0c28b2504161ff21eec087048a198401e82b90bad00f6318800f0c5e09143e08661019a021c1ee8505057a00f453984131d9204147714413800e002c5d9825d084109161d78413038a34ac12284130572021c2ebcacf02422a7a122c413019a01dc12292a88827033404383dd0a0a0af45398413007a2a2c2558f35020a3b52255c62f000e002c12a8c9d08430c6c15688370fe2206c08b88290775104e15e850500ee110c2eb937910ae21740b78bd687bb25c406680871426400a0cdc2b7030f0b9c456416b8a0a0af41568837105e1fc440d8d5f111e49d408a811707720eec36981870ace12ac1ee40cd83360334209803d947e22cc09088390fe613ec04382bd274a1b4c0b5860b1556045408b82ad060a15a40b783531b1a236443d87ff24c200f40ab441382422d6c4b8419b819a104c04383af0cfa1b2c28282bd1a960714a178bfb0b5e08b442e88b50fe20fbc0cd83bb0da6108493a8115022e0fac9c28107095616f422887a70ad21a3c0a08873152e067c426467d819a021c54f4413810e213a1eec30502ae114443a880085b319f40d042438c9241620aac2ef0a960f74079415186360aba066c62f000e0ebc0668155282a090c3658505057a4cbc6ba82d9270a1f8477c837f1e663afc090841300421fcc704811502a2176a3f0c00b04aa2fcc64e42d9857a1414043862f001604140cd885d107237c415682d5063608f464e81d703fe3b2a121c155282a03340438243038a190c5ec810725f2447c7ef92310242144c01086491d422c1491b424382aa5054066866100160ebc121810705b2314c09090c50c9241d47bb8513004218bc00586471a26432471f87e109090b66121810702aa50540668fcf221e01cc16c80210cc20ebc46b88ef8c92484246bc647242a36ec74981a10fc309dc60a8487091a18c4177854b11ae1e74390467d85de152c079848d27a60f760ff832b0299090e0aa9415010e04141218bd105722abc40d819b09e63d940108ced1c5e3054246848707ba180e82c864920a90f763188b30848703340aa8105282a021c5e882b9155e1eec0398bef1eb1066e1dd83b908760fbc1ee833a82ab0334043862f0016055428282bd265e066c821810523d2048441c8df1055a0b5418d823d193a075c0ff8ef4833735d40aac08702aa066a066c1ef019a090c30194150cfa1f8442ac02b0e591f861d794150c86146c3968413857a1414317800b00e6144c3dd87b926c622d441b87ef08761b541568117067610d4331831b02ce17ac61f8413159919f61218603282a190c0e280cd0cfa00ac7ef467da82a4be409085131fbd180e12181c5019a198431783af15fa141415e932f0c0600ac012867d02421f0e41c81f71be119f6003800b1e523f0c744825513f603d449885d117d9180e12181c515fa141415e80cd23d205ac55544618056144a121c0cd048600ac230800b0c06314c9fb4461819a19841d78d2b0335090e33083af1a56090c06681ef00160b6403993f718a627e216cc7bb0f7e048495492f88487033408380870486141415e82d902d64cb42d783ef0ca203cc8f7416b947e048441b87f302d50b660438b5f286e4cb2121c0cd0337002c8f48b8515f9048627d93de819b07bc04380cd0a0a05544778073005604820aac10520850486001926108c10336082808716e60334015810503de0482066c10503de03340398121a7e650547b240cd820a1eec9549000810f033409086430c7e021c07481552296453c03b850508864ffc9b14155824218fc04380e9239e033422180770242021c0aa819b14064ba20cdc64301d243fc56e8aa11f7a50d48f04155819a0484321808701d20b6c42a91d2819b021c9cc80e9238a033401780e9010e0554090863f2296190c8a785051fca4514783867d0f863e5a0aac1210c7e021c07491cf019a0b6c043811901d2041c0aa8505057a37c49978837105e206c44786d50ed2194416c91b882ab0484321808727cd04863f0808782aa033404382430c5e002c090906b1a022b742428f6d04d650cc846412182aa03340cd80871a82090c03b8a790d96141415e822d14e62b040148ad70cee2b7483b944502412b060aa80cd00ee35043878de110ba0ee41f78ac107d529e60cd824312e1066e6a08155019a110c121808727ea01dc9598543154641f456e8f7c82ab090c9fb8087810e033453c86430c7e05548938add15423f9ca1a923c82ab29e404380cd0832055415e85050c7e18bc005807714e62b64003800b016e00a40cb87b91bc21fbc404817f022a0c6c0a88153047a32741278efb0bb6382a0aac63f21ca2b745508f9f177a) (ReplayFast.packedGroup 6 0x141488a40d59b82189406a80db05723b7c94a88391b7a06cc15682ab0cba0c840f991189dbf2b5c8f7865122012b5e42e887115ad36f60059295107236f2312c0db0572002c50984fb0242182c94a88391b7e19743128ed58c9a482206acdc1020e00ec007854b01e6175c1f78b0923d2036c15c84fb0242035430588390d0e44326e0c1071b823b2e0aa8a6394c6484272ece0b10ba12aa706d3b30771382e94a88391c151fa63f482ac937348844dc92249c170ab43f481d09bff19248b44de7a42219348874de59f9e378615c8d4514da375610182d5113537463268e629b83510c06d4da58c923e926cec32126d1360e24788829aeb4f449674d3f80e600a40cb8d3f0f71352e32692469a5716341908c0780e600a40cb93fb0f711f869d687188dbf36cc69542d98c9241f206dc6df05b2036c83a42d98fc2133460382d901b628fc06d90c49a7f1fe40994d3b864231b21eec57f07b9036e60386df0fc2036c27d8b770cbe002c01d8ef91a7a30da5f4c5cd07392f4632d843881b7001c01d8acf099a002c27d8bf3020e2ddc24780db0cbe2f443248ddb186e3d125e8c65f09f62ddc01d800b17d22f440108c71186e3832670c61d0c2a12fc2d18432980f1f8436f8c0714263382693c4fb26693386693915509f6001c01d800f19c247d2695cc371e613386670864923f62c248fc4d278076001c00584fb21be2ddc77a8d33186e095431281ed0562182a5bbc03b000e01bc5bb4d1b85aa0542676c32700b5338669a83210c162214158883903da0abc12982d51b4e0bf2567c9db159d32d603a80711d6532768908b092245308683e86bd20f5305e19082ae980f1f8427d818521552fbe32490b28dbf1f849fb8bef0dbd300e328906297f711840904bf389f64afa5f7c64d27c6197c01d8007001613ec5f4800100562f445bbd32f16ee4aea5f4c4fb0cbe00ec0058fe517a22f9e0398bd98f7e4d8c5ebc885087636342bf833a97a3334461b8ec28dbf4fdc3f0864d0dbe13ec0c291588dbf13ec0c284cd0c9a041c5e892091a6a21ec3289261240e1b7c1dc4bd189f6061409088390fe613ec01d800f0ca22f4415e8df1055a045c0fb8c20977b003c5de4bd18cba18e445886c324152ef695c915e970b09540f64b738ca24352598c65d047d2c162c784228fc32c143f09210960b193458287e1020e443c06d8a62960b1f848f4824514c52bf6324911685131bcc14486ee95bb192485f4ad98c9a41ca567cbc7165a084417b81ff03d60a541b68d69056d213e07a8bec8fc304144279055159e213c8b7803b0fc2003c1809233246a0c849b48837103612aa567cacf109e45ba567c84f159e2b62272c4e50c712b66082905495af110c03b9356959f213c56792330076003c5a091f5246a110c03b858f0642108c4549368959f09148fa4acd8c92423a501c10527c612ac42e8649204e4f5c7d2484f909e1f845014ac1857a300a528c4bf1a0528fe32490c8940704149f184ab10ba19243f293d720b1213e501884f147e09143249172947f4554427c1050076003c427844300ee175c61982450c92139482c8077147e163c190842310da202441a812582fe0494157484f94a2213a557cd6900a529465288a9e954319248854a9f8c9247e253cc65d11612946362854307d60fbc9f98da70076003c003800b25720dfc8fd832114f2360c5288f2b00e609545e68fc503da29b413c82ed180e08da53cc02900463f147458a5584f22cb2528c03b000e360c3dc8f2b106a09546ce4a3fa57248ea512d069005e44d21b8c71d0e320dc44414a038c9242ac12290c893f7008ca2a49f986d61e7a498c5cf08ed236661b825513e9235e0148e1a915b0b1c0f6488f80160d5c540487389024c6a426c6f50dda0c4c33542d9820e036e06d82d888af196c22b48298042144a16cc2d9087d2006122916882ab05540d080db087e17e49e947ff8e2a13a23fec03b001e002c31c84e509ce0fac441843707de123c21d8a51280a3e823f0c03b0ea31b1418e46258cba44322ebc44300ee4aca2d7c579191915a60078b08848b110c1224523a2ba1cfc87544ab8076002c32f831d09ca139c1f5843707de2892180c65b1b49091603b92b3010f152c2a18106807b00aca0c403b807603a48a4803b01d200f4082824528b20c048e282bd0a0a021c0058aaf0ea21fc46c69325022e05b40b7816a848b041412284ab007603a40058b5b18a621746c291b8895700ec07491c4848b03a401d8441057a041412284fb265e148c2558f208a4703a401d90a28883428c32191d2860303a401d803d020a0c04220841909f6021c317800b075e148c31f864323b6146c15e84ab1e4636bc0c1806f146205ac0f08daa8a4703a401d803d020a0c0422084fb0c5e002c1d790a50c76148c116851b28563b7c6d78dd0888313ec22044d1857a429a220c03b01d2110431f86432376476c15e8a7309563c8a220c03b01d2429484f863b214e0af453984131dbd0c06850863f238d0916074803b2142190c8e58505057a4cbc2558f1e830b162c03b844310ad00f601d808701d240ea01dc03d007601cc0c294151f39061601e803b00ee01cca04403b888200f42d7803b142613448aa9415048a055e52a9172807716bc27d85d7007a021c96a82c30fc2048451f94370fe64a544598117022a))) (q (ReplayFast.packedGroup 6 0x1bbc83f83210b1a34d443f887b100e49849448edb04ba2ecc1d283270efe25ac348441381aa41dc27d82bd0242104c3f992751db51bbe35f92b8883f192489740db8dea1bbc38a80da826714ac16f87b926321fe441a813302ea4da212dc2df0a5629ba0cdc3b5084213eca21819b04b60c842c68d350c1621fc44282bd100e232c41c9289055e0b54100909f167209dc06a803b219a434c773865904ba2ecc193877f19fa1a2a12dd4431e62192486c419b876a108401d800f0cba4ae435f81070336223c3248bf3288613ec01d800b083e42bc9ea8487091a3464834825b1c81107e5f98479288613ec03b858b1b1a21fc435841f088a434c77382bd0825223ea2180d50c9243320cdc65d111e510c27d80d5001634848678f7d090a0d7c834827104ee066c721425b8016061c12d90a18a76246a84fd4432191423e9b99368a0c7003c32a92ec8d2713e434993de9a2b4b649444a4b89f6292a524c4fb091e345452484389b6f1dd437a4c7d8ca2418a1dac42118fa36dc9f1865f01aa00ec0f7908f076a19442308fe8a11f002c5ed8257071a0e7c13f823a9b6f31f401d80d5211a446c32f83b527c600ec06a8007159e36dc4148fdaa11b003c5ed8257051e0e341ca8a5b14f20c9a838c6190c4e1544646506f891a220a834c0210a264f7a826c6512099418e326923e876b13ec005888510ba3634269857f0a4210dc1f5843b07de0ed21cbc197072d4136326923299f3111477d43e187c2045a581c78f19f22c0a813d22d0c9248a2806cea30c923a7a7f5c0290f7d31f65f9847900763fac5ed8c7d1b4d400e2d0805a9fe719248244feb81aa2fcc23c8c7d23e53f9e63e92009f2f01c43dd4f858cb22d42147c007051d3cc6a2190d69e5f0ae4155883902413ca63269234851f2f6c12b839507360a3a77ac07700e63f0a779c64d1d2d3b7e0cb817e97b719645ed4ec5888a30ca6dcd257106e36e26e5c58b260a1e426dbc0d51d39348e41c89928dc700bc3714bfb900e20d49fe4be18b1650ea1a3c347059928f627c93de91db111499a44219a821082427c4f91479108647680f307de213c210803b001e2f8431c86c30d7a485c19082b9055a20dc40d83b90a0a484a5f0c8ed087e11e40aa884f0842035401d863517c22fec18e832105720ab441b9267164a47a25fdcd2322312f8632a92190c9a4442550c43b0ece1a42476c84f209514ce44385328c1b13e4306484f909e108415c8dbd0241213e21080d5109e041c21f88ed1542195c15c84fb0c1648ba550c479109e2a8455dc2b909f6182a550cc7d1da923b6083843f02aa197c5f0484f8c6a00ec00792b88843035401d800f154203cc1f78abb084218e436186bd109e0c845fd803b11da370c5ed90bc97f723b490d484f807643046e58bdb243d108601d8635063a03542108aa1087e11e455d8bfb0cb2213a691c64d2449213e85c921f23d60c8403b858f164a21b4438880908c24e5c944817d1fa23a5479a8181109d2fee55d80d50caa483a55dcaa101e60fbc21f84790842035401d800f1dbe18e436186bd1b6e504c5fd8d230642163455d84fb1b1a182c43f88850562201c23092891ef60cd47624d2389f6352c15e812107721fcc41c8859022e0ab4940816f1b192fee27d8bfb1a4634d25fdcbfb1fd536de06a8ef31b6e0c842c684fb1b1a182c43f82b1057a201c4359289164a3cbc19a90b09b6f00ec63e90b51b6e2f6a779c4fb1de634d4305887f10d62c9415e91fe9de7480c50192449dbf00ec31a831d08422a8421f865908f2035463e864d23f92f6e003800b04ae2f6a72ec64d209938360078dff8d864b22610d44914052a8621085238c9a4152210c0d5001e10842918aa101e60fbc610911122320c8432c8b5111da4452610c43f0df2035401d800f17c2197c31c86bd09f6448c190858d1a6a182c43f82b1057a201c610912725120cd477f4abb8b1a2aea5f0c47918fa440a550c5232021280e27c8d23264918a61c68621072a0c9c314425b8cae0b04242845f04e209dc19d82b70b8a096c34849fb8b1237623fec2bd0c15148e0aa81068927200c0f6442181aa00ec00786c30c72195482981552235036e2ba851681ab108426680db01aa00ec18e865f0d8a280c3fe442181aa505c083815501aa055a122cdff22c9036e06a80db280e124c06d80d50bae2b5c122842117c2148c400c64921cd124e06d93f31426035487086511001036e06a91551542041406a80db0bae2b5c12287db24aa10844fd944b1c1a19247d28f0f1cca124c5364e0d81aa45ba210c105204619242104aa181aa041c0aa8aa119eb4564324915c9543035450988010c924592132c5f30f39035606a80db057239741324a2589561934328920689572a84883426584ca12ac56b93f289570994007803b01aa2d0408280db05724a5441c81b3055a0aac19081f32032443438782df048a2892132c00f007603545a0810501b60ae43f38de110ba2b5c25582651c1a1924906904919ea3f2a706d209240e411c7e48dc186424da4014807326e509962a186c511060fac13183ef04ca383267ac321005201cc4c5462589f613541ee83ba81ab041c06d82b90076370406a831d1c16217445a81210c4a26e64dc8afd8ca2193491149b995fa444a312c0db0076003c0798cf50d7a0fbc4dc83b90c9a) (q (ReplayFast.packedGroup 6 0x5c40bb9296957719349244ab39bd24f7a0b8c02f259e05c40994aab805e50f22ffc3e10bfe3fd236fc65f09f21b7a495c58b00ee0c844c9880d10722416092870e825b00bc09648e5802a07aa471c07f0479236603f8ad4907f351413c845114d51b7e04182bb1c1618364428c4e8bff0c8469a85ff110a20e415782db1ed618347c745ff8642163403992da8bcf0eac9af43e180e600a45ec42b58c9a41fa147c07f22090a0604093e482db1dd46414099851e0a040b680991fce00ec27d8185228a1cec327915d0d862ef2147c09902da0a3c01d864f0c96196c00792d322fd0a3e7f3816d22910a0601d809902da0a3c32e800b000e236414082b509f64d2c1dd84451e150ad66ad8bdb22ad0a3e140828e852719743ba83e0851f0a3c0b684fb05260ad48ab4293899a041c27d809902da002c1af85ff0bce4214547802d05263db22f3c5ff099a041c27d80990cba05b401d800f001620fc29384d3184621ec442843b251620445a986df1f32111437785e6907f003c01d80990cba4b4c266810709f605b4005915d0b162a3c6c6802d10f63e9440886de8bff026432e816d0bfd0a3e0b68fe7000e002c8a2914b0b1613ec1478d8c87c30974348428f80ee21fc43d880724c20eec21d84451e0e2ecc12e831b125602ca140c03b050205b4846916c85030a3c27d80990cb60a040b693db0c022064844916d0076026432d8bf3099a041c27d816d00161b7c41f83e08dbf0d7c1ab8279074608ec192824104a2073415b820305ce07ea300c88510ba18921f0c7f316a63e8a149c35707c10a0604c865b0076003c969816d0502193c8bd42818132196c01d8bf30c9e026432d816d21d63c3c0378280851f3f9c0b684fb0132196c01d800b099a0ebc841914b05262fcc3f98f0724ea0ac416180db229d05b627d816d051e18045bb81850132197404c8fe70076003c003800b25a61b7c32788d91e39180604c865d02da0a3c007803b01324b4c472860109f60ad2300c03b0c9e36cc30048418cba2362147c007001e00ec04c816d0cb64b4c005828f09f62ddc48288d907e3193c7a2428f851e2414327800b000e00ec0b680990cb6236400783f125a6241427d8f4b214e00b40138fe910823a9a147c00b0132196c525803b02da002c61f828e81b7196c06d428f91c60a3a1f8c0990cb600ec482800f25a6193c0058007007605b404c865b11b224140e283f1050201bc7a58ca717b524160b688e509f62ddc00580990cb600ec7f3800711b23c82472c16d00763f9c0e290d891c7095c3ba868a81b71afc06d435da6da36320b6c35d0c9e0d740b680990cba00ec00792d321910f8613c910682db026432e84fb00160ae40b6887d1b7a045c08a888510ba4c7c6b9435d86ba0f8404c865d1fce00ec00782b91b7a22146c6858b25a6211e42391c090fb1fbc3f8881710ef20dc6df48478c9246f21aec0990cba0d741f0cfe7214505b604c865d09f60ae46de8aab110a36340bb816d07c20ab2420c27904220f7c0fd830703d520fe04c803b20c520f63b382410d210f7e5e389db04220bdc12783de905719248ea460b806214a416f81330c1605dc0b98b6f26d1182e01885291566135a300cbdb240117fe32785ff0ca643aa2ffc0990076003c969435d89f60ae41ae45bb83d607b4107825e88a30bb413e820085cb162417243f1a0fa44a46a68bda87bf0e1415b435d9b7a0a4a172c90526f10ace5678ea4850313ec0058033251e355a103c64f23010266140820701320acc32f84fb23f60ad61ef8a8e856702640058b3f0c9644147f8429390ba221400585fe8503081c04c82810ca6081a140c64b225d09be6de8884840f02647f391d68133081c04c90dd1fce09bc04c90dd0b1a3f9c6c6888516a6222c327864b04f245fc0d0902284df14a40188d53110a1c3c5a9864b00164564445865f2209081e04c90dd0ca6438a04ccabb22f243749cc83210b1a13ec6c6860b10fa21fc43d888505660ad440388cb24c220e45a992890e8e0abc1ae83210b1a35ec3d2864f07720eec172864b07be0fd41f885bb108220fc471883d151e026443b8281105623940768451040e09bc3cb86690cc618041498846a2f3194c86e513191a21d12883c00b220d441613c8b492209207640e8a40a21729b46a28c2924b5441e678809aa20b0e8c53690ff86ca0c9a87ec2df0a5634fa87cc64923b14386326865123c543762c68d8d10fe201c27d8fe70076001c8a483211576182c94490a305622e1479050d99b36473c5ed90a2a17f01cc858c4fb17b12f9e27d8be69fcf13347f34be780562f9a853c06f17b11fee01787fb0f75401e803864920093e8e7d18f6d285a3ad22f3c5e71f4542969eb89928bcf3db42f38eb4a0d3066c834509f854604023ccc5f30f3141a606a916c9fcf066c083941702aa055a798c0291aeb01d43dd4c758a0a371a06dc77501b5108663a8b128337066c2108a6297e709745d98a4108c61d4c348488fa432192490e43b58dde487a0cdc19b08420ed432882b901aa04845f98dbd1c1611e432c8fe68d0f1a1c0d947fb8a561fec9418d74882701cc19086e2876b066c328819b08420ed432690d48337066c2108413057203545f9812108f236f470586590cba441489291290f1e44aa209c19b076a035483b865909f600ec007841320f6) (ReplayFast.packedGroup 6 0xfd46cd48a58c56186424e83af0c4e103c0e181bd1b3e31c466883f515122294496c941018e24b2452c1c3037a22926d3c3af0c56188420c8b6996d211b255cc57f0636016a4b7c02712dd27de0e181c115710cce14e822086630cc419989f717d535ee18a83828b93172428c43738be2154214fcd5704020dcc15b42178c8a007410b829f00d135ce39b866b0aea13b26abc1ff052e08026a5c78518a20d4c3c44ce18546040a2b5c56b0b960b02663c36f029606aa473c3490f0d1e5628b934d0a311ac634d86b111ce1e52653c63f03d1327632281e89907174c3c54c538b1605ea4fec1fd05e1209614c823a8ce301ec12a8236853f0a7c0f443538a1a2b5219cc3070ce10a1e27e89fd24e909363ba865524961d742f685c10b41092e27e824d262249d408b86d5050e0ce4125882506a51ff627e87fc90473b54886473d8e7a208a627c0731dbd30866ee84d4981b30342c5858d233530368d1858f23252fee96f858f0b1a42a252eca5d0bf24f4c1004bf3a61e12725f5c01d198d2f9e041865f18891d6638a875897b719646064bd98106197c11d4b419682068a5dacb7721da13f48794b778a0a13ec88a4b6397ee168a5a0c5a30b8611d2051c29f014609a259bc0dd25fa0382576c2690cb208fa56ac6c109dd04560a98114956b14ec0b1814695671a34344834d1557172c3c34a818d82143c27647598ad61d62523c5c10ad617a41604a0394064bc2509c071088a108a501c3d3165e13ba4a9c5eb058124ae97883cf0ad62ed243fc45d079d21f62c68c0690934ad45b1484189f2183206dc63b01b516ee00c85ba907f12e4670480fa62a2d522d8c1bb0b611f7603a87dc852718ec149471380f62102180c3ab06011b9e32d86e68abb0e642ae470d80fe20fa305c65321c1180631f8bda8bff0eb45a043f78cae0fda294c017166d0df6360837c87b3193470f43798c9a3b0a099c07f002218dc0934051826605c402885290c162a648fc83d906f23f121ecc05100e617fa1bcc07f14da20fc16a865d14de47ea0b8c0510c020f641d58099002200640288133006204641bc90bf00a205c475f43d980a20f64300c06b0bff13ec523456da52a20e4295c2b90ee50f6609980510c1600c4294811906f214ac0398d3f15aa0b541ec9371040114ae32f83ab1fc23ddc36f86011fbd0de632f812682e313ec0378a4682672fac028412b87524942093ca6d1a8a0e8c41f836524b502861d5884880a30144095812702e204cc50980770142197412d8379245a2ddc7ed437982e20284147865d04b604cca1e8bd500520fbc5018fde8143049c0b88133125601dc08c8099014248ec5bb8fe2824f04cc0b88a1301320464093831b0a560de48528fda86f304cc1d4817106f22c24509865d0d86026408c8127063614ac3e090a505ae1a4c7bb437982e204cc04c8119024e0c6c295892b07523f8c01493d7151e2b5c27c83788a570ea42a4807f04f235142288011046e06b414e81d506aa0d5e0278ac8851f1afc32a863b189104ce0b880990ada04cc32e828e84b70d5c12d428fa3f2369c29582df1a7e3f1412dc07f150104ce08c80a104b601cc0148d2b02664832050c3a900fe09e45368d45051e0044184865905ea0e1c46f836f046e0d540ea80a084b73f2c12d8fcc8b5f09ac598456d82e20ea42b6865d25a623645f98fc48adb05c41d4811901320ebc8fd8d2b1f8a152403f8a6d1a8a0a3c228801105aa18d40d68a6f12d20d5429087e1009e16bc1f5417187524fcc2b68c23024e0c8401781710e1e2a3c43884f924ca48ec91b8d47245915b69f986f91556049c19083a9193a284c61083f286f348e47c2922e825704ac9eb88850e1a0de21f0c7750eb50de602891b882574fbc02891b9024e0c6c19091d70cba0e8c7db41278b1601dc09387130f6e2fec3dc41278b1601dc093817f100e20cc43f82af0256227a093c12715690146028837917e60ebc266809902321f941d582810102123c6c1865b0cae0fa42b68ce10aa2105c30885e91b0211dc219437980a20de40398029026647521bcc0510bfe0464885880e80a317fc1f08bf307560264041801106f20ebc266811900a23ddc00a80191c3a3afc27d80231565180617d808318a50de6300865f01061d22028c5e7050202042478d830a92114432d83e90a7206b4670841700a20de21f0c5ff0106197c41f8aed0bfe21f44a98d2b07560f8427c84411612475a4a9c0830cbe20fc1d58099099a3dc45f38bd91872254a5f3c0230022005470c487d8bfe020c32f883f10fa2bb60398fb690fb17fc041865f107e42c432f808307560264014802300223864009887d1d7120fe13c835715da20fa2ffc5ff17ce308e8908b6f8c9244722ffd3ef16de18bc1408be70bfe308a61bd0770c7641ea611c72d07c213e483a8643223d2dbe5f393ef07564f8c18e8b090d7a2dbc27c83e10e592f9e5f393ee8bff17fc9f7862f05021cb4039802921612f9e9f18be70e592fce9eb81208bff2ef42ff487d89f60ae443e9274977b0eac58445ff8bfe182635e831c8bff2ef40e286df27c617fc5b786df1a9613346958608977b1b7c8e94b77805204ca5b7d1331a563e3a59fc64b240d23661ab88d88e830c6c3a0925695ab4c641ee931c8ff71934755417780f630da0b8c52b005e1fec099883726d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6c15788372506134c27d8d7c92170ea40b4c9390c51050e0de81c1028e27640a440379b76070c0df803705720af468e8da10286060c5f68ca282870af415c8d1d0c42189c28c81c3037a06fc1cf838d028624844f781690b1636c419b8bed19aa328c05e80e7143e31cc4ed827e82d306fc0de89ef0386248430c862114c2135442d85a1110a0cdc3df80bb19a9050e1ca839b059a188431385190c32070c0de81bf073e070427d810d1b0e242c4b9801d118e20ec3228beb274207b40a189830b42109c19b897f017e33520a1c1c1037e06f44b9858b02ea25ec2678db1044a26040508143040100de1ca839b059a18843138519038606f40df839f0382253427d84fd1b0e36842948c7302d225e448b89e5007e00dc1d98223118e26cc0ba8173131526ce30c81bf0c4228cc42d85a1084e4e4498c41698c32070c0de81bf0c42070408581831312328c0b481910b4226ca4a6c1bd037e28c454b816902ce4a1249ecd790c4e0e6c0e181bf072a18840e08dc30a2a0b346f882bd0a0a20dc518894b135e206c1dd83b901160fbc0208c9315a231a249cc6410ddd18a630c8628920f06f40e0814702920bbc2a58906923f18643109002922b111497440c7838606f448f893d122a023c49380c7127124560e181bd037e24540638912927b06f40df808d017e022c4f1491f923e022c4a6491f838606fc49e808f123d26a63618944933b356c15e8db0933726fc4dd86fd1381265e3e887b492fb19446ed42e185b60b846b84975928235f223ec9751b2a11f46cf497588fe120c6d64963933632ba342c6851a5925360de81bf143a02f44f6493f968a24fc05f8a84928b19543e049339a66162c69b490d87360e540038d109213070c0df800b19cd23560e181bd128a258a23ec47d090232ea3b6c0090c711a163298d7683930e6c1cf92e082d7189c30c81bd03820ea400783ad028e0524177854c814f029c1d583a716d1029e0b581bd014e070c1aa8241087637720bdc6190c4208ac80140a7814e4b420b5c1c3037a0d5406d843b020a05ac6aa8d5d1966103c01086db1ab505ae1cd8395059204140e181bd06aa036c120816b081e072466182b91dea00843dd817a8393070c0de8355020a09040e4440f872a0e7c5b541c98392186431085a1081e2f0465e440f8b160ae40e181c11366495c01b894c8393216c02d831b135105ee41b88190eda07220b5c2410d0a32da06dc2410876070c0de862b0c420ebc6188db301b602640b5817b020a31a46878d5d033624246cc835507ea009c60e8cc282f709040b583af0c4e0e6c315839f071a235410c82f1121a317466e8d0102f633fc16d8337081e34241fa8950921b0e7c1cd821903860e54164897518b6337c4be8ce31386243415c8041126525d61cd839505920e6c1c682f1037a06fc4ba8c6118be0ae416d802f24ae2a340b28a2692eb0e6c1cf821902a634f4486c1bf038208149578975132e206440d93089213026469b8d5d0336272246ac1c3037a0d54120817b11aa316c6558ce30d0b008434248d5838606f41aa8241037e070448488d518c2311c01188190f7e4c7492b9363039a2174984810d0086242a484c39b037a06fc1ca81c110b2316401182c902a60ae492b898902ca25e242cc0290d0b01cc5f1417b873606f40df83950382317466e8cad0592054c414819713122174984897282d7026400381c3037a0704031806113ee0fbc687810519ba05ac1aa9405195905ae1cd839f0435036e6d9808307560ebc31586211862090421d8619038606f448680db02d6016c5ee822502f60374484849c82f70c6c0e181bd0022004c06e8c650d0a05ec42c8caf005e32aa42cc02b0052337a342cc6507360e541cf838d19fe32b466e8c810056065c0c184de82d736cc04183ab02d600420bdc1c303824c7400183ef10222b7c034416b921a36cc21380db048210ec009808315ca216c2bf865f01060e541cf838d02d616741938a0082d7197c0418a4b192605ac66140db875e18ac3108c31121a36cc1d58083002221640e181bd06aa32b4009899d071a0e541cf839b190209a43428da7048210ec06d857f084e05ae0e181bf0306025c3eb87d510121edc0bd80bb0186247a06dcd0107360e54164866101060ebc1c6805b06360c9c2ff80db1a1e3474028816a90b30ebc315862118620e541cf890d1b660eac0418011002609a434281c3037a0d54120843b10b2109c02d831b044a31940fe820104060b540e68819102e1f6441a82af24a6321a42cc083072a0e7c1d58011002609a4120839b0592197c041843910b615fc1d5801100260ebc30c86211b7a168c06d81c3038233ec0348a7503fe0fbc44182d5076e148442c928109ae357460f8dc29b7b197c0418439075600440098b0710b60e6c0de838d03821b14270814905ea07fc67dc203039a325c40c87d924a524361208db319f6109c4868c6b087636f46eecc97167a33226dec08315c924366d9808307564d02022c1c3037a070498e800310224abc0e68caf19be010c0228197121936ce1d78b698c5618845b44cfb80b608ac1d5934119f532266448d30923b194c48e4cfb875e18ac3108c31075e334600f80a098ef01144884c7198ee311c67d48bb80760042452c8a512820e7c31586bb075e189c20788bb1992120c6cd494198d6) (ReplayFast.packedGroup 6 0x1a0c48347f78d7e18ac3108639078218ec236473d801a00244fa47178caa0e9c962468381b627d2066c1c3037e2fb2060c769112102fe05f80c1071a01a41d4891f0cba189c0e1862b073e0704584864504fe105c11d801503ae0182060c97d1a7902fe01b839b071a0bc4034891f038606f41ca839f03820b2c05f8cdf1a9233fc69482bb0e7a0f940cb8a951252030413f8a82817f0e6c1cf8395006e0e34677839b072a0b2c01b838d05e201a40e181bd0e2e0f9406682e10d062a345bc80bf128d03361c68717075224cc034839f123e19742a1827f047608fc28a831b0c8e09740664717873600dc1c682f10c4e1ce40a8897c8d07375c68982bb1ac1033663280cc8a2b18f41df9320819b1b8c06641518d861c72066c6270c4214541cd8395059606f46b68d551a0235740cb84f905862a5a034c3eb019a01a41c6803707360bd42a182d50a42247c341871718b632ac674802100e6054238bc91f19920b542908d3e8d0700dc49a8ce280d322c41f5838d006e0e6c06682f50a861c5c16a83a9126618c4290891f0cba070c1ca839f038200d4294806913b62b4c44b823b047e0904134831b051e1a0c3ad857f0fee249449acd3f1965249693d893c8fef00dc4ef8ce3183e33ca066c3a911620fac49983e9123e00dc30c839b038606f40df862b073e07fc24d8203124a319449a8223006a51a406689df1956338c63f81b30572060c40c891714522792066c39b116207fc1cf83a907d624cc30c862b07d2247c24d8925126a088c06687f6926b276c3228934926700dc3138619161224ca49ac39b073e088c1d480370c56188449a81dd0c7e004423b835b020d24d61d48037161217fc83840cd840209ac1f484790386070429480cd0fbe32ca066c2df0fbe32dc66b8171019a330a492c39b038606fc1cf8bed15a6088a3fbc8b107d2247c100826b08f20fac29081c3037e24945f689db18ca04c462c80290fed24960ff86190c560fa424d83eb0a420e6c0df839f04462b4ca348d3f196631ec05c8183144d22f63dd944c9163070c0e0893f00d2272c01b839b071a22c41ca839f128633bc49f88bd006e0e6c1c682f110de34f40e181bd05b624945388935017e2bba4a1c91f12c5244612b8ca69163070c0e0893f00d20ea448f88b100222444322831f03d210ec1208c6b1992070c0df8bed167a325a488c93f1afa00ec06a81e904ae373a458c93f0752247c32e803707360e541cf838d07d222c461f8cef003a35f469e8cc9005e189c310801d0a3e070c0df8bed038201a44a18c971bae039c0a985051221250e0e181bf17da3154639806d25d210ec2268c3b18dd24fe1cd81c3073e07045e28220927300dc1cd8395073e0e3467749338bfe154248fc1c3037a0d5448f8d3c924b00dc1cd81c3037a0e340e082db05e226645388935023e010457883e512a1247e3268dd2915f01c4457490d85be3532485c06f0f751bee4cb804a81970214313862b003627c204fc479013d024606586fb012100de01b8d60920f070c0df801301591c2e240870a914b13eca10486f9a7a0814689482f8f72202494440c7838606f40df80c7128620bc5808089143520be05e80c11585153631e86908a4f28244bb810d141d029e15c9274806f029c01b89251b3509b665d8d310c32070c0de862b073e0e346cf827f093a09b449f40a7806e04140de81c10292151c0534497893a2f72207c2b911350ece9b98df084330e7c1cd8219072a0b240df81c11a66342c633899d040a0eca179c45b0f8905a61cd8395073e0e341908d2481730ae465640a78c96193c6f64037817200dc0538a9102d218a20c8c20524b105ae9b9926e8173029c01b80b9001e03a40a1cb090c5102e60a180b882a34c643dd857f106e054402d40b9814e02e401b862917e205a60de81c102d60bbc0a380e91611029e01b83d505e6029c1ea8619038606f431583550939029e01b83d505e6070c0e081bd0c4e18642a6814d123e002c06f86210172146431480e905aa2d9431580a700b60c6c157865d17ba20dc4179283102205a4978841513b6018410181f9047609046dd81911be636c4293889e83232d844378d2082d324e404c8b4f1985029e01b83d5038206f431386190a9a053448f862901d2002c16a82f316ca02e4310857f0b42196c21a816906362cc411e81f901b6243453a840f1a0a029c6314169838606fc1ca82af092e20dc0c88a452506036c0b48d78892f0e6c1ca839f071a0abc41b880b250605a49448c9482d3135c26a852709fa37ca05cc0b9074e05a205cc629006e0f54485891f0c56189c01b83d5081a18a448586190736070c0de8621073e07040a3814905de1c5c48386330c8618ec10d806912ea02e400880a10b42016c03f8231092e229205cc1c3038201a405c8085003d22964528d7c920f18a45de81bd038218a4485814705de186431085a100b60c6c0e081bd029214840a382d5006e241c329893324f50bce3138619073606f41c681c10a9a0bcc0a6490b921600da49cc64f1b15242e074800f0ddd00de6dd80371216003c04c8629127235f248fc6270c3206f40e0939e9217242c3138619037a07040a381490a9a0bbc4f4490b806e36ec0de81c1028e0524290890b05aa0ea4314894d00b6247c2bf865b09ae22c4442883905560ae4689494d85aa)) (q (ReplayFast.packedGroup 6 0x18ac31081c10a9e146429480bf00f6020c991817b08e6168410c80c711aa162c64a40db943200dc1cd838d05e224e46ac895b04d9032e02283a70c320e54310838d02861b1418e8b090b4a33b2022c169008a036c23180cb066e05cc64b81371991046e3ef8d671a7d036e6be81690c4218ac022847700fa1a0c06d80cb066e05b40b9843b263a1ed43fa936313ea001c08d83ef02d20cdc6be893902a610340cb82090e1110361f78939270204ba104c4f302d20cdc022820915aa109c1f4411b808a10ec0b981691afa036c315862108ee01f434180cb066e05b49b184f30f6a1fd44fa80071272316497484fb032e046c6398c6902161b04097852109d9032e0b480451afa036c3158621081a11dc03e8683019627d2088c153262e1fbc088440d9b3605cc49c803102d2195c0228d7d08764c746be87bb106e1edc4038045087625049b184f3081a13ec6dd440d8c56189c206846f02d201146be80db127200dc30c847d0aa61b14277857f0856109c5728cc91b56313a23ec93909da2d546b086c51bbe36746ed446f83860704003806282e701cc6648d7d02d201ac0b98683008a036c4fa8337019505ce0378c9682d305a423e885b0b5e35f4310862708de1b2c28f8939037a07042828153139e05cc4c845af80ee319a23ec46f1afa05a4022843b02e24ba2237c0451afa036c310862b08de1cf4236865908fa1fdc6eb447d8c4218ac022846f08da2ecc1ca838d064d05c649c81c3037a00bc011816d06aa317a0b6c929127105a63158621008a11bc6be807b0d0501160228d7c826f060c08dc93900521ee4404816c819b13ec269404582d2011449c833b08ea247c2bf859d08f2033466181711965033649c8083180e1f7c18d85ae812f033448e404582d206fc08d804500de1edc403891f08fa111404b813703064ba44788a7919a904de222813688fb01bc49c8cbd030605b60cb817915721a1204bc06f00061f4c6f4885d026e32b465e92550776060c6668709012e090405c4137927206f40df8197030627aa066c1c3037a06fc06689eb011224ba066c1c3037a06fc047808d122502e631d816c808b02e408d893902d2070c0df865d123e01145f68c9118f631943878c0710e221742c58c93075a1b1c4a28639007604da022cc97123e02e408d8045199201ec0e181bf016a241c49c803707360e7c1c68c070afe016c0668225044627f2022c07b038606fc05a825d120e090448f8939037a070423e8073032e000c40888b1008a342c62e844302a6263a022c0731272011442c8c60808b00dc9578045088634ca23ec037197a32b46668c5900ee110c02240b9823605a40e181bf0636016c42d80031022247c05c847d18f632bc05a807b17da0904483892488fb016c42d800310221efc42e88710c3218842d086c7038606fc3ee847d121202d403d825d0482241c45893bb121d22c66378d17255e350a23ec939032e016c2bf847c8fbb24e40cb805b0afe070c0df8bed08fb324464287dd193d04de9dd8c9a8173247c18d805b0afe070c0df80b917da276c6488c7b18aa376464f40b98636016c42d87b5000620443df88710afe02e46488c09123e22c463d40b9923e016c42d857f038606fc05a807b0482241c598826b026e07440e6820308fa02e4659447d92721f7c23e93b9072d04de6568d0b18ba376468c411b923e24e40148023006200bc0b48caf1976316465e89db195a046c09b8ccd051e335403d872b18f504de49c8029004631640e081c3000a0184101802f195e276c6568031197632f409b807b18f5046e49c8029005e32bc0118c5913b632b40188cbb02d20e541cf81c1120e31ec2228935051e09a466682471346046c48e493593b632b43958cd4826f091c09b8ad69253008c0148c58924f163c6034925995a4abc62c491d838606f40df8a7f13c6022c49348b18902327a424c1830d0920861cf838d066e09fa342c029032e4eaa065c941019507263df8840819b070c0df80b5019a1a0c11281c8849321243db4169927218640e181bd072a18841c6832700b615fc2d28475065a11e413581691aaa363c1908c6d196e0d5419b868482d30e341ca83270c32188402d85a5065a09ac23a84791272070c0de81690fbe32cc1aa8337104105a61c68395064e1864310805b0b4a0cb41358a5b08ea020c2bf862902d21b044588935049209ac23a8479123a2494494424984d611e401b86270c320e6c0e181bd0c560e7c1c68355127a127406686830446323412481fe926b021418e8395073e32c2494c9390fbe32ba458c93908ea11e40e181bd0fbe24a20b4c38d072a0c9c30c862100b61694196826b14b60904041847510b615fc01b8627073622c449a893f1952033434182cb18e2147c40c8168927f0cb4135847508f2016c2bf862707360e54310891d127a0334165851f12720c843ef80b90e122e0249ec9391a7631ea49ac47508f224e46fb832118da247466a48b192720e341ca83270c32188402d85a5065a09ac23c885b038606f44588df70fbe0c8466a86e306aa3522492c39f071a07bc13f491d866e2474492492999b20d5419b891d1aa1249604181c3037a0d5419b8c889163189c1cd81bf072a18840c182bd0a0a0b3428f8a3082d30af4282931102d22e0242bc4f310ad225e06a8010912318ec58346838026) (q (ReplayFast.packedGroup 6 0x1a6c57f8b11176630d22bec57d02111e4e1a6834910420d3c504834316161e4c40381be8f270d341a485a706862c2c1ac8759161a159442d8b19096221bc1a78a09036e186c3928571962a15c408447258bc21bf43e488e911861e4c392873b0d961e0a2d3c34d06921d64586885b163212c441085cb096a06fc58a85770bc21bf42d389a0870704ec1c1486f86920d343d48b1910b70e4c35c4821869a0d241a78a090686208458548598dba1ce2020c0350082058c4d04759869e0d341a48a0906862c2c4078759104206fa412c9a10dba0c623acc349069a0d3c3ac8a089043059c0b78a7b0bde2c5a407c34f069a0d2450483431616201e2e287f782de2c5a3eec79d163d1d662b9857b02111d2e3a6879c8e7b0d341a1834916160d3c0b38a088e1f059c0b78a7b162e1c262f781ae8cf72c6433d930a8dcf059c5854109821226840858b128213043c08489a48dcb1b1429f84f08dc30cf41b381bc8d7700740fe81ff17d63274288c36d0a211a7630b863d043e070c1794361a52212141b0468988ba0882342c4bd19c11a0e1c9838704fe08da315d24f0a8a123c24684eb0e2a11f2314c579097206fa313ccc7035d188686d86198c9a4502302c2b922b5180615c82c322e117ee15c927285430a8435c45d3a27e11148ab45bb87260e6416644278bd617042838427037e070c95541238292053c2bb812286ef16bc2fd83770e1a1e7a2d7c5fb06ee161632e879c842b0ea41f5820103fe004402b8c8d0c2615e40a888510e3d084e1098215037915ae2e9834f25f515462f883cf096e136a2a7c6c10a1e00da28fc65b050100de01b84ec8a2b18c41b18545031d00de01b8a028a2300dc55744db806e24aa25ac0370ad512a601b8758894700dc5f34485806e291a19cc037067111f601b8bf2853f00dc14f446f806e16ea22bc0370c0105de01b8176885f00dc302442b806e50c2213c03728a5108601b9394881b00dc22b439f806e203a1cdc0370dcd0e5601b851085fb00dc17e438f806e161212fc03704bd0e3601b8c4484c300dc1304273806e09ca1c0c037165d0cde01b84da861700dc53542ff806e12d2170c03709510b4601b82d0859f00dc5ef42cb806e3062160c03709450ade01b8c1484db00dc1c0422b806e1212110c0371191026e01b809a80a700dc0294219806e0e3a104c03705fd070e01b82ce838300dc98641bf806e0b020dec037056d063e01b88830bd64a1c27688f50dc905ee17781ff0e3a0c5c370818e82e700dc22d863d0e4e0f2c002840107fe0fdc10f82c10b8a1a2434882a1179105c6247861682db16243a5416981020fda0b2c0370b82145c2a1928712a6220a0a1c0ff10c62092094c14902470c2c0b1411f880628ea08ed32716b9036e1d380c78c820bea05fc27f0659025e3228b3480b718f422d8617000a0f3a01bc0c7006e016c6d1864b1bd901a600b85e680b7193c01b8d9a808b1b1c2744037808a025c00e838d006e031c1cd82f50382070c2948619072a18841cf8069064e016c2d2832d15e62082034c045003a00140e081c30a520e9c1cd839f00d20f14111893303fe04a408e4097872a0e3406d805b064e247c0e08045038614a40b8831b006e031c1cd82f5037e0e7c04b864517da319405f82210402089445f82b126e60ab46b040bf808a191432e891f071a00dc1cd82f5074e18ac1cf81e91222089411586bb04020f0449980bf028632cc091811e812f070402281c30a520e6c1cf8223072a0e3402d83270cba247c01b80c705ea0e9c49c862b0c420f040ff812912c6047405f8933010608ac03d863d192e11cc0cb809681b70e3401b80c707360bd40e08045038614a41d38619037e0e54310839f02ca036c2d285a10d8e0f0431c82cd0c8a088c0ff81291ac2048c4ff899902122b8a091c93905c2243208ec11d0245036e06d8619006e189c063859d0aa2220c2178045074e00dc083801081b70e341ca83270c520cdc01b80c707360bd402283a7073e0cb4041827f03fe004406d84e7063905963178635063a18d43178045074e186431092b90b49047608e8938825321bc6354123927206f40e08af8823b04740948123130d047649c81bd0382267c08e8a76823f0e3430c879f1272047c4ea8b470d3a374a08fc62707361cdc1c686190f3e06f408f8a8515522a9434e86fd1bd9047e313839b0e6e24e40e0811f1336376a0a1c939037a07040a189bd13a5050e49c81bd0382274c0948123132904de22d86570d11032e2c48422818f031c0658045026e050c00b81c1008a070c294839b0c8a0e5432082cb0c7a0e9c0df8063002201841df8515078601ac10180b502ca34046b28d6d190e0b0c123842082cb011432289391a2606cc40c89e71b35050e022863d072a1884320878b0736191416581431ac2344c1cf862b0d7624e40de81bf03820aec6e78c6b0046054c4c489b7136a25e4332816524ad04de022863d0c8a002c00380db03fe0b540a181371ac1050e02286411bad04de6898c1f048227d464b82471b9d036e07480450c8a0e6c0e1839f0382088c2948d9a818f0e6c02280cb0c8a190431387390c6200dc1c682f10e3a1c6c31e86190f3a031c02280cb0c820e34313839b0e7218c401b82f1123e1c742a180da818f247c4b1839f071a09fc02280370c4e18641cd81c3072a) (ReplayFast.packedGroup 6 0x1c7a424c23d0ebe173c62048458eea281a417c0df149e0382412c00b000a153e320854e904342f415e9086901f203c81984fb209d203e27e85052059010e0d7814c807f00fc63b8958807f010c01f89c6900f44743fcc2051d3d1fde2dd81e68fd7122c1ff83e68fbb114c0df459f8cb62fe443f92910972167a3e4c6bf0c7636da3d3c00705de1c0a1f0c6bf0caa0f82392c6c325d61c843ad830d10b1109e21f854b0d8a178c31681050a2a0d8c21387248f37143c56a4797890e1d820b4c16901020e5424486168f2714f428581be8f0713f416187bc8ef7110c93184228eb301bc417475788b2114c24682c1275206fa212c32100ee163c212886d10e2202441a89048d4702b435180ae8e9b18bc31a86f28e970ffc0df473d8972131c06f437387d60dcc1f447259a5e32321f1c3f5004e0f8c21285210afe0ee427984ea836f1fe40974049932e01220dac1b7036a314a387c45d086d1c0e0a584470e391bf63df8a3c81af12f406b46e78c6207fc0f581fd0a2207a236ec27d19e11ace70d8e0f00a23852358cb9114891ab603d87130c6622ea353c1010c3a4bea33dc3ab268d183e036884886c3220c3b083608c0f01d459345fd8bde4f4a064c06d0042039c06487b48bcb0654290814e899f0f8c26784248bc7001c2f0c5430b7b13c42dcc4ed11064a1c2f585c11a5e06fa1b5c63511061c842fb836b0ead16ce15c916709f6450a1bbc37718f1027632c809c881b01f42064339867a0ce22d8c5eb096e06fa185c29707320e2c32e830a89b717c426d45ad8e061b4a2d5c645159d169e32d83c08b3f196c1ca83bd0b3610da0b8c007001605c434e4583874e00422bec44d16cd035e06b88d28aeb1204222931a8ae30c1c1968a5b1852014a2b3c6370c6608f411d81ed179e0a5c370433787d20fac25b83368acb196c35f8c488ab7037434280e28aaf020c1cd455589da15fc42b452f8c62151c0bd862c8a5b14b48248545238114b62a18547206d063e318818f09e113664419287038113262ce84ee896301bc3dc44a18532336a242c33d21fd11ee311856f07d61272219c5eb093510a6193836704750ff6240807516410fe63c2834d18350e0e32086c126a90cfe19f8109011e02244a4433f8a4e245c0468a2c8653142c182829107ca0cfc1e99355000a18d4194435985ba497a19fc50b05220c141f2862f0c6213bc0058329886e2a1a182c3cd0796001c31884ee852313a42758631267d0a1621884330c5e00141e9419d868606f209dc2c30a0a240209ac33f01db0c940de40d3854a2f22020c34d06920d0c1a78391161628240db80d30942188c0208b130b720674076893b0992131c25e84c316322c345888b0f0f520ec4084815f02c60a1401a888d0dee0ff2076c04101a60d241a6834f068603941c38391161628240ce8b130b72188c25081b70212057c0b18035026a2c6426284bb09822c346fc8b11161e02d41d882850116322c076860e826b04241c8862302c600d40af8119070e2c2c0ce8b130b7212840db87a9026a022c58784bf096e2c345888285105a223444386f70dce29ec09d8b1507ae0fe427d852e850b177c2f28b15027629ea09ac7a9162616e430a84a10c3a06dc47c80ed0c1e059c0b7870f14f62c5c09d8135162a2afc2ef84891621067658985630aae268458a8167070629ea020c0d3069a0d240ce8b19098a2c3402085650ace209458d4041869e0d341a48a0901a6067458c84c1161e16f4264893b011612ec58880b5098a2c3431184a10c3a06dc1a18b0b07220e1c02080ed10f20a1443283af07f2016422783d7162e11ec58a860f09b2315c00b8794850b0e1c1a4834d06862c2c1a78a0901a612840ce8b19099224ec2608b0f011616f41c88623098a2c3402080ed09762c4430e81b711b6145c36e8b1b0f4e183c2c185d9162a136458b40ed8fd603b405b870e833b0d341a1834916160d3c50487f701a6188c30e834f069a0d2450483431616067458d82850e761dec3bc874d163e0d641488b0f0b7a0c1458a84d90a310a4625084c3096e24ec58882910bc61ac2142c34d0692067458d80d30c2a128430e8387050a130c25f84b712762c3458882910aca0ca43c1866108aa1acc2cf88a1099a13644438b1507ae177c29686f90dfa1e6c58f432981a6185430e85a5069a0d2414288f908521b5a142c34d0692067406986150c3a0d3c5048b0f0b7a0a1419484d90b450ca63bf834d06922c6c0698615070e2c543ee83058ab61ea406984a10c3a0d3c1a68349141206dc1a18b0b06b21c92142c34d0d4e034c30e8783050a196434642858c7a236a0cec0d30c460e4442c40d386920d341a78a09072212c42dc8b1301a62c6c2ba885881a70d341a183490aaa2c7c1a78a09096216cc58b85b9162612142de8b0f0c0e17f42d5832907261cf453d85ef037e15cc2bb89a10cf60c145868b150dfa2c2c1ac819d0b5a22e4148828511c224ec57f879701a61a6c58883eb166515561a68349069e282425885b3162e0e1c2f6874a89630d341a484b1163e20841c3879d069e0d341a48a0906862c2c3a687f689630d341a48821101e06fc25885750b4e2c6a258c821101e06fc2aa834d06921d64586885b163212c4437834f14120d0c2be8b1b0f2616c42f085708b6319840db87c90b6222ac49d86ad108a)))) (q (q (ReplayFast.packedGroup 6 0x2e7402cc5d9180201623d5c12702f6001c1f483eb0be2041c29a84dd079a12dc3abc1bf08b22364131429b8f56332c1f4417b834a049c3228641045a18f447c88d911e605ec14d86b682f7041415c87e7116a221407487570c9247148ea92f7114214840bd48f3934e03a4479945b005240ea479c0e91f6d1d5e093864127cd069646c81a500e63f720d2c757024e1914320822d05721f9c44288b5034a23cc47c8cfd0d9a001ca2d89050052008c483840326ce0fa42f88909079a137446c8fd2921323649bf490791b2387a482c905120e4842366c4fd25ee1b5429083eb077e0f0c3664907820a23647b44905824e02dc0108905020a38c4201936707d217c426e937f1bf1241645a8885024e190431e80070f66484427e934925ee1b542bf85210ed2220c9b383eb04c63ab420081c10fc523ce15c87e7110a03a48de88d928b6241408288ab2391069646c88f328b6069482a80291fb924167dd8029207d0f1e093862f00164d2497b857f0a4210dc1df83ea834b041446c81270c8a190411681a5078d23e615c82011baa07f21e3c2b90fce22d444281270c7a03a4317800b070210d48e483c7168622820d2c10505721f9c45a8885024e1914320822d0c7a03a40038ccb034a23e43088613091a146445091c891f3049c31e8ccb020a0ae43f388b5110a127421088a1242123ce093864101d2478446c826d0f2e0e0424684211fda09ac23c87df20c2516c0108ea908064d9c6fc88f18a76216622c81be8eaf049c32092308da70fa42f887b3093516fe093863d01d216fc8e74699824e1914320822d024e190488f8127223a4fa415c863d11e2440ca0a87970702123421086b508f21a648878b5b110a1b4c9a487570afe216234ccf8b020a06ac80881970fbe1a6454e48f1824e23c48878105202201dc32491210a864d9c727802316bd23c65ad89928e030b7c69f46d389fa221445a92f70da61c0489048e98a864d9a470c80d1325236e15c8cd30365230e3ff8d8890631934836477d80061eec408877c9027230c84941cb9062204c317800b055a36d40e548d58c9a467a469d0910c7e4622464c4490db5230e3219198917f46cc31d91ae917319347c148b1a5de4d22455c58b2691228627e87250daa2e8c33281d0910f09dc0de4725902e20d440c87f109fa0a56610811681d7001c00580ea822b4c5c3f78114836310ec6e541278076469c01d8127115640ba093c7250076049c89e8321235a04640d88fad032e00a403980e9230e0c6c005862f047e08f414a8d0704d622844438a9d0d2e1f7a443c2410562078492b90968e4b00ec46c864d21dd049e01d81270bef22ec87741278076221c8ce88b1205e03a48c386310c5e002c093822b234e3eb41358649235636242a184790ffe4a1c63691950866126c2c784e90c2617dc39291ac910f00ec45f90ef110e23647d64887807622fc87791a7110e4654458902f090222e4135858b18d922fe01d88bb8c9a469a45cc62f001608aa443c03b234e19248d5864d110e43ba458c03b115703a48c391a70c9a192487781552355228615e82b92352190c84b4887807603a48c3826d282a3eb41c0847902aa4dc4817482f85da0bf221ccc2d0f390e061f4862f0016220c21c8381086917d600588830bea20ba382c65f17ba25a438283a287330e641c8826910ff10a411e48798b2206fa437c44d1899215e55a814e90771e74361879e905b0dbc4c240418cce198c02089b68f930bbc0a744db802e4d9c20187b309b60fa23d9c1a50ec11ab626c87208c570414315424d849a014a024c0230091167e03e859e88f715e423d452780321ab2084c1090a4d049e03f81268bb700542ed42ff802e0bfa0dac07703691d7603b8b048acf00342b3417b8c6205ea1c1c50f070516ae00b85aa89931b1c26441738cae05ca09bc63d026d1cf632c8c3a8e27006c43f45f380321c4a2f7c015159d178e36285e28b63170c2d84515820a1452092c5c511e5000600081248bbf1c742f9871a813b09c404e41398c660fac0088063027235ea263c4c700ba427a2d9ccfd03f9115e22b80108093054c02443d7802a0282071c01d10ae0c7a06fc0070016038c06f85b307ae4f2a2d9c00b0e7a4f322acc247255d14ce22480710b1249b21d2c299074a09fa252c2bd0949134616185b2898713f4282913a89830dd48a782c32105129615c90d2868b177c1a243d789860f3a1bac2b909a10d162ac83d7094a0c96299882c80a718ec35f805325910c4e2f78bf4832717cc4fc40538f92064c35f863b0eea1bb4189800d068a195412881bd064a1d74598837500a5064e6a3800d0172195431d87750d1613040c945958bd6165424381be8bd3150c1f3440b8f660ab217fc40b107615dc03142d18596114c22c82ff05a22f722a9c5e90aa6186c2d244cf8f7e217c43884cf07b521962c58dd885db0bb417481bc8257004c09542f388b618f4179857307a5216e00384db07d52166003800b086e18bc1e9439780e60e5a3ffc0830cbe0eac36285430c720e7c3f088590b221ffa42cc543091a18a41f5483d90364a0c42747838d8a13c22e0c58d1a2a34d2145c783107a0a2c988447da7c6020c32b8797043e0fdc30b81730b8211f2170c63f17660b8450a48578cb224440698c3a8e3f0ea40cd801082a310fc2a5815116ea) (q (ReplayFast.packedGroup 6 0xf0c5d140a98152010494e8126836f100429a83ea81d3065c0398153036e4c5a054c0e90152049c322821c8457049c32280e9043b010485140a9a732092c10e81190082049c320864500762db485b82bd045a02a4855822b015a0a4469c819709022a52115c8d9043902a6093862f001650543cb8381045609dc3ff827102120d3c054424b8082049c32290c4843b049c0208645278d06ae020803b1589016603980210a262962020c059008203a48a441a585462cda0bdc17b005e08720bdc17b1eb20094707417b805600a4125413989fa01d408a4109824e18bc003800b08064d9c1f485f1093610841e6845d028604e4429405980b20104a0b410188024ea2056c7a1035617e444140a3862a328202cc8d902f601641f5841b07d101660bd812700b2001c3d988d9001618bc1158271020e0424080815504ee1914320822d0c7a01041df840107860cfc10181f904460cac1c880a31b5e0e64971823d22c20d6c14d8601034a02b4189814d0a42135c43d8811039d02b6056874f0f16098c5d78ba90d362e62056c6310c5e1d6c2ea819309b1028e1c881070082049c320863d0c6218bc003800b148a02b43518241044a028c97d87630c22010c290839d048a135c43d881103990e761ce916b0b1e454a1cec58b0b1a457a19fc127077e016400387b311b2002c317822b04e2041c084810104ee07fc17381bd067e0964595433f824e01640bd864100820cfc1add1610b1645520bdc12700b2001c3d988d9001618bc1158271020e04240808641008205ec1df84370afe1a8c19fd1710c0245841438f0a834b45f48b282871e1905ee1c0848d024e05ec1f54109824e100c9b383e90be206942b14059801618bc115827704e22364093810500b21e5c1c0848d0ffe0d3c054840326ce042429a885881532364093863d0c8a18bc003800b0202248c0de839908ba02a202cc105001618bc1158277024e1914320822d11b218f4318829111060fa43b08d890a7a138c26e8535077e100c250879f24fe06fc19f83f90baa0414093863d05360104320916d22de180402c433f8c62041493f8041024e1904317800700161d6c3b2856b044a0e74300833f1e150a46093841b07d64a1c1df83c308660a421a7c1270c8218f400583810ffe16741ad8c2708b21f8a1a5c20117062b241c582f4810f00843be40418082021a125c0211c49087601480231c25072e2018bd4810f0d2c04382db0c9a19449e083c7069e0aec0939367100e226a043c34f0576049c3208645007603a4116824b0b22021c1f5936707de0efc1e1821d0b6a0814012840f03662ba457381cb15d60b7440c85010a061f445af85311216012c03b8889095e21d422745b59d260414717408784961644043865120b2041490a459181d20f2681d810523890f1e043923284970d3c1e392f70a42092a1e3c87b110a204441c81b303e64a7a125c34f0576092c09380e90c5e002c3929349115606cc6f1857f040a0f1c8dc870f1e410f1e093862f00160fac9b383bf086e3a2a1a7c1270c82447c093864104df1934918424b869e0aec1e481270c7a18bc88d824b23e609bc455424b878e1ff415d85bf0056144c00188b52516204412543c7824e18f41e343c9824e18f41a5834f0576483c0829053025a0f1e03b80730b7e47ca1a7d27d024d05864c9832102c10d2e34c804180820d2c093863d01d2473a1a5c8d9024e190431e80410bf618bc005834f06961e5c24687e7110a0f241f583bf080210dc0df8591020e055444781270c8218f41e3923d0c92490a1e4c1270f2e12341f2810908b206fc29a853b020d0d2e1a78563024e010431e83c906963a7220dc3e50835158e093840326ce106e08485f126fd0f2609380410c7a47ca1a7c041024e0fa4201863d1d3a0e04093863d23e60d2e7ed807503730084a2d41a5824e100c9b3817b91e20426093862f000e002c1e683e907d634bc26e87950e2a098a020c127000e06940bd8041020a05543d98109077e0fa41f585f10a761d5a084c1270c8218f414d8645045a06e415c81270c821f9c45a88850c7a0a6c08481270c82001c0058241048e02cc7a186cd1e6506e615c81270c821f9c44288f90c8a08b42b581b906962e4c3338108869715ac09386450c8208b4318866311320d2c97d92cd0d2a1844112933310a22e520dcc2b9024e19043f38885171e2ec433481098c92074491b8725242901060bd81a500821eaa051c34f190501060938401080605741e183bf0c7a0a6c15c86450c8208b4005810700b2028c0208b8b135e199c3318109174a0d343c587850b260d6c1948ba1172e106c821810b82a63a2a020c1270c8a190411682b90c7a0a6c1e180a3077e06e408589ab0082198c1e4878b0f0a164c1948697135906e609386450c8208b415c863d05360f0c05183bf145a199c331810907920d343c587850b260ca434b8a2e81472e8c51a810b13690166093863d0c8a00ec2b585b517462ec45c789b50b6e1e9433481b90ac62c641a580a325f6062c966894f010a0ca45d484af00b22e6a2dac1270c7a191401d86310f521aac35485b50cc622645c589ab0696028c2db81b90ac64bec0c592cd129202142748329171a17d45c487a10bb24d6454945b58f5215ac5d28b93136e199c2da81b90ac62c741a592fb03164b340428329175a) (ReplayFast.packedGroup 6 0x2aca054c4890151146618f88c70b5615cc20a4199869a06621f8c3cb07e1140e6f7805b0d6d140630886130a31129e003803b079d0ffe23a81c30675033e36280ce8797141c200844f11ea0f2a1f8c3ff0f2e129c1c0848d07e10ffe142862f0c6a4d14283850b07d60ffc83781be825304a40a744eb8c8a2efa272d15f0ed2455a1dec6c5096e2b6c274803b077a216a271c32f0f120d246f544a189423cda26ec50f0d8213a226bc4f109d61b0446e44cf802e0042257c48d12360db2256c0170b050f966f58bcf173d0c168f291d90ed24782142c2850a7a14d4210848707ca1e4c1c08304850b1d8429e853508421e4c1c08284894f1e5c1c0843089433f4c0738e968923049c232c01b0cf50fb61f6878887a3006433d43cd807613921c1c6410d8221342e785c507050e8600b840308ca4ac422783cd07a218c41d0446f8a1611a222fc3ff08be0f2a232c3ff1bf2117e25b876088ab4dbc0c9934e889f001c01d92f0886b4b8c598442d8c82006c2cf442188b21f72204c4750b2a0cea1fcc36d0cae042421a848707010fce2a1819287e30ca40df43e388ca102400b87c4878f143c02943c38c7a1b1c233850b0b264d521d8c6c7037e08642a084f0852321c414843998a86155456d43818b2e21e21b6c45f08aa06fa0b3ca7d02ce28e21b0c205039d0d6e1b6836507160e1c5768236841b083410781bc86a70834107864308de0b1c0de434f8cb2096a179c2031a8905a6040845b05e6087c1e98bf702d2146219fc4430cdd0b76253876e85af0084464408fa5e217241e7408d802a07a2044c0891242023452b40898112023c4b0405580aa15ec20b429980e63aca13dcef90ca219347a7423f9eaa19247a8418f8c9e3b1a0a8cf530c923d32088c03b031d033e26c871880cf00ec319856080c300140338061019e0a643f640bd805600cc75c409f80760442048cf0b00921b2c05e803b0c5e024415d929f055a0b5c16a831b067e3afc04f807f005e00cc16e823f1da63c847a2827b02a1024641b80911e560d3c19f8a52869f3afc04f93e32559024641b809106a61eea048cf3f0c7a3c5c0248091067e3c8404f883d005e3ccc28a8ed285af02f402482bb055a0d3c40c87bb05ae3cac1a9c07527da027a16bcf3f0c7a3c5c05e804900761b7c799855705ad0d3e02480bd253e0aec0e781f30ee63be219fc0bd1e7e18f478b8049057600b4014802b1e423b4c77c85151e6620f43c642d786423d1a08acf450c923d02088c543031d02f631986310c5e3cfc3e08ee481230124019803119ca0244799409f9df2236475f40919df23b4c29783f0809300ec319811106c201ec02488950701012635280bd05ae0124a2c802d01224cc403a87bf10ba21c442f847f00760fd41f184cf268501260888361017a0b5c01d804900420d3a024d2d502220d844b886a501224cc405e82d700ea1efc19f8381022a048415c93430092027a19fc11106c200ec19f434f87020cfe03d86fe822b04441b08091266202f416b80750d4a00ec03d86ff274e0e02088c09126621a9422281150222516208ac091266202f42d482d68223024499886a5088a02f416b807502224d0c28a93af116d044604893310d4a02d6222832a8093008c21d9257022a044412083b10302012407280b4817b02f446c83f2817b024499886a50c6600ec05e8025070236041b084450066516401788b70a2a0cac9a140bd81224cc4352803b0c6618c405e83811b020d8422280710f7e4d8c43884f309f64d0c277857f142502f6329945901224cc435280bd268604c627d8a8e817b0244998803b031e145429088b700ee04c416d92d4813f145445b409186a6020c1ad86a5007618bc04f834f28b20a0437f82d7056e0d8423c8183067e000c3da87d32536024405e87df07310cfe1a7945906b61a9419f8399916e14541e3434f869e00cc01683f311b20b5a1a7c65306a625c41f9800310221ee441a8398817b09ac05e9463047d027e1ad885d0d4a0e0421083f3013e4d0c1a7945907ea2a6a1a7c8d907860b5a04fc8d905ae0d3c1a9835b10ba217c35283f9007618c41fa896f077210ec2798475013e13b2210c381069e25c4102835312e2000c40881b325a90d4e317807306a5106e009867a867f18bc0148031067d0fe6a2c83c386b61a941e183c782424d0a1e1c34f007614540c788b70a4203a21dfc4fb0c190d6e31783bf05ae0a04a2c835b25aa20e494a852b12e10efe41c929512e2144c01583f3073314ac96a43819d4218ec74e4361997e3cfa1adc65307e50d4e16b88d905020fcc3299458869f18bc0108027067f0b5c1409458865713ec2c589d0862706342e3835285371edc3df886b052321749dd419d86ce067212cc30f0dc1092e12c807b0d05044e3f98183022637a2115c63b0dea1a44279896a843b1134123811d191d06961c581a48357428c31f91ce82a32e9c18c8150824f00ec003800b08ba4a443898127095a228c69783ff091e12345f481be824f00ec1c7842d06c10426927843708be06fa054c491037d0106284853709d100ee003803b024e19143208041015208ac5b69001020a42dc3d9908909fa0af40d590ab282a3ddc02c81091c7d06ae01d81270c8201045b686450152400484482bd020a42dc27e822d035618f4115829b0b16372c5ea87bd0cc6))) (q (ReplayFast.packedGroup 6 0x91c3dd800310321f4c6478095040620120e6c1cf00ca018c0f8824d06f2018c3928295142e091c224879110ce1f4c4088095039a03941018853146d0a560318fc4849b3ecc75c8fb908921e4443387d324a907c60e780630e4a00ac3df887103e23cac3858f4083e34fc401588c90f7e21c43859228836313cc0d841cf80ca41340ddc6c30e2d02f635f824c816b00ac5f0406580ca23540328fad00ca018c392802b016a2f848ca40b580561efc43891830e16462a032c0bd0752018c032802b016a3af47e1872b1faa06eca108d471fa106ee3958fd509e606ec0298fd124aa4f1450941bb8b02161c3958fd5088a3304662873b09e613fc0298fd124aa091c3ea87d90fa6205444e886703a219b419f88af057e0b7205ac02b00c602d475a8ebb0572162c6c6887b110a204441c81ba816b02d40158f99057213ec93a87ef0fe2205c41b81bb839e07c4155419185860a1a032c2951e66018c39280030fa60fec92a806307f61efc4388a1300c60fec222936309e64c7400187d30b0e16040c1872b012606ec259819100a601948b141918abe3714268888d0dee06421fdc06522a50a560318725017a164403187250f724a04001928b0f7620dc2c583fb1e1213ec15c829487f7162c0019261251613ec1dd8fe507f62edc147860524e90fee05385d2832306441fd471d89e62a3a19bc575239102f60318337005602f47d980b51f690cde031872500061f4c945871d0e9e3c7c8db92550e5611148e391cb066e4d8a3a7c58b09f63c7493a82b922891c76392871d0e830ae40f9472580ee01cca14471d8e3a00ac05e8fb31f6a111459d471da28a3c1c8a3844509f63fba38dc2db1a7d018e03193f68ab3194c8e2411d848e04742ac47158aae0c0601d83008387006c0e187128e1f11dc308849c8d5700ec42d43d9804a3902185c3f306150ec603780731d610c2e2108408843b13ec10dc7490c1906ce3dd883705761d04937415989e62eda031c65300c504ce75e844d1fa101963dc87ef0572495c93a824709e6141490780532425018e32d92ad050207bc42a80630e5201cc3dd88190c9a1fe40d9916e80c7018c95686ab0819018e956865b0502018c95683f302b210242108065043600940158e1680cb018c1ec81ef00c60194099415983de4ab4031815904360094015817b1c2e14ec68f421b82b2018c0f7872d00e61eec41b821b0c9a1fe48b7923124b205ac153929e8437169c45d415980c604cc1d7809919a1019639680830cb60eac03987bf108201940248bbd0dde1b32032c64d0ff23a7c10e8f4080c74ab432d8281255a0fcc0998063081210841d888ba80c704cc95681ef0762020c32d8623080e050c03180171175018e031806502b20c2c10d46ff8c9a1b5632891b487630fcc041865b0d56102421d836d076200ac27d83bb10ba4a5441c8dbf1d6a50847cf43b18daa13ec1d846d589f61b5403783788dab020c6b746cd8ca248da355d38d20990f66012802b07b108ae3ba822a8aab1fc465244a7903221da24fc0251ccd115600b869c87e712342cd8bdc86972d541a5853d0a6a0db21d8c07300564d8a1adc53f11ba13a2099c64d02650d2e2648b550d8e167432d8adb0a7a11542e5876307e61d6a099d1d124221674180803b15b6194491940f7820a0ec204dc6130f39013e2288d45013629b413c807f05de069459b8ac9009e017407a80f70266129c9cd844e83830e0c0db85431b124a1c2b1826303810c266a28a6d04f201fc184834b05ea0dbc24f835a844706dc989811f14ba1552051c0a304451aa66a288d904f201fc2a88ac907161a961c9829d064e08da351cd4514da122c670861f06a91a7e014877c842709dc109469b8aa200ec37f4699804650ea34bc6c70b711a0e21d82928137196413c807f14da28545a4835b013519be01080752875021e15d80868cd3090459e466785761df222fc54708bd0d5e1aa827900fe351415183570021198e03d88948c7700a414d45a588864eba298c2bb1e621e32154c819106e0aa40e743bd85be00a492f42d385a61b52020c6c50c36184c2d2804086530e0c2a186c5036e0fac94388830ac608641de83290a61189e01281908bf713ec17245f585720aaa2f6c1f503ee226a0f9d25903e6497a2a8c01726ce100c2a883e887070e0c1be45d98a8a17622dcc54506c604142dc45b1888a4d8a19bc4f300a5052e0a38c0b0295069e19b831e809b052c101804c81bb069c06e44dd9032323a22fc6c5075a041431682ef0a5e1e0c39086390bda1d549ec437d89ba0df40db85b111050e0e2a1853d0a6a1904287838308be06fa2ecc6c1020a16e461745d590ba288a2e4c20505b6226a2e3c6c50bc115ce1d488968733110c1cc4483886e493c49842f985f2018a23fc5770ae6018a077c0ef090647d423f91d08907120c24091b88b7f17b439042658e36099438e45b78572262a2dac64d1d3d167e2f881be8b2337343dc4207840e45420a4c627029112a636284ef09521e0a1ccc6c50731160e08c819703522af22b5c25711c5158e38c869f0e4115562a281050251033e28580ce869b0d34628833a8a9b195c2a644c58a96053a25dc39304fd0a0e1a1828280b712ec262805a8a83006c059421f86420ab20ccc63d0cae04dc10f81990d1914de31e852a8a6312e40e0452b8cae) (q (ReplayFast.packedGroup 6 0x12c07880210052000408f85d90c8617bc717411f8052008408f41238af6052208fc11f0246180c2a285d68247414c74e85150bdd047e1bf83a90c7e196412b8b071a0e1a2c34685cf03121ec43c3404b823e03c4000807500061f3c091923b0c92012a091c07500061f3c3df887100961204592404ba34e191435d8551034e080c74f83ef098e012c0738f4108de09545f693031bd5047e078800100ea047c5109026823f30cc21d837f1a0e1cf2078c3a90c0203c4091811f0a8626a47c683290bae3e0a19ac0d52775048e0788f811f26178408fca2b01e3047c0788531023e03c403a86010752048c53c80cf21dd048e3df885d075226a43628525024629e489340cf8d8a150c067857f09d234bc28584d90ac5033e3df88710a864a8c2118479087617a446383cb0662033a091c5430a0a1aba08fc0f10c02438c890811f0052181208fc0751aea1efc41b8871023e43bc00e812320220b7c6f8911f0c764d8208fc0750d8e0ea42928945223503c6871860109e200a401090111c9e176408f90ef0b7228ec98983ef08f20edc21d8443088a446c77c833501e20c3c6b182cc876f2b841db463b887621cc88e44f180ea1efc4389123164a0c8423c931309e11806000862d184514c634b8543005218042e385d70a62404a316c3a90c57027c5844123820a047c091462785720ef2302c69720211806014817b26ce402a2f0c6c50b723d642a1888308f21092259d0e505c23b1477743ff81aa18ea1f2c64507c90f3e038891482a7008c0a9435b875e12ca1a6c6c506b50cbe197834c83030ffc1e741678302059a29bc45b0a6d066622d8198834b0a5c0d240df8076037a2e9c62b262503de08280f682d318f40b445039792140a271c5cf09c503a601080e88213195c084447b8c2611ea1efc06707bd15ae32c856a8a9b116c2a643cd875a0f322c0c655108915a61d48f848acf00242b345318076383212cc29704b104760e2811c851713f414545078cba2122213ce530c92395a000c001084e106411185810706141c82d90cb1fc614c491c4507870615a423c83e91b12100c3f283b380ea141c80090c9218e00a416f83b28a0f180434f9057010e38ba213c0011f16448c283811f084e308a000c001083215140828883250e10cc2ccc4d7093500060008581a03e45d47ce916f0b1e0ff2000c0010a8616043018321124e1f922c3d1ab0c92469a000c41907d6220c94383ef08f210cc2c386c509d213cc000905b1fc646b49eb88928b0f220c23c8581000301dc2c78321164a4a8c4368809106a000415682b92001160691d8649246915a603b858f06422c94951886d101220d400082ad20020aec82b4507a02200a4283455f804206ca283c0770b1e157c19089270a0e4a8a2afd00907fa439a292c0d50535107e20f91348a0f120480a44f1a0223e2c4939122891700a4a0d43639c66021c83343618c9244d21acc029204505960b28e150052389a0b2c02100463d6a096c48b0ec1047603193f116f607d4329811d0d8e0eb45bd806500c601dc3dd800310324a2c15c8359025a041427883630a8a17842c98599157e13cc93a836102c913c615c812d020a0d64001928b075a475431684f324ea3c8433186271cf904b63638359025a40ec82c81590bc1093603f8b3081d703d4075415382a6011a08ec64d023a48420b2cea31b023d1208ec653023a0934278858b00ee026401d82b90c9a469c8e8816506b24e8c01288371d3e4a0c96e92b089ff13cc65c411d8ca613c41268099227a00ec00381cf004a452408e8e6089e3141c03284f100fe12b427f4507849a01942788b7b00fe1974609864d1e823e5c25344f189e222ea27fc0250b6913c65bd82bf049913467858d811cc1130e32994028967130c27d9166881f13ec8b243fba2ee351c8be43e3804a0f860388ec4857f0ae42f682be83271d6c0c9876287431efc438844526ca284a1bcc4fd1b8d0cfe32991b885bb01b478e42c380ea01b478941f583ee07d420742bf89f60ae43a0841d103220dc34342958c9a194c8c54205a496064c1f0406580ca19443268165a466056601d856881ef005c363863d07c60f0c01b850701ed0196032872882471b1c1b185450b3213b40a48123254e0e24384406580ca2dec03985b5040a00ac45e40a780f606ca032c24d02b2019432986c70ca2029c14a864d23a223a40b24295a3aa416438d85210b79029e03984610ca200ac3dc87ef10e21b1c1d68663052a151c31684f109e615fc30382bf014e3c9215fc11f02c90a5634b91d4849b018c9f841598ca60194031884b0d8e00ac1d6824d002e004403d88251e160e840ac9170849b07c40b2cadb0a864e340b284ec8457194482c41f18ca245ca032c65300c906c62c5852480cb513c0328728823b228c0d892b080cb0194031811d03e20ea403d864d23ea49dc039802b0cba1efc43887bb24524994253861883e301cc01587bf10e246e432e807b2292473c0d9865124ca474c8ea80db230d073e54784f307a610ec36d411d80c6019408e8063039a4fc208ec02b2372073c00d846b0239073e039802b0f7646e432a87b92502000c930883704ba2ecc8c3831b22924c9415691d305621afc11541cd80e602d208ec71d0e4d01960e68fcf039a073c03280630e4a47149078f33005647a4224811d1de6) (ReplayFast.packedGroup 6 0xec06a91770ca2195c08c917e84131944104917e832f012c05680ab0c9a436c1d480650076035487286570c92046487540658c920824875404b815a02ac032804b032e435c83c8229200a04142e38b728453104c7bc41978e460ad43268831075208a401d810501aa3fdc83b834d032d08a62e382d8809702b40558065009602847ee8105246a0b7c015822885bf0b7c80a436190720aba1a5c6512491012e05680ab069600ec02588b901aa19341d48f8d0cae192408c8f9080970d2c05680ab00ca012c326810505be192415b87ff202d0d3632b81198d8a18e2025c1050016046406a864d0096406489580730572195c1de81b3226a15a489942098a861b1456d87ff09da165c23a83e7279e0822180c64d06c1046632690f6815b02ac056916f014200ec08c8f9501aa3e7c32b8c490d8a369208cc4cd020a00ec097937d01aa4d4c32b8c490d8a19f2056c119015a02ac1808f69020a028208cc119015a02ac266834b0076041464c80d51516195c62486c5200d0d2e05080aa823302b4055806506020284005803b020a046481882b900e60c8406a82a920ba49a432b8e31079a10bc62484af09ce10da180c0ad0156028408288c304850466082803b001640d403980d520be195c1e6842f18920fac24686c107f2101c1b140ad8156028401d87510fca02ac03280ad06020d2c84c80a10076035486680730642195c08c8c490d8a43521a5c34b014200ec3a880d5032f00a403981970642301c08c84df0afe433c0c18a411dd50d2e050803b0c921d4484d430180ca02ac05682df805208a615c80730642262a10cc02900e606de19087bb015d04be1368c11056d02b6050800b28ba427406a90d10cae10bc608826c8157019400080ab015a0414a03868f1f8a509c01480730f7220d4411811b86422632056c0010156171c51240ab80ca000405580ad215e42147708f73216a01b408d81051ffa060c19080291559046e00085c717dd0466014908e815b00040558065015a1c9408d811919e9046e3928105007600041d485430d8a36241f59287160e11e41f7843307960ffc3ef84e900524f5c13584f3000621740fe88110772080c7898c8f232d0466082800102323fcc8234119873200a43dd8627241a0c84057c2b9055102b600080650752171c0088cf5015a00040db9042815b171c000839900d6171c00080290f7602bc0cb8119015a14843cc811b1a7e11e416a82df07d207fc1009207241a034c13b82310642160c34a8ab6815f16f43608ccf2416192490240ab80020ea41a6803b020a02ac1e59047160e1b147f940ab869a00ec0328001075202ac8428f73212642d4039802901aa0c843dd90ad106e2c1c9b486c5216502ae01d8001075202ac1f58883250e11e413180af1f920ffc58386c506f902be03980290fbe1eec1358819142a07f42368203098e2d3459540ab8016000429083cd0cb20ffc69f811b05aa11e40ff820107d2131c11480af015612fc5e9406580ca0c042ab80648217167432d86c70752312404f803b073e132429e81930dae12d41a584870861019621180010216509c2e3800100c9042e00085c707321b1c2dc800120860ea4363801100d616f429e85350a42171c69f811b0052065c16a84790f6a08041f487f504ee08c4097879f26b60864202810a884700ec36388a687ff3ea406a8fc6879740ac06a904480cb019425543b39f0e01947b943999f920df63248fca869b0ea496b4223a50e088a199c64d1c690be615e907a85c717cc03d803b002108ae32887fa83831b140e041118456404207cc6511575033e0cb83210b1e30aa000c2e302220be407c83a913521b1c03a8001005619349148525234e0e0c067433183d60ccc0f642f980020be407c86c50b72148a194c0d51106417c23c818885f30be407c80010c9a0ca41c191a7005601d432686c50a4a15a49144329800204443628329005601d432680cf234d0ca60158075075214945a5802b1aea20dc16d864d182e4902088c00102222dea078d01b01e24082088c2e301f204442a1837d0d8200042b4807500560ca484b852521850ca603a802b0e81044608882f996f60002088c0f900020444171c7290001044636285b903de4f1c03a864d0a461a0491840f9a09a0002078c0d50731012e7c98029203100061d480010c56000402587e502ae03c432285fe81e30ea4363894514f21a5c20c80450a42409c30180750d8e00a429287012355012e00086970d8e012c147838301e23e7480f916d227a01d41ff40f18fca0e0c36586970d8e0ea4377803b0222012429080f123561c0481740f180ea0a449eb86028097055c07880010fca012c34b841901f20eca025c0750d2e012c8d49097205e0aec34f404591064a1c24d843311ba0112025c0750d2e1b1c1d485ff0076191c330804b01220e8401486028097198c1d9400181e210640258041000106262c78b25064221b441a88cd0ce901062a1928707d6027c2f781890706010420b41898a864a1c1f58d890d8a150c1b8849b08660cc41a6404b80961f9208fc6c11121012e0258021005203c408f818884473234309849a836f4c4c2a29287020a126c219822309ad03e61d481b726ce154400b84030a7a00ec1f482f90cc6126c07c82e28313106400081890a2a17bc1118e6c831340bc2d58e2e823f))))) (q (q (q (ReplayFast.packedGroup 6 0x3e1422292e9244d03c600089b8815f011406780af01e2162c000819b00ee432c1908bd51326203441c817f055e065416a81ff00be051c0c440f180a200040cd80f102aa067c4c988390235067e2c583a90cc63b64a24804081e301442c58001033601dc1ea80f106422f544c9943b07de203441c81b502fe0abc3f2812385aa065403b819f01862d5c5ff83b70a421c1c27b84f5087a053c67b832481e300040cd858b07522f541f780410cc608fa057c0011f9e02bc00090b6815f03540aa8001033601dc1d480f10642249c3318ed1088a290c05740f18002066c03b83a920a200a461984450cc63cf2067c001008a30340788621019e048c7b781cd20d9048e06789931072046c8d640cf80ee00048d18fab227643b401586512342033c816843f08f24a8a067c07705b6033a078c001008a30340788587227a05544c9880d1f5a46b41908c4f205d03c600091a31f5644ec19080f102aa301c81640f18002468c8d0919f013f12043c74045808a027c9e34045813e011407881550246062684480512001048e84b809f813e04748718123008a027c0788051023a4e3436190110a9610fc13186ad05aa3cba091c09f023a43ba04fc04501e2048c0aa809f1f3a0ea40a8902300524f5c5478ad709f20fea0a8c58b07fa407a04fc15500a21a4c2c5807707522f5482b83ef0cba2d4404f412381e201147d6913d02aa01dc1d481231612054481880290efa232415d88be82a3162c1fe902e82470ea40ac86631e2d011600090b701e20474000910f000245840aa80770222048c3308001008a412a091c001033601dc1d4920f0caa4b4c09184450cc60242091ca43103220dc3e58048822300048ce40f181aa161c0788aa3219103c60ab811d184602642c5807707521a4c5ea83ef0ef60104078866302a103c633180910ddd03560009215000223ba04fc77b20a501160008fcf0b4a483a000c045020a171c8268045020a171c6118045020a1514000825b0c6a16f2025d38719f1011600080d50a861b142a48d89013e0fac6c1804b01e21f842bc8223008a0e0c64685ef27e501162bc804481e318b406a404b800203542a183eb013e36242a486c50bfe1f842bc80450446000406a854307d63624362809f0bfe1f842bc83a9160e171c23c8383191a048c2f78077009603c4104818906520692025c00101aa36242a186c5013e17fc3f0873104460fac2a486290a1a13a42e286f5058e09cc158857f0af20e0c64685ef0b8e048c1d48639001611e4604886710da21c43e9883500961cfc088404b80ee06240e082370e7e0904781804b21ed088e00080d50a860fac2a48d890d8a027c2ff87e10c5215e41d486390b8e002c02286c50e62143427485c50dea0b2493c8387067a161411b872104f20bc2104d019031240220e0c31b0cfe0daa022c563008a1ce20dbc6a307d1069681a91b11e361cfc43888ae832f09d40d281fc82230444000807f2012437c86d8eef00e2065c723802326f60f3c3df886b21d2217436083350965065e1d480150ae6115c8724123802a01fc12a80f50d61035682680d482234f8c00040d581aa000405d9120821700645c240d5a09a00045b780bb84b60c24317807f04f2351453685ef17060bd446f836f0ce2156a055c2b905f1012e2229252808311149318a128003012c396804b0002042c05d80410fc9012e00080bb0002230c04183a90096041409180108097012c00081b7032e086412b8255048207041048111044602ac787917b01aa11341eb8b3d1cc9088e03983211b821b8c780912901aa11341eb8b3d1cad08260cb81b704120d2c89742198106197c5ec8a5b06ce12ec2144209832e06dc18041c1832e070436a90f08383065c324864d21e906de38a8000832f0004041865f02160104136842f04d611e43ef905504da09ac041865f085e11e43ef824281571944400404587121e72020c6c50a86012c6c483eb013e0dc494385ef08f6105a000c0410382000405591f8808302ac000804527e6012c000804123f101160558001032e01142a191f8832f012c1d48a7882f3088c441404b809602ec0bc804b038200048fc4179809602ac05dc28507e202b61f58883091a0b02055c00100cb19248fa404b81563e74055804b000201940cb91590246408a032c0ab0096178c03281f10002456409790e680cb012c05680ab0c9a001c09780648157012c2f187e50412012c2f18007000a000405590af21aa02ec091900481770004857839b1b82435a055c2090096001c10c80ab0176178c0918c028177012c1048219000e02ac1148123202a001c0028073064206dc0108e3108363b5c15c81830552202c32f826d056e51a46d78179186a02ec48b4229800e00141cd812320c902ae00080ab208d0866104804b0bc6001c002822907360864328841324910866104822900960b6400380050736178c924821922590b666e0804b000e0014114839b041248d2114c209000247d2104c1970096178c3f240ab8a8a02aa0cbc64d009608240cb85e30486048e00380050a8a16e49438a3b262618d424685d302460e02104c1970096178c003800107aa1924824852d015716e49439313015616620cbc04b032e19242f19120832f04bc056c04b0bc6000454f40ab89c2220c9438432809702ac056804b032e450487383a90412) (q (ReplayFast.packedGroup 6 0x193476d42e3803e1c7c7b78e391dba0926010824885bf3dfc85a8e450042124413682b71dda0b66135847904910b26963803b25e2364423485490e9505f627d906c821f043c0be42c18afe12a215fc6410639012613c80488553006c96b42858cbe0a12094c6130be217e4094428584ba118c50a83a5016109d619d8bdd249e1c3a139c65f04b509a69ae850682c708649718269065a0e2c193414b8c26058a051c2ef03422ac46ab80a30295066630b83f70332016c24e42638cbe020c1c3839304fe2d22124c06d049108162f589d70b45064e32a86c7267a13bc10281930b9627ca121c5470342090c2fe87c8849b1b142a387a6848b195c5a8404d85de013455842438a8e1e0a11fc6c505de151c381422985aa1792054c08101522f420e3c321038d088e190858d2511082e27e8ac084131d647754169800e002c0b4869c839b1ce45bf861310a1072e9f08a1508c609743e641c78b1a1d62095c0390ada264a05dc1551c3a00a4717404fa09a308c0278419006a02ec3f2404f809e04aa0e0c041094d06de03a80210082497c97388b30b5906d603a80868257106401a900c82230c84581410d8b1219ba07cc2b909f610746af40d3a886161a027c03900ea00845f04039800200e485b4041804235d201cc001289e0004887807701aa10640208039009e00047e740418082035401c83af00020ea4414808710e24844972848116122c9490b4039883200e205dc0bb012b096c6a2827900fe197467886a5159101262ad81fc808f055456e4041883200d40da40398222034c0678001006a00e471e8ee3008e3dd412d834f0cba42e45fd85d700820fbc0db4047800220a44388575217500e60008077008e012401c80f9069e3af42228fd3069e000461980230c923d8c0aa8fd6807301dc00085d715ae110c61987db252a04341238c8f00720252086cebd1a8a09e4536807f0c3e156a07cc07700023f4479a825b14da111432e82d51486487c41b8c168093000470d8e071a8a0d3c22282031d2a290c26e404780ee06d40439269004220a440c88370f6a000c4388ad70ee61f443e9804901f204ac22280e716ba4d8c0e3810d008d03e600085750c923ce42b48f3a809300041d48f35243611143ae80490769034e000803500ee07048398e4d0572444c06980f92221034e5d9831b055a20dc0698d5e81f301dc00085d715ae1efc324802301f2445a0e0c001038207347ba825b069e29b432e90b905aa072c86041cd800242ec01a8e3d004220a46ec8d7515ae2fec41b90b9051e2ecc4108bc28383000401a81c11bc9072e190836115ad070603b81b9036b0004749419f813244f20cac4fb11d90626139824c82db11140388d2682a301c42c4844500824e0c0b6412b80023cda02fc7490241015e61b86430c7e449a022c0f315620bbc02f8ba6806b00d400b83a9008a210c01d8550808b011401ac057006a4552078c4fb01b30c842e0405780ae00d49f84057806a440c01a8057232a0144821815501a301948fc4057806a015a030c1bd00bb09dc6784057800247a201ac057039600d202bc03500ae03c4201800109b60fac1f4803b095a03640688201027a14a2022c017080600040224057800200d400b8403008b1b4c1f5403580ae011402e80610132162c01a83a917aa0fbc02084d080c3015c05a405da27a015e02b804500ba0ea4000819b1b91015e030804500ba015c000819b0256054415f93c682a32f541f7858b00823be202bc00103360ea46a2884300ae2f5202ec061008a17dc03f82791a8a2f542c3805d08a2055459b40d38002444c5bb86490ad2445a030c04500c2000452a8de680c303c40228001075203542a4845102aa06b4088819b06ad0116022806101a618fc2f7941681a7034c030804502a2055ca0b85ef165a08440aa864304d607fc16a81891f3a1c2c434886d072e4a049929024831345dc960917c82a3018489e40d380c202d6000916080c3011400a815100c202bc05a80150c7e2f541d489a91f0a244412b865901a5048e02984ff0179034e069880280c3054403085f7024607345538fda8247054403080b50bee01440919010816b05440308a2b00ee02d4611415180c203c207cc54b201d03c6000944f019f000488740af8c7e095c0f64061808a0184596821103fe0b542f780671a460aac1588227170d0186022821103fe0b542f7863f0002044403092170b1e0c8415788371066499c465875d164a1d1c22186a12431018602285ef165a08440ff806701aa4e340aa80af010a1dac03040af802a00041d482e31e6501160579417008a0004057839d019e03c40aa807728763e740a8835881e302bc0ab40cf80020e747cd80cf02aa40741fe9164819f000412240af819e011405780f101f20624190899310720abc000819b00ee162c406817f032a0b5426280510f7e07dc808418980a201dc4c987bf031200ac7f14189a032048e105843e81f3011406780af01e203e4515832100a2162c000819b00ee0f545ea899307de203441c8513036a05fc09182ae81f3011405780f9083d03c603b80f10312163c190819f087e03cc23c83ef1812219c4369261101220d41dc81a582fa043c10f419f864201dc000819f1f121b8c7b1419f8002249c72e900e831300040cd807707523f6488c802b08c22b5c331921f1e7a) (ReplayFast.packedGroup 6 0x46dc7d984fb0e92129c03982f9120221743f887bb26020eec08b80c5087605bc47d80b3044a23f20c2c2b906e212640c288fe86e3162c17c4185a8a23ed2091cf1d1e3e13ec2c5818502463c8a1b5c4c1045a3c9c8e5851b0cc613ec480411f875a198c79040bd823e02f48c3834d8cba47141a2c083043902f608f813b066602f415c9183230a162c091945f231102f61a291b709f60ae493a94210fe246ec41b8bc301790d1615c8a7309e613ec029945f238d0cce260918d237e472c27d8a72823f02142ab833306260d1415c8183069a460c1d68085023e35a4238918924f2091c2248a0c869b460c7d38499231612045174345810a155c392835d068a0ac48dc85570d8e0a4453984f309de014c2bf860f207a117c1a691dc86bb021439286c71f660ae4539829109e6014c7dc43458aae46e415c8445010a0c4c2ab83ad010a047c238932a85234ca414843338aae1b1c042813b098208b48c691bf1f7a29cc0c1844509e613bc2c9818d145a207c517848123c104ee32e86cb045a0d7409d8083083636bc1998f1f0dbe3c42199c6cb0a3608b415d833306f24612199c6cb045a0aec63a413b8d960d7428d83331f4e3ecc09d86630e563ae2199c2bb06ba1b2c28d8333068a460c78e813b0cc50d1624c83450cc63c7c7888f2509f60d8e2408b96868b23fc4808481231613ec8e4433386ba1b2c28d82bb06c646dc8c1849909f62e5c6cb8d9300da0aec3f3833328b6221442e86f9005227745b883bb08960d121b1c2bb0fce21c41b1870b0aea46121aec3ad0aae198c1b0835d1f4e1cac7d943619e223c7428282bb0bfe1f1c048435d8aae1c941b0835c86c71cac8c543618bfe199c01483610a5e0b8a1b0c72b205106d678e8eb91c0601d401087b710d606d47938a8f24ca13cc0298f2286bb00042ab91b886b300a40118e18869f0d3c949431d80760c721abc64b20a90d3e6f092f4869b000487c434b812a0cd600082f086670194423432d8c96193c8da40a98b3602a2150c54d054204da194c8cb136105f603f8279166e1a14670817d12d10c263248e8484e700e48f44269866a421a0cbc63704b50256134809504f209b401a807f032e2b220d6c1ad12d10256134827904da00d404a4269949a09a41948de10c96451a134c26904e60c241968de114990cb68a6902315324562134cacb149a0c246f0826922990ca66f091648613011c6f0864b22910be615c835c85eb192c91a406580ca2cfa122c3ab04890bc616f82e39056474216fc64b0c9e48ca15ac64b0c9e488a134c64f22fd08fe1fa8e8a81bf123c034849101bd05f630a81ac80af041411f4047a5ea015c023817d149a0ad49e3803507e6020c32d828104da10bc135827704e211e416f8f750fbe09a47ff42df806a020c32d842f08f209b4138827704d60fcc14082df1eda1f7c7fc826982aa42840c38c27081216540de836d064609a216fc65b0502425c0cd841b076204843df8f77147e00a40229000856b011c0be8a4d006a196c00b840300d21e5c248808301420c2c0a1847f089d05f68448a4d02fa00e416f8f7710ca38fa0bec2df149a011c17882e305ea509c15a865d0106018c71a906d02fa20a430642e3a1561974041826d085e09ac138847905c610343398a3f042b14e40ac82ed04290bc652682f1008d0bd61d980631ed50bc632490c92156040418542e58b660a9468342df808e197412d93c6856b0cd40319072838f163c0e34209802e153a0e3ca1317964a22023c04725ea015e00090a2808f011ca058047149a015c01a93e304da0adc7b6826b08f21f7c7fc81551599011e9e390cb038e293402b8035010609b415b826b08f2121c08882091eea1f7c0238ffe84130c841d4858d0c920b7c63682090336198c0788ec902aa3baa104d09b02aa3fea0e3ca4d00ae4f8c01a40698aa200ec03441118752100c35584ce80af422402b8a4d038e2fec19a82b502221c8c0d28e351c7611844388606822308240d28e3b0222120421282f484133dcc03b943b0222122c1048f7c856b39147bf88652169071e02b8a4d038e430471e8f75004201cc19087b90f6e202441a87d50cbe087c157882105aa024c77182b5212a2b640cd865f01063dd4136842f04ee123409781af1ffe23ac42b42b58c820e3a049c0730306039c94483dd0125071e02b8a4d056a071c172858d05e238d471c8e1108c22bea178c1a50e450b96190864905be21f417a81a580e60c842c6802110521eec3dc8885106e20240d28d3485bf3dbc7be8051041305547ab41c7949a015c15a84910412071c1728332838f08240e382f08413197c248864907521ff4104848b05be008417ace4302aa388a16fcf7b018e3df2104c7fd064216340e3820901b63ba215ac65f010639147bf8829056a0efc84e42b588320b7c15a42e5804200947b54057949a432c02b90871c6e4f8c8428329210213ec1728a8f211600941a7906a80af432c526807f27c62fec19a832d06120d2ca12807706660bd4190906d02fa0be41728dcb1afe1ff432c825d00ae2a821a5c32114da0b5453782af0a4220dc41c83eb1036264c1f78a9b21250c2619a8321003e4b1c0cd909306123b7219ac03921510cb652683298d524f1a192d289257a2ce2184c8e125110c0601281ce85f341b40be82e520ed0bd6012943a85e3))) (q (ReplayFast.packedGroup 6 0x8432f807d09f6144c3064045816a02ec78580990106197c000806d0186103c30687bf0052408c0228156818701b4041865f0c9245cc27d81550c1a3fac80f40b5817602d489e40bb9cc2014c7854085802645d400fc013003e021400080bb0186510c7e940b3a50202ca061c0bb00023f3c3248fe102aa01447b240bb9fba00047e78fad05ca030c32f8fe30c923f8406d88c50fce22d47ef820b1fb502ce190858d1aa602ec157401f8166000413980b3003e0312043c021010d0316a21812b232902ee114817e810f01b404340b3803e02cc00082b708f209b41358a6302aa1f7c82540b3a88601cca2d85870052055481740538042032200fc0b300a600d400f40b3802602cc05a80c50175032613682d9056d031617280c3092209b415b826b08f2092479f40c38752195c31e845b02e604dc36b852a817711f474e40b3816602d600b855100760282059c0b300a6124470440b380da06e4059865f01b64032059c2471d420aec92b80bb2019029e1a08a048147202c93387bb02fe030c604409d888a4622043c0e70df5007e0958e8a8027007c009815902ad007e00991490026021c7ce800122c2007c039803502f2148404e80211cc102763df8885113e455200fcf9d0002458404e80a3051e007c20d94690166031405340b3856e121c13683f30cba0322053c12f203640844528ecc803f0fcc13693d3003e04bc80f401f84da09c413b80a111d606f4339801e8147055c136827107e6020c5de864706be085407c408780263e7405a8087006a055c051816500e61efc4c99154810f0c2c0808156809f00ec0058bf908ba070c21b40138026013c007803b16120b8a027c00f00762c24005804f0002001c38f8586809f00ec0078b09009e03443cb82b70616100435540138026428c0238f79010e000404e8269006a011c84b90af1c8201d401087bf271e221442e90cd109e0a3c869409d808e020c1f9826d01424f4c13b8271025e40140aa88eb0f3e06f4339835f01ee007a043c0471ef200040438269006a027404380470cba0f0405190af21a6129472081392009027632e83c1013a0af4863409da156432401a800104d219741e090c71c7e13f40db4087808e19741e0800101061e5c15b8111216e434c25280591c81004e32e8013010e0adc0418487013a0f04248830b0222100408083eb0a4214ec3f282b708f209b413582b90fce221405392f71d4209247a140a780a602ca04ec013010e028404e82b704da029c00f8c35022e03543f240a784da09c40418673081a08543f2409d8026021ca3482b704da029c20d8c35022e027406980d58d864e345de842b0b2a191c19187792665027615b826d083630d408b809d0c8e2ef406a411784da09c413b808307e60d7c0de8d6b080e03e61b6840881ef09b4138827701060adc32e90a1030e16540de848306461d7a04ec2b7090e09b41f9865d013a03269c6842b0b2a1ddc0df409d88360274062c28f01060adc000865d2142061c20487370b2a0a3424186f0814f09b4138827707e64f4c0508083003e19cc20681bd042a23ac05340b3800204bc71640a781a60276000812f2095021e0098035010a04ac0298e8a810b04ac7e2405380e606e2009c01300a63edc04285a706e902161d38083099e0214039865d014e10b47904085874e020c267855700de020c32e85a723a606cc0108e7b0aaa129a029c013074e02140648053010e01d48dc40878cba0f040534085810a004c0298fb70cba0f04043405989fa0162043c06d23a602740438e78810b004c02983a70cba021405980c501930aa475c40c580e6029a059c54f00360312053c0b30042474c0538f2081670e9c1548e02810b3edc8dc8085018a014c05940c58cba1b1c32088250f362a0428783c701b621343bc8753086a08f2059d1d300de39f407791d1004203246ec817502d5014e1d3866300a63c848dc865d013a0f048e9409da38a162c0c84053841213041168fb7074e198c79091b9074e133c035820900a60274a2f91da813b0e9c07b863d1bfe41041de91e680a70e9c331818300a64b0c8e7405389320f0c0c680ef145d004e32e801300a6020c04e8fa71cce01cc93484a6813b155c1a64053802619740298fa72306399c020809d022e3c4204ec041106e17d416a918b04021204135824880a7004c02982b9013a02cc8db8fb31cf213ec02c40b380a6004c32e80f9018a02cc03d81c100f6197473d8e8309f61d2442e8d8507761a0c73f40c58cba004c02980f90d9608b428d80c481f33ed470c8eb901f2045e03d84a6818b141415c865d00ea02cc03d81b3004212641b18e80816706d478f409da3720ae403b80b31f6e1974790807b013a00840208db8813b3a0c03d86c7075a3a0404e8e7f053600a40088e2b049a0c2204ec07b0526097404e87ad0b0102ce36580b31d7219dc2ff40b38cba0d8403d81b3004239f2029c0130166014c7d98e79017b01bc0dc4053888a0ae43958a73066613cc27d80531f6a39ec9ce91c6816746e436382b914e613cc277857f0e5601bc14880b306ba014c73f8dd923b102ce7418fbd1bb24782009c65d017a004c2ab841b1e3e0d147884013817a004c7d391831e220ae4339866328ce12648c5848111fd004e09d80bd023e0dac15c865d0246004c03d86730cc6519c24c88ff030a) (q (ReplayFast.packedGroup 6 0x4ab401a8001075208ac5bd827f004a4ab412e8035006607bc32186bd087e152c453828d0fc20b54397925f191a0ac4126428d8752190c35e843f0a96229c61c87e10e42111c2d7814c84ff4ab401a85b484df0c84192425da55a00d400083a904ba08ae019864303de1944115827b18fa26e437780250a6648ea12ed2ad006a00cc35e8643114e000412e80250c9a513c794943f0a663d0212ece091c5e3a747498ea5005e14ca125c0190c86095403d810b177e0b1c9c982a31489090e1ca801a84131934104421596a21db400681a4830b094c0c2416b80f600640b5418784aa13ac6f585bb2725043e27c81f6807b2f3c9d84033807a00cc32f817700760f4201ec03303de4ab401e863f04ae4f8c0b7403d84de090c27e8033255a197c0f7810f0c9a17dca1f82811e8200f47ee416f97b2296c1b3827f052e1fda087d2ad000200cc03482d11b0607bc0b7872c80fb0c842c6807d00e61ee44c58809021d050618a81e68277141415e829280674fc4329864d036e00cc09d801900f605049108099258e47820a0c13b00f6006401986530c9a050404c92c70a0a07140c3810b05620a320a0c13b05c200cc0db8527028105ae0858bcd068d05062829161242e483c15e8140827700cc326813b09f605ac10a81f71e99085610a816b806604ec27d864d02d63d040fbc07111d905ae019813b09f6194c3268f2500e211142d883bb03ee217441c8df1229904ee0198653036e04ec79c91cb07c60a4209dc64d0276040412e41418ed2050209dc5050ca63c7c8a3844507760f3c3e1885c806700cc0f788bb04aa19142758deb02762f342dd82cd1722092c07a9392806719340db8033242646cc1d3864502d62c24366416b8536085408092391d4248ac012816a842b194c8e94033842a090c27e864d053600cc0808e71004a2a3a019c65300662a3a14dc2570535085610a88bb074e1914584904c842b2dec12182bd09fa0a840808f29042a25744428e9d1e7e01c49cb42a18ca6473c15e84fd0ca619344ae91e48537025c6f5813b061e1ec4166429388160ab43b3883717fa2f6a019c02b00663e9c03f801503490a468e581011d310a3617085f323b20c140a042738f7e1752138d14b229e4e2489b409d88920272134d31d14ce47120c4c01903110936321801d1bd609345f5425f864a39d210bc62302bd03fe04c85f680d300543228797080601a4958808f05fe15dc10b80fe806700cc24f425d9d2e00941e78f36849b0a2418b8330848706dca2742298a021bac1e9421f80023a020a0c2d326f1037e2f380df0282360a10ac589269102060408a4884270eb408c4209800247920f0c6b70995070e31782b103c219e205fc327017d07060f0887e8373200c35c87ad0c3a239c5ed41b780024ab20dac0710741069612b89110ace115a0cfc0351cbd066e22184450121031620c82c301890646039806f1d6d062612f81e8830f110496081aa830b04d40c440a98c2602a20c0c65b0d1105fe3ae88a9043d005e039801682f301fc9634053825a1524029416f8c9a0b2c167843b1d3e19a47a0416b8a663d0a024c07f0091006e00d82c880970ebc02540af800a02ba09dc01d07c904e60008372826f2b1c8c3412b8bb6004a018c03106b1048e8268c22823f000483441178aba004a088c34f002504361a580128203106401a40f98002066a07bc1c50025025604a801281b749ac43940d989aa01b444040d580264f1a069c65901a5007e0b985370a06007c1c98aaa81a718f400d807b08d62ecc12e83d30a821a442e683410f0d02ce2c488b080b7185423b401f826e016c15040138026007c97a4059857a016200fc0b3003d032617681ff04260802059c0b317ca004a060c2b9018103160388eb6818733ac42040c180da4bca05ec06d036502ce059916e8177020c32f8b53108102d60138e1e8167192c00940a3804e383a00fc7710025005e0378ebc8027005c85180172112000400b801f002600d420d84910336425a009c013002e3ddc00080471c82069485b4053820206fa009c0170026432a00fc0170026011c00f8ee721ae000485b804701b21ff407884f321a6425c32092b0803f005c0238013003e00e486b8f79021a390200fc017008e42bc7bc8e4100a63b9a00bc01f002e4522042c809106a02ca027c3a70551005e00f8fb7009e004c00f80172372475c0428321124e40fc22f82e2810b163c303886d106a046a027c017003e013c8dc91c500ea16245dd83210145013e00f8013239a004c00f801723862eec8f292670e15011601087bb00820b7200bc0b5002e007c02286c1009e0c7420d404f857239f401080730109011600f8017009e01148e240b58026007c00b881d016a013c32391c50ea20b8a05ad1d7064220742c6804f23a649bc36f883306524622027c65f009e119200bc01f1e42005c00f806d0572021401491c52076041412182e2810b1eec92b88370fd1005e00f8017008b197c1a29186802f007c00b8e7d017a3c8200bc013003e475c0228f21002e197c050803b030210ec8e7824705c6036c8e982bb018101160418454803f011400f8f9c80fb01cc28e4045808a000400f9160808b007c0428045003e01f401a8e6113f6455203ec07d021a456203ec0351cc501160009161008a124403e819f083501f67308491227a) (ReplayFast.packedGroup 6 0x48a425485130ed20c842bf9130817708b402887150106019c46c81c5000200ec041865f23ae3edc22091491cfa06ac190882911a20bc416089b080a3020c116806711b200ec32f80bb00a247147e78e93085e09b41e8847904d6092479940518176020c116806711b2190c32f8121108220e40c28083045a019c32f864311b202ec090884100e607240108e6100a220a473e8e2f02aa4032090cea123a63f7c41481208177190c591822d0106297c46c865f108220e405d80c903863e72116c22d006605ca116c0330c8a43bc019803b07ae08b49f1827b0106190c88f80010e5a197c8878e4f00420722116d3e30a4e095410c42219c9223b46fe421b92ce1b3c4b24217870e0dbc14f420b8c3a188c25b84b9063e145a0bac56703d1059e0b38a7d141605d450840d38002034a0e8d2ad02e506de00081b702e506ee31985ef0129032600987e50f460554064816382c63f3c00986431fbe024427c8a3d1072061403580830dfa069c01186b2834f3d9ca088f60830b004c01d86330c5e00440ee81e31f3a07fc68d823c82c7343400940c986fe03241298b86827332349e4813882a319ac60283ea812f14cc75c40918f46025c0c28fdf00020a3c0a881630026493404888df0285062e47b8d030936184c2cf8c8c82a33f3c004818b1fc6004c00c8ebf1f3a025c009801d0012062c3d181851fbe00643f28155048a03140a880511ec1058e17280130cb203cc0b1873c831706146a38fde812f025c0094185802618fc0c2800506fe062612b8659047a08ec0768149033906163d1818500261b2c172818882c7058c9bf85f10c2632320c4c63f04ae196424941858caa0ea4009863f25a61f920bdce1d1f5a3f3c4e28f64818b00040628faa82c729441f440c59f62385c7d48f5d0b12031434c41618ac2004a08bc1170599028e01880a31ebd056e00087a2829f08444724149841e35a40f3414786fe032c0a1c37f06f61ec444340818102425a0a0c2790da104d60bb80a8825b00040d3809482230abc5dc410d828e053c9e183110281037613e80dc8213009c0108fb2807f00fc49b8af681fb188c30a8421044103de00c8643249a0d4c0c440f58422019c1ef801503d6045c183827903f503ce1bf82570c7e2f6452d80ed033a083c0f382c5037103b631f82570f5e2f6a06bcf1900da3eba059cf3700da3f4a054c0130e1a043202fc37f0196128a021c37f01060eac00e82cf0596114c22c8011016603f40548043026a128a021c3ab0106007400882d10e2a0e24107924d0dce2fac1838311020e0534021837700bd02a61bf8185015209e41aa820f105a07ea059c21101660f7c5f58279060e2d62031c03300c5034e01c8a4c819f0e34065c32301d902f61bf801504221b9c059800b001a01ec08b812b165a07fc13b8227046206f45c3834910c21d8c55888268167019c1ef85f3022d02ae0ad8d4f042e218a04bc63f0bdd024600e924d04c2025c6f582c70419022e08e824280ff089404b82591bd5017e308859b1b5101564f08436807300e40e28095000204448a48de101ed014e6a28451159605f201cd417003744740e2817301ae006c2b48055006a00e402f81bb01a6014c0458e4b1c26395472c8cb5090202ca029c569037618f40e280ab00721964029846700fe4fcc8918589051501fe01c910902c244ca02fc1730036071402a803900fe071401c85f70cb2017a045d3f310ca1cb203fc14900f300d47274055838a05cc00080d7003615a432c808327c602c423e8263015608b45da807f00aa086c03c407f8ad2000423e8bb50a364f8c04186590cc24e3415b8487091a050c084836d0316252c2bf8b8b1462022c77b809105163bfa03cc0f504fd01567c48e4d222a3bdc01080bc8037447406b8173038a015406780350072006c9f9816307522c240ac8179078a2f5200dc1c5007203cc03f812d038a00e49f9911b0196006c03c84f30156447c4ae91228197448c77c82b9048e112403881d11182032a0b1ce4f02933e2c43293f281e7393c7c5910313f6448a063c3a9018d033e02a80d702e600040e280830cbe4f8c13180cf01e6447c0a4830b092210040bd827b0365052688f910f2236072c89140f3a7c6020c9c6869b0616058a067c6bd057d01560b98055006a033c32e90ef038a00e402f910322361cb47278021283d017e03f805e819f07140b98055007243bc88d91030bf6448a01cc0010072440202ac5f701ae05cc0a4815907e6015410580ce80ab4f8c21f854b01e602842438054829317dc0b98001221e035c07c93e304c607140b1820b087e152c079867b090e123402ac0550291082e02890108397082c3a488b482e7447432590fa8247163413740f59de201b47c140d7838a043409140b1942a072c2318a4127c21714058828501ea035a00fc797003e0fdc1ca817284ff197c04190f31f06157c724427b80de0a620bdc73502f5090e01993f684570fcc321801d0f2e090a019d04d045600cc321860884bb077c144424386160e546c8407980f2090a115c22b27e109360fb827a84574ab401a822b05c20ea412e8001006607bc2b4824d04f626e400e81510dfd09760198d471e51093612b8643122207b49c982a5058e0e2c14b8581064e0dea115c22b255a00d401981ef0495090e2a48242845708ac03893ec8457)))) (q (q (ReplayFast.packedGroup 6 0x2dec01880070066000452680070ca6003c003811d041200c2007c00700360ae416d802f0062000419084130b6e172461e864d0ca201dc037821f04823c94003803100020cfc000803b0cbe296c10980eb1f7d001e0188039036e0004526800705e1002e52f91c4800f001c01d800f00160dfc584807303d207b45e78093070e0b1c19e8237047a07e431a8b7f039a177c2c240319a82006a012c1d303fe14440fe401b80fa006c082944f00fa006c0188105221d006e00d80250062438a00dc0250062006c83a8031009201540238127006a092c0c3404780aa0094018804727e6006c024803500b600ec00381cf0b16393c010872d0016069402e805f10ce21b43e99281113e0c0c29084f30fd60f4c35a843b1bea11cc2e785d11df2060c9468a690cca299202fc79108923be202ec0070062002c00d805b034a009488d405b804a00c483a4047804a00c400d907500aa011c12082ce808f0094018807d0036012483a8055020a3be4165843b251a1f5c4048223224608ac28f8159223e01a47c58059084d006e0128031003500960238033009201f4012800700aa037c06a8171024e00c4326943f0e5a3d040fa80c0808f00c4a0b402580aa012401a8025008e016c6e84025804a01dc023c03127e5009602480350066011c855811d1d1647ec01283210b6d011e024803500aa022c02389931072016c08d8ea480b700ec0038300808f00d4019804707b2016a02ac03101fd012601881d0808713f43a14031813201f408280950062010c02a8155025a1aec1f782030092019402e805f00fe005c04780871e8a3d1c785809f1e55023e003803b05663a8c730809f1d1501fe7f18f9d1fc2048c75f405f80ca041404a87e50062005c74f803b000e008404381cf1e5901760828eca80ab01f404c8043020a02540188055229247148e891d71cfa0c8402f858d0ffa46e48e989fb00ba3edc7908acb064a4752021c00b000e041404a81a50076003c584865d0be602b406780430712083c92682e704521e7c37381fb00fe4daa032c105012a00c401d805d02d501260828095006200ec13c8a6d0dba04fc106804902160cf43384055813201f41ea806500aa017e0828095011e197c02f83a30f45017e0058105012a197c07e82cf04a600c402f82cb06fe303c168803b000e0c9c1b48389185203740a6814b0231015603282f500fa041404a803b0bde01f4082805523d2015403e8105012a163432591591d1a0c843fe80270eb2481402e8f2c80ab192c03e8055020a484202ac055013201f416f803b000e2b2c0e781b10169019603e8105012a00ec2f780a302b2026403e80b700c9033e1bf865d019d02de0828095001605a40c0865b008502b632e803b000e002c0f681eb053a083c06740a382b201f408282b50c96056404c864f0076001c7558027039d0266051913d00fa0414051809922c1028e051809900fa041452f80ac80ab01f40828054815b028c07c80990791028e03e813702aa161a02ec05d01ed024e1bf882e80bf017c04a407d820e00041ab903a80e7094c417405f8076002c22e805f0e2500b601680a280bf20fc28c405b8076001c0e74055812a00c601d85ee802f014400b805f0062095c0a44031802e1c54028805f041e0e441c483ab0cbe4b4c0bb808301ea023c0188c49085e09b424681ff0aca052441d822505ce04e430d8c250afe01540c28a6301b2045202ac021201900c600b80510756197c96982f0805b02dc0168031004238aa00bc3ab0cbe014400b80010109005e041865f0126083c1c6831b01e601440bb80f5011e01f405b83ab00b610bc1368487091a047c46f822503f206bc08680550c3604e417d8191030a02b421d833b0afe01cc00b87b9025e20249448ed080e701cc2ee4191816e008401481651c6637ec0788e2c815b02b40c2c12f101d02ee1ad80ad80e64d8a02ac47700a9024e32f80f3011e02dc0288177010603d41bf80ad04a60cbc05d8385037a024c02d8c4903fe0bb4173830d0d9204e469786f08127197c0288001012502ee1bf80bb03fd016e041865f00b502ee19c8570815b0144041865f10fe27340f3408f811e0eac32f805125a60b2c16880ad05e1023e05d82cb05a202b4041865f01fa007405b805102ee03d41d581190c261054178801d05f6023a090ca89125a255a08ccb63092d02ee16582d1015a197c02880938756021608c82f080fb061432f805102ee020c07a837f010a10bc136847904d602ec03e8e771cb639ac7008e71064234ac71481550b1a097a03ec02104923c1478a807d1e35021605b865f00a205dc041808501e6016e13a820508ea2d042e1805a810b0214028865f07564b4c19640858cbe01440bb808301ea017c6d783ab25a602dc0c8837f01f6399c89b91851e22463c01080e7096243f402c81830f6e2024814918d0faa0b9c162809312320a9c48b40518c8a08b41bf8051010a02ee02f820f072207fc1768586810b02ec028822d11b2191409080851f4e0004064408580a2020c03386451cda01443228085030b000409b4085845a01440e292a10c8a00ec09b80730042020c32f842f04da0f4423c826b025e09243dc8f151d9e021478d41218106197c4e681c081772df4028c22d11b218fc321803b00a21c5405d815b252600b400080830cbe192c1789231246a) (q (ReplayFast.packedGroup 6 0x3fa2035cfc11f72025c7d9400791064a1c003849a80bb006c005802100460174035800f02aa1f92035cf6309f6069a02ec021004e3ed40848fc10bf63ee2022c6bd006a00e432c8214808700d401c800f0076022c02e814f178e045a020d2cb237100d6319800f11b200d404c8043010e00e400880190c8a002c020900d0b0e045404880d08083003c46c80390c6600d400881dd03fe010c32280990016062c94381450a42021c16a862f03c608f418d80190c86006c04982e902aa099c0208d3f2085010603b80411cd9010e0078035007218cc00881dd03fe0b5431781e3047a0c6c46c80990c7e190c322801b00160bc45588003805a1ee4001883524c20abc9498271228900d601c8643001e2364317837f0016001403d804304ee089c04a8035008a04ac1088013014a0c6409e82f10c622ac438c809b02bd011600788d90f4600e4322800b001e2364321801b008a3a2c0849195237208fc32582732409011603d80390c8a04dc01c8645001e23641bf80fb0c7e006c005819b008a25bc0544045893203bc0354035801e00e40028043044e025413b823104d601ec46c864506fe006c0058035008a062c0438615011206bc03b4095841e35a40f240899cda0084044848104923c5a044c001287a467a03bc001033630cc9fa8021011201dc177900c81130cac71640878002003c46c803901921f940ed8ab102c5011632286430002146c31f8471006a03ec47b818b031a18540d785a102ce01147028e8f1cd214140444045800219140e280452272204c7d4805923250116322803503164a1c29088f7031a190c000851b0c7e11c4022808703ca032410781f900ee03a482140878562076c0ff82d524be00847e240459e120d6c044404380f600e400788d90c8a18bc1bf801b00162e0c59681fd0402075c0ed82d504720c6c06580450002032402180870042028a043c0011c0a067c7348e9101e23a22021c62f0072003c1bf8b83040207f40eb8239008a000432180cb11b2076c064831b05aa01ec3228b2d0c7e006c00580410086066c619819103420252021ce771ce639bc60680431cd501060008021008220dc1578087181a50ec89d4087833602ea022c62f0072003c1bf8b83040207f40eb823901960c6c16a81db040601ec3228b2d0c8623640e2801b0016029c05680b5033625bc0228837055e222c7838bb9010d0116022815b019102d605a913711a646348c88f1108920af40bf40b5804e1ee441a82af227902b6736819b0152380c0e38e86815316a470e40a78072003c596800b1d16002c01c862f001e08040fe81d704720c6c16a88d900360424051c7b9106a0abc8aa40a183521ee4090883502210256178900d0b0e0454048c02107c101e60cb802e80e311c407d841103c101ae2388f211cfa0274073895e80cf024c17840398072003a00dc00f003600e60698094803701ac007800b06fe00e4038862f11b2019c00d80490e4a095400c80a710fd01c6035807104aa00645df8567002101c6007806b00f20f7c005872504f2065c0178d4503aa08dc536836502fa0bbc0688071022901e6007800b041e2f346a28724807301ac007800b0cba033c1c4820f00362efc07a8725028209e40fd82e7166e4a6430a84bd0359006e007839106fe01ac00588d900ce1c9412a8019140a1a9c522400f807241d40b981c50142003c00d81c50142003c00e80910e5a002c03c800b27e6008436d843b01c6028c22488651df9028e4329124814306dc8874007800e04a204fc0070219026600381608123001c0bc404d800e0132047c0070325022e003866280ff001c254407d800e0c4a03bc00710ad01d600386e480e7001c3c14037800e00da037c0071a9501b60038ad480d3001c6b9405d800e3722017c0071085005e00384ec8023001c008400b805e002c00b910e80a3001c36085090de615bc2764017805e06dc005c0170cbe014402a800b002f197c05480010502005c7e740518cbe0144054402f805e0172032c1d504a60e140de402f800e133404a837f0106197c1d58051026a03d40178843028209e40ea8253070a07ec0de82e70e0a2cdc2448102805f133404a80170f46001c26680950106197c1d5856105020f44050801d002e02447d68fdb1d7e387427d844d005e4f7a02fc39105ce0bf202ec00700ba02840e2801d001e074202ec03920e9016e00381b480ab0eb40424013817a004a027c65901d9012e127807280930e3405440478712085a01dc3ad037500c60e68732805f1f6c089401b800e013a007c5f7001e006c9e3802f000e0ea49c5816d09f60cac21d804b17b615ac3b3831b1afe3c0c05c8eef0276447a00dc00f003641d2017d3e327e5006e003817904ae077c00d93e327e6001c0bc81e304ae0ea49c584fb005e07dc77d402f89f60ea42fd81f725723c0a00dc00707524e2c31a93e327e611c400d911f187213ec126401b8096000436584f90a36043c5c582bd1ddd003e06a800f04aa1cb412082570036001c1eb872d005e39446fe84fb283900be0108ef900da2cf43df8bd680374fcc01a80750096006c0108b3d283e3bea00dc1951bf9003e06a872d001e006c01793f3004204c2017c3a9043208b4377816e8037006c9f9800707ae393a00dc72d00ea106401a84fb0441003e00380d5075201ec4814007800e) (ReplayFast.packedGroup 6 0xac418d848506d2312404f802d0f76233c00b80070026005200bc0170aa601b200ac98b040d004e2c68744800f1eec4c588cf22d645a48b291530b1e2ce2002c003007200440038005034900460018079001d001e0218007007200d400d800b002600640d1816b002200548f480350072010c0b58007001e0dfc07d80030b1e298c049804b03da0cf40108dd91d2500868b284a10642255200ace9b243e3cf491291f10042112406d4011806a00e4021816b0032004c005801123f600547568f5105ae490200ac8651d490046005803123ee00e40088035001e2f1c0b5858d006200640138dd91d41004601a8039001e00440a7810b005d00460018035001e00e41bf8037002200f40de820d002900f61c482cc805f00e400780930062006400d800b01a200bc01340318032004c00380030072003c01a837f0016068c018810b029e07b40f580fb04a61e1410680470016000c01c800f006a07b402581eb04a608340688277041e1ccc2c68af50b1a006c10d896d116100c600c8013056200c40018037002201ec158858d003613f4458895d09020a1c7a44037800600d401c800f004a05d2018c58d001613f43fe84e50f790066009800f0072000c003803500163f7c3f2804b0bde07b40b582b11f9e3f147f1858900320a1c760401989fa2572009c0070072003c01a801b001619742f98013001a2c2400c87e5005f0344806848100421efc43881150c9222bc916401981a23f740ab8a630032009e91e8ea905ae3d3200cc0591d3d003600180350072003c00680cf041e35a40f5400780060eb40088001006a0064003400985ce0bac0de4007801e002c003845f0669001e00180350012009c31a803709e6003c1d68011046a080416a80391bd60ac4017804300f6000400d800b005a1ee43f7800724ea3c2a013c0350002015200ec339047100260018039075a00440008035001207b400cc22f00a9002600183ad002200d401c800f0012083c00acbcf060e089c0fd40098562000c01c800f075a0044017807b006a006c00582cd070e094c5e38bab067a005416a81f9047218d40044015801e0eb4000803505e21b14584826500620802003c00124be00b422f82f0800b000c01a800f00720dfc12b804f007a02ba001c035001e00e400d800b000a006400e8015000e00fc0298051000635140f382b1067a012431a81ff05aa002600082f100ae00b492f8f0b0082016c09b400380a20e1c0268039000a003c01f80cf000e000400181f90012012431a803104ca0bc2004c003000e0004004803504660212001c02700720074026800f00a20e1c0298005000e000400a80190036002c11b831b04020b54178805702fa000a028c053007e0014007803906fe06f413b823706ca0bf2026c05300a20132029c03f001e00e41bf806480a300fc007803906fe07641638886809b001c3608039000a003c01f8001002a007400c803506fe006c00581e70822014c034805701260e1c0268237040205f40ad831b05aa1c4407d8499005a01cc3dd857f106e02841578c071c4d013601c800f000e1b0401f804d00a601a4049803500a2079c0138001002a007400c837f001609e411981f900e201740df878100fa0d4202ec0750a7e16fa029c03f007200d4003800f004e001402681e70d82033c3a6935100de0a0c1c3823703f2099419a404d800e1b0401c8005001e00fc0678027001200d41bf804905f601a412e823b033a1b849a8403f801e001c00080390722019a013c007001e001401c801d006a0dfc32c8257009e08ec11e819d0686083c04981e7058a04940478026800f003c0028039006a0dfc0c48006804f00e412b8659001e00d41bf81b8800f009c029804d007e001c0078039002a007400c801b001604dc2c38155018a00840488c0d2875014e003800f0072005400e801900a6161a026c007007200740059194807f001c01c8015003a39b2003c039002a001c80680070072005400480350036002c584803f009a3a4c9388e7f0bf63a1a026ce7924e23a2201fce8b1d2613eca088e9c800f001c013c00f006a00245848039000a033c32e82f104b6017c0444007801e001401c80150032002c0038279004e07f410081d5046e0d940be8acb14c603440b68114804f003c01c8007002a007400c801b001600fc0138acb14c5009e013826914be010404e8f1e804f009c0119038807f00fc013802320760134007403f89f6003c01f804d95960bc201fc00f003600fc07282f30f6a1f4437d815307ea40ea01fc00f007209e400a801d08220014005835501c217e424a86230416057401f81d5254a08da003c00f0072005400e801906fe006c00580fb00ba1efc003807710ba21c402684fb093211c4077809500d6039ca0c895f088a47ca035c17b00d502566218f2080ef001c00d805d0f7e221401c8015003a002c0c592870a42033400d80390032002c03b80918072005400e800b03164a1c29080e92095022601c8015003a002c043c18b0c4604e2003c01b00ba1efc42e8871001e00e400a80190016001c765804c80ef3f0c0998c32809b013475e8fb50afa3f42026c04d07ea192c90c886f1e6d01368db83371e3d001e3da87d10f7e2174442859109f6134c2908007009a0f6c03b91bb28323c7203bc5891b0a477a026c06b07ea193c026818f0afa))) (q (ReplayFast.packedGroup 4 0x1b142cb821908720944005838918522dfa005c00303de098c03180be80130914002c005000607bca0b8007000600cc06a80010106197c001806303de3ca4826864d289e50fc3a481cb110a21749188625018e17da003c65f050200169568003807200140058003000e003453c40038072000c0078005249a004401a837f0076022c1088bc7011a02640558227001207ea005c005000600d401c800f0126012c45640078072000c0078005249a0dfc0098253037a09dc6788003001e00e4002924d06fe004c12981bd04ee312c01c8003001e0014926837f0026094c00880070036002c1788151003a00941f686f109e6180c09683ef002e006400a9281262e403200cc12d07de00043df8b2911ad005e09683ef00022214531801589aa4ef42c68b291d5d004e00380390006003c002924d002200d41bf801b001607b415882c7037a09dc00a801705e200040a8820105aa0074009801909e6059415588372506180c01180291c364ef4710401d8002021a00cd25f02ad005e007803906fe000c002924d006a07b416381bd04ee18d400e82fc802b003c01c837f00060014926803503da0b1c03040138dda138c46340078072000c0078005249a004401a837f0036002c32c8257034a013c48880af028601140a382f70ece1dfc37486d9041a) (q (ReplayFast.packedGroup 3 0x4043268f290ff20c8446d400583de000a000c0030066018c32f8083000a001c06a8a4d0002007c04090b6800f001c001800b03e2002c0018063000a0024041801f0c32002400080050ad2002c041800303de02c432f864d1e1a3e848be91650056030a005c003000a002400081ef0162020c32f82b9001615a400685ed0c9a07cc10e80b2801b020c0018063003e3eb4041800300c6007c0f780b10cbe00ac32691b301ae06ca005c00300c6001400480010106007c37f80830cbe000c10e8afc8013000c30580050106000c03180090332002c329864d0986156414a86df23c1002e00181ef000a020c32f806300fe) (ReplayFast.packedGroup 0 0x18b7b000a0744003800127e5001e0018243023a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39408 : (runProg 6 (evenMask 217) (s39408,get4 s39408 0) p39408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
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
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h13 h50 h51 h52 h57 h67 h74 h77 h85 h89 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s39408 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3436,(R (R Z7314 u52 52) u116 116),(R u1 Z8 1)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5077,Z7810,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1846,Z5788,Z1846,Z1846⟩,⟨(R u48 Z2460 48),Z6721,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3703,(R Z7512 u89 89),(R u65 Z233 65)⟩,⟨(R u32 Z1203 32),Z5217,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1993,Z6046,Z1993,Z1993⟩,⟨Z2777,(R Z6852 u119 119),Z2777,Z2777⟩⟩,⟨⟨Z404,Z4444,Z7605,Z404⟩,⟨(R u32 Z1430 32),Z5422,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u10 Z2152 10),(R Z6358 u89 89),(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨(R u51 Z3007 51),Z6969,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z671,Z4915,(R Z7732 u89 89),Z671⟩,⟨(R u32 Z1633 32),Z5601,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u13 Z2304 13),Z6552,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3203,(R Z7096 u89 89),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3515,(R Z7348 u89 89),(R u1 Z89 1)⟩,⟨(R Z1040 u116 116),Z5110,(R Z7827 u119 119),(R Z1040 u116 116)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5830,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2480 112),Z6746,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z285,Z3826,Z7532,Z285⟩,⟨(R u96 Z1242 96),Z5253,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,(R Z6088 u119 119),Z2030,Z2030⟩,⟨(R u51 Z2804 51),(R (R Z6871 u52 52) u116 116),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z520,Z4761,(R (R Z7621 u52 52) u116 116),Z520⟩,⟨(R u13 Z1485 13),Z5453,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2189,Z6394,Z2189,Z2189⟩,⟨(R Z3051 u115 115),(R (R Z7003 u52 52) u116 116),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u13 Z740 13),Z4953,Z7752,(R u13 Z740 13)⟩,⟨(R u96 Z1656 96),Z5633,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2343 u77 77),Z6590,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3264,(R (R Z7124 u89 89) u119 119),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z159,Z3578,Z7367,Z159⟩,⟨Z1095,Z5137,(R Z7845 u119 119),Z1095⟩,⟨Z1929,Z5865,Z1929,Z1929⟩,⟨(R u113 Z2556 113),(R Z6802 u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z3862,Z7551,Z310⟩,⟨Z1325,Z5272,Z1325,Z1325⟩,⟨(R u112 Z2070 112),Z6141,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2927 113),Z6896,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z551,Z4816,(R (R Z7693 u89 89) u119 119),Z551⟩,⟨(R u96 Z1548 96),Z5517,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2228,(R (R Z6428 u52 52) u116 116),Z2228,Z2228⟩,⟨Z3115,(R (R (R Z7023 u52 52) u116 116) u119 119),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5001,Z7774,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1751,Z5692,Z1751,Z1751⟩,⟨(R u112 Z2375 112),(R Z6640 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3328,Z7144,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3654,(R Z7392 u119 119),(R Z188 u67 67)⟩,⟨Z1134,Z5173,Z1134,Z1134⟩,⟨Z1959,(R Z5986 u89 89),Z1959,Z1959⟩,⟨Z2734,(R (R (R Z6833 u52 52) u89 89) u116 116),Z2734,Z2734⟩⟩,⟨⟨(R Z349 u67 67),Z3880,(R Z7581 u89 89),(R Z349 u67 67)⟩,⟨Z1380,Z5312,Z1380,Z1380⟩,⟨Z2121,Z6244,Z2121,Z2121⟩,⟨Z2986,Z6951,Z2986,Z2986⟩⟩,⟨⟨Z616,Z4869,(R (R (R Z7712 u52 52) u89 89) u116 116),Z616⟩,⟨(R u32 Z1581 32),Z5571,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2254 48),(R (R (R Z6510 u52 52) u89 89) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3155,Z7060,Z3155,Z3155⟩⟩,⟨⟨Z927,Z5056,(R Z7791 u119 119),Z927⟩,⟨(R u51 Z1785 51),Z5731,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2407 48),(R (R Z6672 u52 52) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3392,(R (R Z7161 u52 52) u116 116),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R Z7321 u89 89),(R u65 Z23 65)⟩,⟨(R Z1014 u52 52),Z5089,(R Z7814 u119 119),(R Z1014 u52 52)⟩,⟨Z1857,Z5798,Z1857,Z1857⟩,⟨(R u48 Z2466 48),(R (R Z6725 u52 52) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z261,Z3721,(R (R (R Z7516 u52 52) u89 89) u116 116),Z261⟩,⟨(R u32 Z1215 32),Z5225,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2007,Z6062,Z2007,Z2007⟩,⟨Z2781,Z6856,Z2781,Z2781⟩⟩,⟨⟨(R u10 Z471 10),Z4732,Z7609,(R u10 Z471 10)⟩,⟨(R u96 Z1444 96),Z5430,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2165,Z6366,Z2165,Z2165⟩,⟨Z3026,(R Z6984 u89 89),Z3026,Z3026⟩⟩,⟨⟨(R u13 Z680 13),Z4924,Z7736,(R u13 Z680 13)⟩,⟨(R u96 Z1644 96),Z5617,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2312,Z6560,Z2312,Z2312⟩,⟨Z3208,Z7100,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3534,Z7353,(R u1 Z99 1)⟩,⟨(R u85 Z1072 85),Z5116,(R (R (R Z7833 u52 52) u116 116) u119 119),(R u85 Z1072 85)⟩,⟨Z1905,Z5845,Z1905,Z1905⟩,⟨(R u112 Z2484 112),Z6769,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z293,Z3830,Z7539,Z293⟩,⟨(R (R Z1275 u9 9) u17 17),Z5257,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2039 48),Z6098,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2843,(R Z6878 u119 119),Z2843,Z2843⟩⟩,⟨⟨Z531,Z4771,Z7625,Z531⟩,⟨Z1519,Z5478,Z1519,Z1519⟩,⟨Z2204,(R Z6406 u89 89),Z2204,Z2204⟩,⟨Z3075,Z7009,Z3075,Z3075⟩⟩,⟨⟨(R Z771 u77 77),Z4981,(R (R Z7756 u52 52) u116 116),(R Z771 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5643,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2347 u77 77),(R (R Z6608 u52 52) u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7129,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3615,Z7375,(R Z163 u2 2)⟩,⟨(R Z1116 u21 21),Z5141,(R Z7851 u119 119),(R Z1116 u21 21)⟩,⟨Z1934,Z5871,Z1934,Z1934⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6808,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z322,Z3868,(R (R Z7555 u52 52) u116 116),Z322⟩,⟨(R (R Z1354 u74 74) u89 89),Z5287,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2076 112),(R (R Z6146 u52 52) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2942 u89 89),Z6918,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z560 u67 67),Z4829,(R (R (R Z7699 u52 52) u89 89) u116 116),(R Z560 u67 67)⟩,⟨(R u96 Z1558 96),Z5528,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2232,Z6438,Z2232,Z2232⟩,⟨Z3132,(R Z7027 u119 119),Z3132,Z3132⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5015,(R Z7778 u119 119),(R (R Z904 u2 2) u17 17)⟩,⟨Z1756,Z5701,Z1756,Z1756⟩,⟨(R u112 Z2385 112),Z6648,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3337,(R Z7148 u119 119),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3663,Z7397,(R Z192 u67 67)⟩,⟨Z1147,Z5185,Z1147,Z1147⟩,⟨Z1968,Z6002,Z1968,Z1968⟩,⟨Z2754,Z6840,Z2754,Z2754⟩⟩,⟨⟨Z372,Z3885,(R Z7585 u89 89),Z372⟩,⟨Z1395,Z5345,Z1395,Z1395⟩,⟨Z2130,Z6266,Z2130,Z2130⟩,⟨Z2991,Z6956,Z2991,Z2991⟩⟩,⟨⟨(R u13 Z622 13),Z4897,(R Z7716 u89 89),(R u13 Z622 13)⟩,⟨(R u96 Z1601 96),Z5579,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2261 48),(R (R Z6518 u89 89) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3163,(R Z7064 u119 119),Z3163,Z3163⟩⟩,⟨⟨(R Z932 u81 81),Z5063,(R (R Z7797 u52 52) u116 116),(R Z932 u81 81)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5744,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2428 112),Z6688,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3397,Z7165,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3488,(R (R Z7326 u52 52) u116 116),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1018,Z5097,(R (R (R Z7819 u52 52) u116 116) u119 119),Z1018⟩,⟨(R Z1867 u116 116),Z5807,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u112 Z2472 112),Z6734,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z268 u2 2),Z3760,Z7522,(R Z268 u2 2)⟩,⟨(R u32 Z1221 32),Z5237,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z6070,Z2018,Z2018⟩,⟨Z2785,Z6862,Z2785,Z2785⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4744,Z7613,(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1451 96),Z5435,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2176,Z6376,Z2176,Z2176⟩,⟨Z3035,Z6992,Z3035,Z3035⟩⟩,⟨⟨(R Z721 u77 77),Z4930,Z7740,(R Z721 u77 77)⟩,⟨(R u96 Z1648 96),Z5622,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2326,Z6568,Z2326,Z2326⟩,⟨Z3226,Z7105,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3555,(R Z7358 u119 119),(R u1 Z103 1)⟩,⟨(R u85 Z1082 85),Z5120,(R (R (R Z7837 u52 52) u116 116) u119 119),(R u85 Z1082 85)⟩,⟨Z1918,Z5850,Z1918,Z1918⟩,⟨(R u113 Z2508 113),(R Z6775 u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z297,Z3847,Z7543,Z297⟩,⟨Z1307,Z5261,Z1307,Z1307⟩,⟨(R u48 Z2047 48),Z6120,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2865 u52 52),Z6887,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z536 u9 9),Z4779,Z7630,(R Z536 u9 9)⟩,⟨(R u32 Z1523 32),Z5499,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2213,Z6414,Z2213,Z2213⟩,⟨Z3082,Z7014,Z3082,Z3082⟩⟩,⟨⟨Z775,Z4985,Z7762,Z775⟩,⟨Z1723,Z5648,Z1723,Z1723⟩,⟨(R u48 Z2351 48),Z6618,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7136,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z180,Z3619,Z7382,Z180⟩,⟨(R u85 Z1125 85),Z5146,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1948,Z5950,Z1948,Z1948⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6813,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z330,Z3872,Z7560,Z330⟩,⟨(R (R Z1358 u74 74) u89 89),Z5299,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6154 u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2962,Z6925,Z2962,Z2962⟩⟩,⟨⟨Z565,Z4839,(R Z7704 u89 89),Z565⟩,⟨Z1570,Z5538,Z1570,Z1570⟩,⟨Z2238,Z6446,Z2238,Z2238⟩,⟨Z3138,(R Z7033 u119 119),Z3138,Z3138⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5040,(R (R (R Z7783 u52 52) u116 116) u119 119),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1762,Z5706,Z1762,Z1762⟩,⟨(R u112 Z2389 112),(R (R Z6656 u52 52) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3352,Z7153,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3670,Z7493,(R u1 Z201 1)⟩,⟨(R u85 Z1175 85),Z5196,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1973,(R Z6014 u119 119),Z1973,Z1973⟩,⟨Z2763,(R Z6844 u119 119),Z2763,Z2763⟩⟩,⟨⟨Z378,Z4156,(R Z7593 u119 119),Z378⟩,⟨(R Z1407 u89 89),Z5357,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2135,(R Z6280 u119 119),Z2135,Z2135⟩,⟨Z2995,Z6961,Z2995,Z2995⟩⟩,⟨⟨(R u13 Z632 13),Z4903,(R (R (R Z7720 u52 52) u89 89) u116 116),(R u13 Z632 13)⟩,⟨(R u96 Z1605 96),Z5583,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2275 112),(R Z6526 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3182,Z7086,Z3182,Z3182⟩⟩,⟨⟨Z944,Z5067,Z7802,Z944⟩,⟨Z1819,Z5749,Z1819,Z1819⟩,⟨(R u112 Z2432 112),(R Z6700 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3418,(R Z7169 u119 119),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3495,Z7331,(R u65 Z67 65)⟩,⟨Z1036,Z5105,(R Z7823 u119 119),Z1036⟩,⟨Z1871,Z5813,Z1871,Z1871⟩,⟨(R u112 Z2476 112),Z6739,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z276,Z3764,(R Z7527 u119 119),Z276⟩,⟨(R u96 Z1235 96),Z5241,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2026 u119 119),(R (R Z6080 u52 52) u116 116),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u51 Z2794 51),Z6866,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z512,Z4756,Z7617,Z512⟩,⟨(R u96 Z1458 96),Z5439,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2185 u74 74),(R Z6386 u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3046 u115 115),(R Z6997 u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u13 Z736 13),Z4940,Z7745,(R u13 Z736 13)⟩,⟨(R u96 Z1652 96),Z5627,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2333,Z6574,Z2333,Z2333⟩,⟨(R Z3258 u119 119),(R Z7120 u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z147,Z3561,Z7363,Z147⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5126,(R (R Z7841 u52 52) u116 116),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1923,Z5859,Z1923,Z1923⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6796,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z302,Z3858,Z7547,Z302⟩,⟨(R u10 Z1315 10),Z5265,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u112 Z2061 112),Z6132,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2891 u116 116) u119 119),Z6892,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z542,Z4799,(R Z7689 u89 89),Z542⟩,⟨(R u32 Z1534 32),Z5508,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2223,Z6424,Z2223,Z2223⟩,⟨(R Z3104 u116 116),Z7019,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4992,(R (R Z7770 u52 52) u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5661,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z6628,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3323,Z7140,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z184,Z3637,(R (R Z7386 u52 52) u116 116),Z184⟩,⟨(R u85 Z1129 85),Z5160,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1955,Z5958,Z1955,Z1955⟩,⟨(R u113 (R u85 Z2714 85) 113),Z6817,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z342,Z3876,Z7566,Z342⟩,⟨Z1372,Z5305,Z1372,Z1372⟩,⟨Z2110,Z6166,Z2110,Z2110⟩,⟨Z2979,Z6931,Z2979,Z2979⟩⟩,⟨⟨Z611,Z4861,(R (R Z7708 u89 89) u119 119),Z611⟩,⟨(R u32 Z1576 32),Z5558,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2247 48),(R Z6498 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3150,Z7055,Z3150,Z3150⟩⟩,⟨⟨Z923,Z5050,(R Z7787 u119 119),Z923⟩,⟨(R u51 Z1771 51),Z5716,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2403 48),(R (R Z6664 u52 52) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3378,Z7157,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3679,(R Z7497 u119 119),(R u65 Z221 65)⟩,⟨(R u85 Z1186 85),Z5203,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1977,Z6028,Z1977,Z1977⟩,⟨Z2771,Z6848,Z2771,Z2771⟩⟩,⟨⟨Z398,Z4320,Z7597,Z398⟩,⟨(R u32 Z1419 32),Z5413,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2144,Z6288,Z2144,Z2144⟩,⟨Z2999,(R (R Z6965 u52 52) u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z4908,(R Z7724 u89 89),(R u13 (R Z639 u9 9) 13)⟩,⟨(R u32 Z1627 32),Z5590,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2285 112),Z6542,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3191,(R Z7091 u119 119),Z3191,Z3191⟩⟩,⟨⟨Z967,Z5071,(R (R Z7806 u52 52) u116 116),Z967⟩,⟨Z1840,Z5781,Z1840,Z1840⟩,⟨(R u112 Z2436 112),Z6712,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3427,(R Z7309 u89 89),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3437,Z7315,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z989,Z5078,Z7811,Z989⟩,⟨Z1848,Z5792,Z1848,Z1848⟩,⟨(R u48 Z2461 48),Z6722,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3704,(R Z7513 u89 89),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u32 Z1209 32),Z5222,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1996,Z6048,Z1996,Z1996⟩,⟨Z2778,Z6853,Z2778,Z2778⟩⟩,⟨⟨Z405,Z4512,(R (R Z7606 u52 52) u116 116),Z405⟩,⟨(R u32 Z1431 32),Z5423,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u10 Z2155 10),(R Z6360 u89 89),(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨Z3009,Z6970,Z3009,Z3009⟩⟩,⟨⟨(R u13 (R u10 Z676 10) 13),Z4916,Z7733,(R u13 (R u10 Z676 10) 13)⟩,⟨(R u32 Z1636 32),Z5603,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u13 Z2305 13),(R Z6554 u119 119),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3205,Z7097,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,(R (R Z7349 u89 89) u119 119),(R u1 Z90 1)⟩,⟨(R Z1041 u116 116),Z5111,(R Z7828 u119 119),(R Z1041 u116 116)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5831,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2481 112),Z6765,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z287,Z3827,(R (R Z7533 u52 52) u116 116),Z287⟩,⟨(R u96 Z1244 96),Z5254,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z6090,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u51 Z2805 51),(R (R Z6872 u52 52) u116 116),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z522,Z4763,(R (R Z7622 u52 52) u116 116),Z522⟩,⟨(R u85 Z1501 85),Z5459,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2193,Z6396,Z2193,Z2193⟩,⟨Z3052,Z7004,Z3052,Z3052⟩⟩,⟨⟨Z743,Z4957,Z7753,Z743⟩,⟨(R u96 Z1657 96),Z5634,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2344 u77 77),Z6594,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7125 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3579,(R (R Z7371 u52 52) u116 116),Z160⟩,⟨Z1108,Z5138,Z7846,Z1108⟩,⟨Z1930,Z5868,Z1930,Z1930⟩,⟨(R u113 Z2557 113),Z6804,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z318,Z3863,(R (R Z7552 u52 52) u116 116),Z318⟩,⟨(R u10 Z1327 10),Z5277,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2071 112),Z6142,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2930 113),(R Z6897 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z554,Z4817,(R Z7694 u89 89),Z554⟩,⟨(R u96 Z1549 96),Z5520,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2229,Z6430,Z2229,Z2229⟩,⟨Z3121,(R (R Z7024 u52 52) u116 116),Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5002,Z7775,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1752,Z5694,Z1752,Z1752⟩,⟨(R u112 Z2376 112),Z6642,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3331,Z7145,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3656,(R Z7393 u119 119),(R Z189 u67 67)⟩,⟨Z1138,Z5178,Z1138,Z1138⟩,⟨Z1960,Z5990,Z1960,Z1960⟩,⟨Z2748,(R (R Z6835 u89 89) u119 119),Z2748,Z2748⟩⟩,⟨⟨(R Z352 u67 67),Z3881,(R (R (R Z7582 u52 52) u89 89) u116 116),(R Z352 u67 67)⟩,⟨Z1381,Z5340,Z1381,Z1381⟩,⟨Z2122,(R Z6250 u89 89),Z2122,Z2122⟩,⟨Z2988,Z6952,Z2988,Z2988⟩⟩,⟨⟨(R Z617 u74 74),Z4878,(R Z7713 u89 89),(R Z617 u74 74)⟩,⟨(R u32 Z1582 32),Z5574,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2255 48),(R (R (R Z6512 u52 52) u89 89) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3156,Z7061,Z3156,Z3156⟩⟩,⟨⟨Z928,Z5058,(R Z7792 u119 119),Z928⟩,⟨(R Z1787 u33 33),Z5733,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2409 48),(R Z6676 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3393,(R (R Z7162 u52 52) u116 116),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3447,Z7322,(R u65 Z28 65)⟩,⟨(R Z1015 u52 52),Z5091,Z7815,(R Z1015 u52 52)⟩,⟨Z1859,Z5799,Z1859,Z1859⟩,⟨(R u48 Z2467 48),Z6726,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z262,Z3756,(R Z7517 u89 89),Z262⟩,⟨(R u32 Z1216 32),Z5230,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z6063,Z2010,Z2010⟩,⟨Z2782,(R (R Z6857 u52 52) u116 116),Z2782,Z2782⟩⟩,⟨⟨(R u10 Z472 10),Z4733,Z7610,(R u10 Z472 10)⟩,⟨(R u96 Z1445 96),Z5432,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2167,Z6370,Z2167,Z2167⟩,⟨Z3029,(R (R (R Z6986 u52 52) u89 89) u116 116),Z3029,Z3029⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4926,(R Z7737 u119 119),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1645 96),Z5618,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u13 Z2313 13),Z6562,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3210,(R (R Z7101 u52 52) u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,Z7354,(R u1 Z100 1)⟩,⟨(R u85 Z1076 85),Z5117,(R (R Z7834 u52 52) u116 116),(R u85 Z1076 85)⟩,⟨Z1906,Z5846,Z1906,Z1906⟩,⟨(R u112 Z2485 112),Z6770,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z294,Z3831,(R (R Z7540 u52 52) u116 116),Z294⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5258,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z6106,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2844,(R Z6879 u119 119),Z2844,Z2844⟩⟩,⟨⟨Z532,Z4773,Z7626,Z532⟩,⟨(R u32 Z1520 32),Z5480,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2205,(R Z6408 u89 89),Z2205,Z2205⟩,⟨(R Z3077 u52 52),(R (R Z7010 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z772 u77 77),Z4982,(R (R Z7757 u52 52) u116 116),(R Z772 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5644,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2348,Z6612,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7130,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3616,(R (R Z7377 u52 52) u116 116),(R Z164 u2 2)⟩,⟨(R Z1119 u21 21),Z5143,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1942,Z5872,Z1942,Z1942⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6810,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z323,Z3869,(R (R Z7556 u52 52) u116 116),Z323⟩,⟨(R Z1355 u89 89),Z5293,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2079,(R (R Z6148 u52 52) u116 116),Z2079,Z2079⟩,⟨Z2946,Z6919,Z2946,Z2946⟩⟩,⟨⟨(R Z562 u67 67),Z4831,(R Z7700 u89 89),(R Z562 u67 67)⟩,⟨(R u96 Z1559 96),Z5529,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2235,Z6440,Z2235,Z2235⟩,⟨Z3133,Z7029,Z3133,Z3133⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5016,Z7779,(R (R Z905 u17 17) u50 50)⟩,⟨Z1759,Z5702,Z1759,Z1759⟩,⟨(R u112 Z2386 112),Z6650,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3339,Z7150,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z194,Z3665,(R Z7490 u89 89),Z194⟩,⟨Z1148,Z5186,Z1148,Z1148⟩,⟨Z1969,(R (R Z6006 u52 52) u116 116),Z1969,Z1969⟩,⟨(R (R Z2756 u50 50) u53 53),Z6841,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z374,Z3886,(R Z7586 u89 89),Z374⟩,⟨Z1403,Z5346,Z1403,Z1403⟩,⟨Z2131,Z6268,Z2131,Z2131⟩,⟨Z2992,Z6957,Z2992,Z2992⟩⟩,⟨⟨(R u13 Z626 13),Z4898,(R Z7717 u89 89),(R u13 Z626 13)⟩,⟨(R u96 Z1602 96),Z5580,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2269 112),(R (R Z6520 u89 89) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3179,Z7082,Z3179,Z3179⟩⟩,⟨⟨(R Z933 u81 81),Z5064,Z7798,(R Z933 u81 81)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5745,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2429 112),(R Z6692 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3399,Z7166,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3489,Z7327,(R u65 Z62 65)⟩,⟨Z1021,Z5100,(R (R Z7820 u52 52) u116 116),Z1021⟩,⟨(R Z1868 u116 116),Z5809,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u112 Z2473 112),Z6735,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z269 u2 2),Z3761,Z7523,(R Z269 u2 2)⟩,⟨Z1224,Z5238,Z1224,Z1224⟩,⟨Z2021,Z6074,Z2021,Z2021⟩,⟨Z2786,(R (R Z6863 u52 52) u116 116),Z2786,Z2786⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4751,(R Z7614 u119 119),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1452 96),Z5436,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2179,(R (R Z6378 u52 52) u116 116),Z2179,Z2179⟩,⟨Z3037,Z6993,Z3037,Z3037⟩⟩,⟨⟨(R Z723 u74 74),Z4932,Z7741,(R Z723 u74 74)⟩,⟨(R u96 Z1649 96),Z5623,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2327,Z6569,Z2327,Z2327⟩,⟨Z3234,Z7106,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3557,Z7359,(R u1 Z104 1)⟩,⟨(R u85 Z1083 85),Z5122,(R (R (R Z7838 u52 52) u116 116) u119 119),(R u85 Z1083 85)⟩,⟨Z1919,Z5852,Z1919,Z1919⟩,⟨(R u113 Z2509 113),Z6778,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z298,Z3848,Z7544,Z298⟩,⟨(R u10 Z1310 10),Z5262,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨(R u48 Z2048 48),(R Z6126 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2866 u52 52),Z6888,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z538 u9 9),Z4786,Z7631,(R Z538 u9 9)⟩,⟨(R u32 Z1531 32),Z5501,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2214,Z6418,Z2214,Z2214⟩,⟨(R Z3100 u116 116),(R (R Z7016 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z777,Z4986,(R Z7763 u119 119),Z777⟩,⟨(R (R Z1733 u33 33) u50 50),Z5649,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2352 48),Z6622,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3317,Z7137,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z181,Z3620,(R (R Z7383 u52 52) u116 116),Z181⟩,⟨(R u85 Z1126 85),Z5147,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1951,Z5951,Z1951,Z1951⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6814 u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z334,Z3873,(R Z7561 u119 119),Z334⟩,⟨(R Z1359 u74 74),Z5302,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6156 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6926 u52 52) u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u10 Z567 10),Z4848,(R Z7705 u89 89),(R u10 Z567 10)⟩,⟨(R u32 Z1573 32),Z5541,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2240,Z6448,Z2240,Z2240⟩,⟨Z3141,Z7034,Z3141,Z3141⟩⟩,⟨⟨Z920,Z5043,(R (R Z7784 u52 52) u116 116),Z920⟩,⟨Z1763,Z5707,Z1763,Z1763⟩,⟨(R u112 Z2390 112),(R (R (R Z6658 u52 52) u116 116) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3372,(R Z7154 u119 119),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3672,Z7494,(R u13 (R u1 Z205 1) 13)⟩,⟨(R u85 Z1177 85),Z5197,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1974,Z6018,Z1974,Z1974⟩,⟨Z2764,Z6845,Z2764,Z2764⟩⟩,⟨⟨Z379,Z4172,Z7594,Z379⟩,⟨(R Z1408 u89 89),Z5362,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2136,Z6282,Z2136,Z2136⟩,⟨Z2996,Z6962,Z2996,Z2996⟩⟩,⟨⟨(R u13 Z633 13),Z4904,(R (R (R Z7721 u52 52) u89 89) u116 116),(R u13 Z633 13)⟩,⟨(R u96 Z1606 96),Z5584,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2279 112),(R Z6528 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3184,Z7087,Z3184,Z3184⟩⟩,⟨⟨(R u51 Z945 51),Z5068,(R (R Z7803 u52 52) u116 116),(R u51 Z945 51)⟩,⟨Z1820,Z5752,Z1820,Z1820⟩,⟨(R u112 Z2433 112),Z6702,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3420,Z7170,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3496,(R Z7343 u89 89),(R u65 Z68 65)⟩,⟨(R Z1037 u116 116),Z5106,Z7824,(R Z1037 u116 116)⟩,⟨Z1873,Z5814,Z1873,Z1873⟩,⟨(R u112 Z2477 112),Z6741,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z277,Z3813,Z7529,Z277⟩,⟨(R u96 Z1236 96),Z5242,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2027 u119 119),Z6082,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2795,Z6868,Z2795,Z2795⟩⟩,⟨⟨Z517,Z4757,(R (R Z7618 u52 52) u116 116),Z517⟩,⟨Z1466,Z5440,Z1466,Z1466⟩,⟨(R Z2186 u74 74),(R Z6388 u119 119),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3047 u115 115),Z7000,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u13 Z737 13),Z4942,Z7747,(R u13 Z737 13)⟩,⟨(R u96 Z1653 96),Z5628,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2335,(R (R Z6578 u52 52) u116 116),Z2335,Z2335⟩,⟨Z3260,(R Z7121 u89 89),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z149,Z3572,(R (R Z7364 u52 52) u116 116),Z149⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5127,(R (R Z7842 u52 52) u116 116),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z1924,Z5860,Z1924,Z1924⟩,⟨(R u113 Z2553 113),Z6798,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z305,Z3859,(R Z7548 u119 119),Z305⟩,⟨Z1316,Z5266,Z1316,Z1316⟩,⟨(R u112 Z2064 112),Z6134,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2892 u116 116),Z6893,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z545,Z4800,(R Z7690 u89 89),Z545⟩,⟨(R u32 Z1535 32),Z5511,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2224,(R (R Z6425 u52 52) u116 116),Z2224,Z2224⟩,⟨Z3105,Z7020,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4996,Z7771,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5671,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2362 48),(R (R Z6630 u52 52) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3325,(R Z7141 u119 119),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z185,Z3639,(R (R Z7387 u52 52) u116 116),Z185⟩,⟨(R u85 Z1130 85),Z5161,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1956,Z5966,Z1956,Z1956⟩,⟨(R u113 Z2724 113),(R Z6829 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z346,Z3877,(R Z7578 u89 89),Z346⟩,⟨Z1374,Z5306,Z1374,Z1374⟩,⟨Z2112,Z6168,Z2112,Z2112⟩,⟨Z2982,Z6946,Z2982,Z2982⟩⟩,⟨⟨(R Z612 u74 74),Z4862,(R Z7709 u89 89),(R Z612 u74 74)⟩,⟨(R u32 Z1578 32),Z5561,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2248 48),(R Z6502 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3152,(R Z7057 u89 89),Z3152,Z3152⟩⟩,⟨⟨Z924,Z5051,Z7788,Z924⟩,⟨(R u51 Z1773 51),Z5720,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2404 48),(R (R Z6666 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3380,(R (R Z7158 u52 52) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3697,Z7498,(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1188 85),Z5209,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1988,Z6030,Z1988,Z1988⟩,⟨Z2774,Z6849,Z2774,Z2774⟩⟩,⟨⟨Z400,Z4372,(R (R Z7599 u52 52) u116 116),Z400⟩,⟨(R u32 Z1420 32),Z5414,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u10 Z2145 10),Z6290,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u51 Z3004 51),Z6966,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z4910,(R Z7725 u89 89),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u32 Z1628 32),Z5591,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2286 112),Z6544,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3193,Z7092,Z3193,Z3193⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5072,(R (R Z7807 u52 52) u116 116),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1843 u52 52),Z5782,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2437 112),Z6715,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3428,Z7310,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3443,(R Z7316 u119 119),(R u65 Z20 65)⟩,⟨Z992,Z5083,(R Z7812 u119 119),Z992⟩,⟨Z1851,Z5794,Z1851,Z1851⟩,⟨(R u48 Z2462 48),Z6723,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z247,Z3706,(R Z7514 u89 89),Z247⟩,⟨(R u32 Z1210 32),Z5223,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1997,Z6050,Z1997,Z1997⟩,⟨Z2779,Z6854,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),Z4620,Z7607,(R u65 Z447 65)⟩,⟨(R u32 Z1432 32),Z5427,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u10 Z2156 10),Z6362,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3018,(R Z6982 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u13 (R u10 Z677 10) 13),Z4920,Z7734,(R u13 (R u10 Z677 10) 13)⟩,⟨(R u32 Z1642 32),Z5606,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u13 Z2308 13),(R Z6556 u119 119),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3206,Z7098,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R Z7350 u89 89),(R u1 Z91 1)⟩,⟨(R u85 Z1070 85),Z5114,(R Z7829 u119 119),(R u85 Z1070 85)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5833,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2482 112),Z6766,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z289,Z3828,Z7534,Z289⟩,⟨(R u96 Z1245 96),Z5255,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),Z6092,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2807,(R (R Z6873 u52 52) u116 116),Z2807,Z2807⟩⟩,⟨⟨Z529,Z4767,(R Z7623 u119 119),Z529⟩,⟨(R u85 Z1507 85),Z5473,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2202,Z6398,Z2202,Z2202⟩,⟨(R Z3073 u52 52),(R Z7005 u119 119),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z749,Z4959,(R (R Z7754 u52 52) u116 116),Z749⟩,⟨(R u96 Z1658 96),Z5636,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2345 u77 77),Z6602,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7126 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3613,Z7372,Z161⟩,⟨Z1113,Z5139,Z7847,Z1113⟩,⟨Z1931,Z5869,Z1931,Z1931⟩,⟨(R u113 Z2558 113),Z6805,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z319,Z3864,(R (R (R Z7553 u52 52) u116 116) u119 119),Z319⟩,⟨Z1348,Z5280,Z1348,Z1348⟩,⟨(R u112 Z2073 112),Z6143,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2933 113),Z6898,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,Z4821,(R Z7697 u89 89),Z557⟩,⟨(R u96 Z1556 96),Z5524,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2230,Z6432,Z2230,Z2230⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7025 u52 52) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z883,Z5007,(R (R Z7776 u52 52) u116 116),Z883⟩,⟨Z1754,Z5697,Z1754,Z1754⟩,⟨(R u112 Z2377 112),Z6643,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3333,(R (R Z7146 u52 52) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3660,(R Z7394 u119 119),(R Z190 u67 67)⟩,⟨Z1139,Z5183,Z1139,Z1139⟩,⟨Z1962,Z5994,Z1962,Z1962⟩,⟨Z2749,(R Z6837 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z353,Z3883,(R Z7583 u89 89),Z353⟩,⟨Z1385,Z5342,Z1385,Z1385⟩,⟨Z2125,(R Z6252 u89 89),Z2125,Z2125⟩,⟨Z2989,(R (R Z6953 u52 52) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u13 Z620 13),Z4895,(R (R Z7714 u89 89) u119 119),(R u13 Z620 13)⟩,⟨(R u96 Z1599 96),Z5576,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2259 48),(R Z6514 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3157,(R (R Z7062 u52 52) u116 116),Z3157,Z3157⟩⟩,⟨⟨(R Z930 u81 81),Z5060,(R Z7793 u119 119),(R Z930 u81 81)⟩,⟨Z1796,Z5738,Z1796,Z1796⟩,⟨(R u48 Z2410 48),Z6680,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3394,(R Z7163 u119 119),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3449,Z7324,(R u65 Z30 65)⟩,⟨Z1016,Z5093,Z7817,Z1016⟩,⟨(R Z1865 u116 116),Z5800,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2468 48),(R Z6727 u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z263,Z3758,(R (R Z7518 u89 89) u119 119),Z263⟩,⟨(R u32 Z1218 32),Z5235,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,Z6064,Z2014,Z2014⟩,⟨Z2783,(R Z6859 u119 119),Z2783,Z2783⟩⟩,⟨⟨(R u10 Z475 10),Z4734,Z7611,(R u10 Z475 10)⟩,⟨(R u96 Z1446 96),Z5433,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2168,Z6372,Z2168,Z2168⟩,⟨Z3031,(R (R Z6988 u89 89) u119 119),Z3031,Z3031⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4927,Z7738,(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1646 96),Z5620,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u13 Z2314 13),Z6564,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3211,Z7102,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,Z7355,(R u1 Z101 1)⟩,⟨(R u85 Z1077 85),Z5118,(R (R Z7835 u52 52) u116 116),(R u85 Z1077 85)⟩,⟨Z1911,Z5848,Z1911,Z1911⟩,⟨(R u112 Z2487 112),Z6772,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z295,Z3832,Z7541,Z295⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5259,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z6114,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2861 u52 52),(R Z6880 u119 119),(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨(R Z533 u9 9),Z4774,(R Z7628 u119 119),(R Z533 u9 9)⟩,⟨(R u32 Z1521 32),Z5484,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2210,Z6410,Z2210,Z2210⟩,⟨(R Z3078 u52 52),(R Z7012 u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z773 u77 77),Z4983,(R (R Z7758 u52 52) u116 116),(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5645,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2349 48),(R Z6614 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7131 u52 52) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3617,(R Z7379 u119 119),(R Z165 u2 2)⟩,⟨Z1121,Z5144,Z1121,Z1121⟩,⟨Z1943,Z5879,Z1943,Z1943⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6811,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z326,Z3870,(R Z7557 u119 119),Z326⟩,⟨(R (R Z1356 u74 74) u89 89),Z5294,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2083,Z6150,Z2083,Z2083⟩,⟨Z2958,(R Z6921 u89 89),Z2958,Z2958⟩⟩,⟨⟨(R Z563 u67 67),Z4833,(R (R Z7701 u89 89) u119 119),(R Z563 u67 67)⟩,⟨(R u96 Z1560 96),Z5530,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2236,Z6442,Z2236,Z2236⟩,⟨Z3134,(R Z7031 u119 119),Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5028,Z7781,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1760,Z5704,Z1760,Z1760⟩,⟨(R u112 Z2387 112),Z6652,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3341,Z7151,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3666,Z7491,(R u1 Z195 1)⟩,⟨Z1167,Z5189,Z1167,Z1167⟩,⟨Z1971,(R (R Z6008 u52 52) u116 116),Z1971,Z1971⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6842 u52 52) u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z375,Z4124,Z7590,Z375⟩,⟨Z1404,Z5353,Z1404,Z1404⟩,⟨Z2133,(R (R Z6270 u52 52) u116 116),Z2133,Z2133⟩,⟨Z2993,Z6958,Z2993,Z2993⟩⟩,⟨⟨(R u13 Z627 13),Z4900,(R (R (R Z7718 u52 52) u89 89) u116 116),(R u13 Z627 13)⟩,⟨(R u96 Z1603 96),Z5581,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2273 112),(R Z6522 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3180,(R Z7084 u89 89),Z3180,Z3180⟩⟩,⟨⟨(R Z934 u81 81),Z5065,(R Z7799 u119 119),(R Z934 u81 81)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5746,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2430 112),(R Z6694 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3412,(R Z7167 u119 119),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3491,(R Z7328 u119 119),(R u65 Z64 65)⟩,⟨Z1023,Z5101,(R (R Z7821 u52 52) u116 116),Z1023⟩,⟨(R Z1869 u116 116),Z5811,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2474 112),(R Z6737 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3762,Z7524,(R Z270 u2 2)⟩,⟨(R u96 Z1229 96),Z5239,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2024 u119 119),Z6076,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u51 Z2792 51),Z6864,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4754,Z7615,(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1456 96),Z5437,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2183,(R (R Z6380 u52 52) u116 116),Z2183,Z2183⟩,⟨Z3041,Z6994,Z3041,Z3041⟩⟩,⟨⟨Z724,Z4933,(R (R Z7742 u52 52) u116 116),Z724⟩,⟨(R u96 Z1650 96),Z5624,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2329,Z6570,Z2329,Z2329⟩,⟨Z3235,(R Z7118 u89 89),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z141,Z3559,Z7361,Z141⟩,⟨(R u85 Z1084 85),Z5123,(R (R (R Z7839 u52 52) u116 116) u119 119),(R u85 Z1084 85)⟩,⟨Z1920,Z5854,Z1920,Z1920⟩,⟨(R u113 Z2515 113),Z6793,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z299,Z3849,Z7545,Z299⟩,⟨(R u10 Z1313 10),Z5263,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u48 Z2050 48),(R Z6128 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z6890 u89 89),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z539,Z4787,Z7632,Z539⟩,⟨(R u32 Z1532 32),Z5504,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2217,Z6420,Z2217,Z2217⟩,⟨Z3101,Z7017,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4987,(R Z7764 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5652,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2359 48),Z6624,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3319,Z7138,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z182,Z3632,(R (R (R Z7384 u52 52) u116 116) u119 119),Z182⟩,⟨(R u85 Z1127 85),Z5152,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1953,Z5954,Z1953,Z1953⟩,⟨(R u113 Z2712 113),Z6815,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z335,Z3874,(R Z7562 u119 119),Z335⟩,⟨Z1360,Z5303,Z1360,Z1360⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6158,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6927,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u10 Z569 10),Z4854,(R (R (R Z7706 u52 52) u89 89) u116 116),(R u10 Z569 10)⟩,⟨(R u32 Z1574 32),Z5543,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2242,(R Z6494 u89 89),Z2242,Z2242⟩,⟨Z3145,Z7036,Z3145,Z3145⟩⟩,⟨⟨Z921,Z5046,(R (R Z7785 u52 52) u116 116),Z921⟩,⟨Z1765,Z5712,Z1765,Z1765⟩,⟨Z2399,(R (R (R Z6660 u52 52) u116 116) u119 119),Z2399,Z2399⟩,⟨Z3375,Z7155,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3675,(R (R Z7495 u52 52) u116 116),(R u1 Z207 1)⟩,⟨Z1180,Z5198,Z1180,Z1180⟩,⟨Z1975,Z6022,Z1975,Z1975⟩,⟨Z2768,Z6846,Z2768,Z2768⟩⟩,⟨⟨Z380,Z4212,Z7595,Z380⟩,⟨(R Z1409 u89 89),Z5368,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2138,Z6284,Z2138,Z2138⟩,⟨Z2997,Z6963,Z2997,Z2997⟩⟩,⟨⟨(R u13 Z634 13),Z4905,(R (R (R Z7722 u52 52) u89 89) u116 116),(R u13 Z634 13)⟩,⟨(R u96 Z1607 96),Z5585,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2280 112),(R Z6532 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3189,Z7088,Z3189,Z3189⟩⟩,⟨⟨(R u51 Z946 51),Z5069,(R (R (R Z7804 u52 52) u116 116) u119 119),(R u51 Z946 51)⟩,⟨Z1822,Z5764,Z1822,Z1822⟩,⟨(R u112 Z2434 112),Z6704,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3424,Z7171,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3510,(R Z7346 u89 89),(R u65 Z71 65)⟩,⟨(R Z1038 u116 116),Z5107,Z7825,(R Z1038 u116 116)⟩,⟨Z1880,Z5815,Z1880,Z1880⟩,⟨(R u112 Z2478 112),(R (R Z6742 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z282,Z3816,Z7530,Z282⟩,⟨(R u96 Z1238 96),Z5243,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2028 u119 119),Z6084,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2796,(R (R Z6869 u52 52) u116 116),Z2796,Z2796⟩⟩,⟨⟨Z518,Z4758,(R (R (R Z7619 u52 52) u116 116) u119 119),Z518⟩,⟨(R u13 Z1476 13),Z5441,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R Z2187 u74 74),Z6390,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3049 u115 115),Z7001,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u13 Z738 13),Z4945,(R (R Z7748 u52 52) u116 116),(R u13 Z738 13)⟩,⟨(R u96 Z1654 96),Z5630,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2338,(R (R Z6580 u52 52) u116 116),Z2338,Z2338⟩,⟨(R Z3261 u119 119),(R (R (R Z7122 u52 52) u89 89) u116 116),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z150,Z3575,Z7365,Z150⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5128,(R Z7843 u119 119),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1925,Z5862,Z1925,Z1925⟩,⟨(R u113 Z2554 113),Z6799,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3860,Z7549,Z308⟩,⟨(R u10 Z1317 10),Z5267,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u112 Z2065 112),Z6138,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2921 113),Z6894,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z548,Z4805,(R (R (R Z7691 u52 52) u89 89) u116 116),Z548⟩,⟨(R u96 Z1546 96),Z5514,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2226,(R (R Z6426 u52 52) u116 116),Z2226,Z2226⟩,⟨Z3108,Z7021,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4998,(R Z7772 u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5677,Z1749,Z1749⟩,⟨(R u48 Z2363 48),(R (R Z6632 u52 52) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3326,Z7142,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z186,Z3641,(R Z7388 u119 119),Z186⟩,⟨(R u85 Z1131 85),Z5164,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1957,Z5974,Z1957,Z1957⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z6830 u89 89),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3878,(R Z7579 u89 89),(R Z347 u67 67)⟩,⟨Z1375,Z5307,Z1375,Z1375⟩,⟨Z2113,Z6238,Z2113,Z2113⟩,⟨Z2984,Z6949,Z2984,Z2984⟩⟩,⟨⟨(R Z613 u74 74),Z4863,(R Z7710 u89 89),(R Z613 u74 74)⟩,⟨(R u32 Z1579 32),Z5569,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2249 48),(R Z6506 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3153,Z7058,Z3153,Z3153⟩⟩,⟨⟨Z925,Z5053,Z7789,Z925⟩,⟨Z1774,Z5727,Z1774,Z1774⟩,⟨(R u48 Z2405 48),(R (R Z6668 u52 52) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3384,(R (R (R Z7159 u52 52) u116 116) u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3699,Z7499,(R u65 Z227 65)⟩,⟨Z1191,Z5211,Z1191,Z1191⟩,⟨Z1989,Z6032,Z1989,Z1989⟩,⟨Z2775,(R (R Z6850 u52 52) u116 116),Z2775,Z2775⟩⟩,⟨⟨Z401,Z4428,Z7600,Z401⟩,⟨(R u32 Z1425 32),Z5417,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u10 Z2146 10),Z6292,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3005,(R Z6967 u119 119),Z3005,Z3005⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4911,(R (R Z7727 u89 89) u119 119),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u32 Z1629 32),Z5592,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2287 112),(R (R Z6546 u52 52) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3201,Z7093,Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5075,(R Z7808 u119 119),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1844 u52 52),Z5784,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2456 48),Z6718,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3433,Z7312,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3445,Z7318,(R u65 Z21 65)⟩,⟨(R Z1013 u52 52),Z5087,(R Z7813 u119 119),(R Z1013 u52 52)⟩,⟨Z1853,Z5797,Z1853,Z1853⟩,⟨(R u48 Z2463 48),Z6724,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z256,Z3716,(R Z7515 u89 89),Z256⟩,⟨(R u32 Z1212 32),Z5224,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2004,(R Z6058 u89 89),Z2004,Z2004⟩,⟨Z2780,Z6855,Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4720,(R Z7608 u119 119),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u96 Z1440 96),Z5429,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,Z6364,Z2164,Z2164⟩,⟨(R u51 Z3019 51),(R Z6983 u89 89),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u13 (R u10 Z678 10) 13),Z4921,(R (R Z7735 u52 52) u116 116),(R u13 (R u10 Z678 10) 13)⟩,⟨(R u96 Z1643 96),Z5610,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u13 Z2310 13),Z6558,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3207,Z7099,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3533,(R Z7351 u89 89),(R u1 Z92 1)⟩,⟨(R u85 Z1071 85),Z5115,Z7831,(R u85 Z1071 85)⟩,⟨Z1899,Z5844,Z1899,Z1899⟩,⟨(R u112 Z2483 112),(R Z6768 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z292,Z3829,Z7536,Z292⟩,⟨Z1255,Z5256,Z1255,Z1255⟩,⟨(R u48 Z2038 48),Z6094,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,Z6876,Z2840,Z2840⟩⟩,⟨⟨Z530,Z4769,Z7624,Z530⟩,⟨(R (R Z1515 u77 77) u89 89),Z5476,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2203,Z6400,Z2203,Z2203⟩,⟨(R Z3074 u52 52),Z7006,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z767,Z4979,(R (R (R Z7755 u52 52) u116 116) u119 119),Z767⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5637,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2346 u77 77),(R (R Z6606 u52 52) u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7128,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3614,(R Z7373 u119 119),(R Z162 u2 2)⟩,⟨Z1114,Z5140,(R Z7850 u119 119),Z1114⟩,⟨Z1932,Z5870,Z1932,Z1932⟩,⟨(R Z2574 u116 116),(R Z6807 u89 89),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z320,Z3866,(R (R Z7554 u52 52) u116 116),Z320⟩,⟨Z1351,Z5281,Z1351,Z1351⟩,⟨(R u112 Z2074 112),Z6144,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2936 113),Z6899,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z559 u67 67),Z4826,(R Z7698 u89 89),(R Z559 u67 67)⟩,⟨(R u96 Z1557 96),Z5526,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2231,(R Z6434 u119 119),Z2231,Z2231⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7026 u52 52) u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z894,Z5014,Z7777,Z894⟩,⟨Z1755,Z5700,Z1755,Z1755⟩,⟨(R u112 Z2378 112),Z6644,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3335,Z7147,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3661,Z7396,(R Z191 u67 67)⟩,⟨Z1140,Z5184,Z1140,Z1140⟩,⟨Z1967,Z5998,Z1967,Z1967⟩,⟨Z2750,Z6839,Z2750,Z2750⟩⟩,⟨⟨Z354,Z3884,(R (R Z7584 u89 89) u119 119),Z354⟩,⟨Z1394,Z5343,Z1394,Z1394⟩,⟨Z2128,Z6254,Z2128,Z2128⟩,⟨Z2990,(R Z6955 u119 119),Z2990,Z2990⟩⟩,⟨⟨(R u13 Z621 13),Z4896,(R Z7715 u89 89),(R u13 Z621 13)⟩,⟨(R u96 Z1600 96),Z5577,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2260 48),(R Z6516 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,Z7063,Z3158,Z3158⟩⟩,⟨⟨(R Z931 u81 81),Z5062,Z7794,(R Z931 u81 81)⟩,⟨(R Z1812 u115 115),Z5743,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2411 48),Z6684,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3395,Z7164,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3465,Z7325,(R u65 Z32 65)⟩,⟨Z1017,Z5095,(R (R Z7818 u52 52) u116 116),Z1017⟩,⟨Z1866,Z5801,Z1866,Z1866⟩,⟨(R u48 Z2471 48),Z6732,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z267,Z3759,(R Z7520 u89 89),Z267⟩,⟨(R u32 Z1219 32),Z5236,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,Z6066,Z2016,Z2016⟩,⟨Z2784,Z6860,Z2784,Z2784⟩⟩,⟨⟨(R u10 Z478 10),Z4741,(R (R Z7612 u52 52) u116 116),(R u10 Z478 10)⟩,⟨(R u96 Z1450 96),Z5434,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,Z6374,Z2170,Z2170⟩,⟨Z3032,(R Z6990 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4928,Z7739,(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1647 96),Z5621,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u13 Z2315 13),Z6566,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3222,Z7104,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3553,(R (R Z7356 u52 52) u116 116),(R u1 Z102 1)⟩,⟨(R u85 Z1078 85),Z5119,(R (R Z7836 u52 52) u116 116),(R u85 Z1078 85)⟩,⟨Z1912,Z5849,Z1912,Z1912⟩,⟨(R u113 Z2507 113),(R (R Z6773 u52 52) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z296,Z3842,(R Z7542 u119 119),Z296⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5260,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6118,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2864,Z6883,Z2864,Z2864⟩⟩,⟨⟨(R Z534 u9 9),Z4775,(R Z7629 u119 119),(R Z534 u9 9)⟩,⟨(R u32 Z1522 32),Z5487,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2211,Z6412,Z2211,Z2211⟩,⟨Z3081,Z7013,Z3081,Z3081⟩⟩,⟨⟨(R Z774 u77 77),Z4984,(R Z7759 u119 119),(R Z774 u77 77)⟩,⟨Z1712,Z5646,Z1712,Z1712⟩,⟨(R u48 Z2350 48),(R Z6616 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7133 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z179,Z3618,Z7380,Z179⟩,⟨(R u85 Z1122 85),Z5145,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1946,Z5946,Z1946,Z1946⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z6812 u52 52) u116 116),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z329,Z3871,Z7559,Z329⟩,⟨(R (R Z1357 u74 74) u89 89),Z5298,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2084,Z6152,Z2084,Z2084⟩,⟨Z2959,Z6922,Z2959,Z2959⟩⟩,⟨⟨(R Z564 u67 67),Z4834,(R Z7702 u89 89),(R Z564 u67 67)⟩,⟨(R u96 Z1561 96),Z5537,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2237,Z6444,Z2237,Z2237⟩,⟨Z3135,(R Z7032 u119 119),Z3135,Z3135⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5037,(R (R Z7782 u52 52) u116 116),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1761,Z5705,Z1761,Z1761⟩,⟨(R u112 Z2388 112),(R (R Z6654 u52 52) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3351,(R (R Z7152 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3668,Z7492,(R u13 (R u1 Z199 1) 13)⟩,⟨(R Z1174 u21 21),Z5192,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1972,Z6010,Z1972,Z1972⟩,⟨(R (R Z2759 u50 50) u53 53),Z6843,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z377,Z4148,(R (R Z7591 u52 52) u116 116),Z377⟩,⟨Z1406,Z5355,Z1406,Z1406⟩,⟨Z2134,(R (R Z6272 u52 52) u116 116),Z2134,Z2134⟩,⟨Z2994,(R Z6960 u89 89),Z2994,Z2994⟩⟩,⟨⟨(R u13 Z628 13),Z4901,(R (R (R (R Z7719 u52 52) u89 89) u116 116) u119 119),(R u13 Z628 13)⟩,⟨(R u96 Z1604 96),Z5582,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2274 112),(R Z6524 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3181,Z7085,Z3181,Z3181⟩⟩,⟨⟨Z936,Z5066,Z7801,Z936⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,⟨(R u112 Z2431 112),(R Z6696 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3417,(R Z7168 u119 119),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3493,Z7330,(R u65 Z65 65)⟩,⟨Z1027,Z5104,(R (R Z7822 u52 52) u116 116),Z1027⟩,⟨(R Z1870 u116 116),Z5812,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2475 112),Z6738,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3763,(R (R Z7525 u52 52) u116 116),(R Z272 u2 2)⟩,⟨(R u96 Z1232 96),Z5240,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,(R (R Z6078 u52 52) u116 116),Z2025,Z2025⟩,⟨(R u51 Z2793 51),(R Z6865 u119 119),(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4755,Z7616,(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1457 96),Z5438,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2184 u74 74),Z6382,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3044,(R (R Z6995 u52 52) u116 116),Z3044,Z3044⟩⟩,⟨⟨(R u13 Z735 13),Z4939,Z7743,(R u13 Z735 13)⟩,⟨(R u96 Z1651 96),Z5625,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2332,Z6571,Z2332,Z2332⟩,⟨Z3236,(R Z7119 u89 89),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z146,Z3560,Z7362,Z146⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5125,(R (R Z7840 u52 52) u116 116),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1922,Z5857,Z1922,Z1922⟩,⟨(R u113 Z2516 113),(R Z6795 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z3854,(R (R Z7546 u52 52) u116 116),Z300⟩,⟨Z1314,Z5264,Z1314,Z1314⟩,⟨(R u112 Z2058 112),Z6130,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2888 u116 116) u119 119),Z6891,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z541,Z4792,(R Z7688 u89 89),Z541⟩,⟨(R u32 Z1533 32),Z5505,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2218,Z6422,Z2218,Z2218⟩,⟨(R Z3103 u116 116),(R Z7018 u119 119),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4989,Z7769,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5658,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2360 48),Z6626,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3321,(R (R Z7139 u52 52) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z183,Z3635,(R (R Z7385 u52 52) u116 116),Z183⟩,⟨(R u85 Z1128 85),Z5158,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1954,Z5955,Z1954,Z1954⟩,⟨(R u113 Z2713 113),Z6816,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z336,Z3875,(R Z7563 u119 119),Z336⟩,⟨Z1363,Z5304,Z1363,Z1363⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6162,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2978,(R Z6928 u119 119),Z2978,Z2978⟩⟩,⟨⟨Z590,Z4860,(R Z7707 u89 89),Z590⟩,⟨(R u32 Z1575 32),Z5555,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2243 48),(R Z6496 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3146,Z7054,Z3146,Z3146⟩⟩,⟨⟨Z922,Z5048,(R (R Z7786 u52 52) u116 116),Z922⟩,⟨Z1770,Z5715,Z1770,Z1770⟩,⟨(R u48 Z2402 48),(R (R Z6662 u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3376,Z7156,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z3677,Z7496,(R u13 (R u1 Z212 1) 13)⟩,⟨(R u85 Z1185 85),Z5202,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1976,Z6026,Z1976,Z1976⟩,⟨Z2769,Z6847,Z2769,Z2769⟩⟩,⟨⟨Z386,Z4236,Z7596,Z386⟩,⟨Z1411,Z5375,Z1411,Z1411⟩,⟨Z2141,Z6287,Z2141,Z2141⟩,⟨Z2998,Z6964,Z2998,Z2998⟩⟩,⟨⟨(R u13 Z638 13),Z4906,(R (R Z7723 u89 89) u119 119),(R u13 Z638 13)⟩,⟨(R u96 Z1608 96),Z5586,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2281 112),Z6534,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3190,(R (R Z7089 u52 52) u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u51 Z956 51),Z5070,(R (R Z7805 u52 52) u116 116),(R u51 Z956 51)⟩,⟨(R Z1839 u52 52),Z5767,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2435 112),Z6706,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3425,Z7307,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3512,(R (R (R Z7347 u52 52) u89 89) u116 116),(R Z87 u74 74)⟩,⟨(R Z1039 u116 116),Z5108,Z7826,(R Z1039 u116 116)⟩,⟨(R Z1893 u33 33),Z5816,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u112 Z2479 112),(R Z6744 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z283,Z3823,Z7531,Z283⟩,⟨(R u96 Z1241 96),Z5247,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2029 u119 119),(R Z6086 u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2797,(R (R (R Z6870 u52 52) u116 116) u119 119),Z2797,Z2797⟩⟩,⟨⟨Z519,Z4760,(R (R Z7620 u52 52) u116 116),Z519⟩,⟨(R u13 Z1482 13),Z5442,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R Z2188 u74 74),Z6392,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3050 u115 115),Z7002,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u13 Z739 13),Z4946,(R Z7750 u119 119),(R u13 Z739 13)⟩,⟨(R u96 Z1655 96),Z5632,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2342,(R Z6586 u119 119),Z2342,Z2342⟩,⟨(R Z3262 u119 119),(R Z7123 u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z158,Z3577,(R Z7366 u119 119),Z158⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5133,(R Z7844 u119 119),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z1927,Z5864,Z1927,Z1927⟩,⟨(R u113 Z2555 113),(R (R Z6800 u52 52) u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z3861,Z7550,Z309⟩,⟨(R u10 Z1324 10),Z5269,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u112 Z2067 112),Z6140,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2924 113),(R (R Z6895 u52 52) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z550,Z4814,(R Z7692 u89 89),Z550⟩,⟨(R u96 Z1547 96),Z5516,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2227,(R (R Z6427 u52 52) u116 116),Z2227,Z2227⟩,⟨Z3109,(R (R Z7022 u52 52) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4999,Z7773,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1750,Z5679,Z1750,Z1750⟩,⟨(R u48 Z2364 48),Z6636,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3327,Z7143,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z187,Z3651,Z7391,Z187⟩,⟨Z1133,Z5167,Z1133,Z1133⟩,⟨Z1958,Z5978,Z1958,Z1958⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z6831 u89 89),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3879,(R Z7580 u89 89),(R Z348 u67 67)⟩,⟨Z1376,Z5309,Z1376,Z1376⟩,⟨Z2116,Z6242,Z2116,Z2116⟩,⟨Z2985,Z6950,Z2985,Z2985⟩⟩,⟨⟨(R Z614 u74 74),Z4868,(R Z7711 u89 89),(R Z614 u74 74)⟩,⟨(R u32 Z1580 32),Z5570,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2253 48),(R Z6508 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3154,Z7059,Z3154,Z3154⟩⟩,⟨⟨Z926,Z5054,Z7790,Z926⟩,⟨(R u51 Z1775 51),Z5730,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2406 48),(R (R Z6670 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,(R (R Z7160 u52 52) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3701,Z7500,(R u85 (R u65 Z232 65) 85)⟩,⟨(R Z1199 u119 119),Z5213,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1990,Z6038,Z1990,Z1990⟩,⟨Z2776,Z6851,Z2776,Z2776⟩⟩,⟨⟨Z403,Z4440,Z7602,Z403⟩,⟨(R u32 Z1426 32),Z5418,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u10 Z2151 10),Z6350,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z3006,Z6968,Z3006,Z3006⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4913,(R (R Z7728 u89 89) u119 119),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u32 Z1632 32),Z5597,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2295,(R (R Z6548 u52 52) u116 116),Z2295,Z2295⟩,⟨Z3202,Z7094,Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5076,Z7809,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1845,Z5785,Z1845,Z1845⟩,⟨(R u48 Z2457 48),(R Z6720 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3434,Z7313,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39408 ok39408)
