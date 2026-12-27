import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s38928 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 3490121) (lf 1126008766681628684) (lf 2113570)) (node (lf 32439284441139) (lf 9150395792063801491480) (lf 7748524321546269409330) (lf 32439284441139)) (node (lf 14966972615) (lf 9371765739143089799212) (lf 14966972615) (lf 14966972615)) (node (lf 16980418733) (lf 91270269943828) (lf 16980418733) (lf 16980418733))) (node (node (lf 1252047977422454807) (lf 3424633) (lf 1126015363751493646) (lf 1252047977422454807)) (node (lf 9076653868811560468630) (lf 9371720694350722990108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907479) (lf 9150503893848021368884) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204310421687) (lf 801732003941990438) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 104464343359638) (lf 1144026463994478627) (lf 945838390623027222) (lf 104464343359638)) (node (lf 8523341883) (lf 6641602572536254922782) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051474) (lf 9150666026733141884986) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056881) (lf 747672307484442632) (lf 1056881) (lf 1056881))) (node (node (lf 97318121808009) (lf 7527172381168909221904) (lf 1126007667169984538) (lf 97318121808009)) (node (lf 1035945575865450695) (lf 8043591156435308150824) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1810641) (lf 945844441561317384) (lf 1810641) (lf 1810641)) (node (lf 3473695) (lf 90162369511436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 109962438246537) (lf 3277139) (lf 137447140917262) (lf 109962438246537)) (node (lf 29140480991253) (lf 7600959361861928157208) (lf 9224317900536851087428) (lf 29140480991253)) (node (lf 14027432137) (lf 7896125292435443646508) (lf 14027432137) (lf 14027432137)) (node (lf 17114456239) (lf 88520752578582) (lf 17114456239) (lf 17114456239))) (node (node (lf 48932092846101) (lf 3383707) (lf 97859890528276) (lf 48932092846101)) (node (lf 12416622761) (lf 9297969746852769595420) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 9372080995515052818484) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186360) (lf 882803392157089842) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 417827) (lf 7822104113566684741648) (lf 8560036930209727168534) (lf 417827)) (node (lf 17114325151) (lf 7896026205547059920926) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 7896161338824648720460) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 6567716504954852261896) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 6715317487938654404632) (lf 9076545771971115532324) (lf 1417261)) (node (lf 57730333745221) (lf 7600959370658021179432) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 91262015512588) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 135247849226252) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1216014782356914191) (lf 3539297) (lf 135247849275406) (lf 1216014782356914191)) (node (lf 1499191) (lf 6346391615862070296604) (lf 1499191) (lf 1499191)) (node (lf 133055269994707) (lf 7822230230848925761582) (lf 133055269994707) (lf 133055269994707)) (node (lf 16577880275) (lf 97859890585626) (lf 16577880275) (lf 16577880275))) (node (node (lf 1270046982769180699) (lf 711654505380560924) (lf 882796790993436692) (lf 1270046982769180699)) (node (lf 138001394393267) (lf 8855274910680699322396) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385289) (lf 8043708257722201391158) (lf 5973385289) (lf 5973385289)) (node (lf 139105067229403) (lf 1157540566109143108) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1324087979945549858) (lf 6862900443329807499280) (lf 9224263832052555104278) (lf 1324087979945549858)) (node (lf 1548465) (lf 8043699237328807100446) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 9372081013107238862932) (lf 8523604055) (lf 8523604055)) (node (lf 3408145) (lf 7305649318299359805448) (lf 3408145) (lf 3408145))) (node (node (lf 34637770711055) (lf 7379454317788934766616) (lf 9224263839749136498724) (lf 34637770711055)) (node (lf 119310502109321) (lf 9371909852132142661672) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 135250735710220) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 127550328356876) (lf 3359031) (lf 3359031)))) (node (node (node (lf 936845490254913672) (lf 3457393) (lf 1125991174495322126) (lf 936845490254913672)) (node (lf 101717107859607) (lf 6715371533333206204444) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573217476) (lf 7822239241346715402292) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827109511223) (lf 747687706754334756) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120958896832669) (lf 1134993975837745182) (lf 1126007667169984532) (lf 120958896832669)) (node (lf 8389107757) (lf 8043735265026314502172) (lf 8389107757) (lf 8389107757)) (node (lf 9150562459341049888920) (lf 7822338323837052616762) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980353213) (lf 1157562557281550418) (lf 16980353213) (lf 16980353213))) (node (node (lf 57727112241161) (lf 9150359758868735950864) (lf 882796790993436698) (lf 57727112241161)) (node (lf 178126521466949) (lf 7527046293573482151976) (lf 178126521466949) (lf 178126521466949)) (node (lf 778329) (lf 88519812939784) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 9076599799773481287688) (lf 3473689) (lf 3473689))) (node (node (lf 3288703017) (lf 6641611576436974796824) (lf 9224254833649393369126) (lf 3288703017)) (node (lf 5436448837) (lf 7379508371979579588652) (lf 5436448837) (lf 5436448837)) (node (lf 136905372803241) (lf 141299189956622) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522881) (lf 1107976775717404684) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 40134926016521) (lf 3244363) (lf 1108013059601661964) (lf 40134926016521)) (node (lf 1378133375436873762) (lf 7527091320773662916632) (lf 8560235103986494619698) (lf 1378133375436873762)) (node (lf 5436465225) (lf 8043618180232095678508) (lf 5436465225) (lf 5436465225)) (node (lf 138554573095084) (lf 107762944606228) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 118208171548823) (lf 3187075) (lf 82465117093908) (lf 118208171548823)) (node (lf 3825655833) (lf 7600842270470639566876) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 8043735278220454035508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372063017957968363734) (lf 1157532867514368038) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 999903581619609750) (lf 1135024762163740707) (lf 6125057705276382412822) (lf 999903581619609750)) (node (lf 4228243487) (lf 8043555122140730982430) (lf 4228243487) (lf 4228243487)) (node (lf 137453719216338) (lf 9372062984415078187066) (lf 137453719216338) (lf 137453719216338)) (node (lf 2105585) (lf 1107960283042791432) (lf 2105585) (lf 2105585))) (node (node (lf 128105521160329) (lf 7600977371862391160848) (lf 1126008766681628698) (lf 128105521160329)) (node (lf 126458200178887) (lf 7379517376979811090472) (lf 126458200178887) (lf 126458200178887)) (node (lf 2105561) (lf 1157552656710696968) (lf 2105561) (lf 2105561)) (node (lf 3195173) (lf 115454223958028) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42333143965709) (lf 3359063) (lf 882787994900283406) (lf 42333143965709)) (node (lf 33538661720085) (lf 9371846792941266337816) (lf 8560235114981610897478) (lf 33538661720085)) (node (lf 14027399313) (lf 7822347323339725979692) (lf 14027399313) (lf 14027399313)) (node (lf 139654084542638) (lf 801729254424723478) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 84628054252200188107210760) (lf 3506559) (lf 127550328356884) (lf 84628054252200188107210760)) (node (lf 16711622825) (lf 7527091322972686172188) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068439) (lf 7896044233139708969014) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056315) (lf 1044932980890206258) (lf 2056315) (lf 2056315))) (node (node (lf 1315079681179164706) (lf 6198808649475800924176) (lf 7748434234160559046678) (lf 1315079681179164706)) (node (lf 499769) (lf 7527109338470707314718) (lf 499769) (lf 499769)) (node (lf 14832853149) (lf 8043744298613848326220) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 9224047651573859532808) (lf 3514795) (lf 3514795))) (node (node (lf 1351112876781576228) (lf 7822122132363240767512) (lf 7748434241857140441124) (lf 1351112876781576228)) (node (lf 99135754527527676485861384) (lf 9371846801737359360040) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 97867339808780) (lf 15369543845) (lf 15369543845)) (node (lf 3359023) (lf 801723200399654924) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9346855575561) (lf 3260771) (lf 882795691481792526) (lf 9346855575561)) (node (lf 30239992635415) (lf 6862900449926877265948) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820755) (lf 8043618181331607306286) (lf 6241820755) (lf 6241820755)) (node (lf 16309182643) (lf 107762944606234) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944730714125) (lf 981870486713819164) (lf 1107976775717404692) (lf 15944730714125)) (node (lf 16845889723) (lf 8043681221830785957916) (lf 16845889723) (lf 16845889723)) (node (lf 5973286937) (lf 8043744286519220420662) (lf 5973286937) (lf 5973286937)) (node (lf 140204578660539) (lf 1107993268392067105) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1035927981531660455) (lf 6641584550441164013584) (lf 9076843001849941131286) (lf 1035927981531660455)) (node (lf 1515681) (lf 9371900839435329765406) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 9372026973210245202010) (lf 8523603999) (lf 8523603999)) (node (lf 3522833) (lf 9224110701968642834440) (lf 3522833) (lf 3522833))) (node (node (lf 11879702695) (lf 7895963151853741735960) (lf 9224416962136467374116) (lf 11879702695)) (node (lf 7969930299079227113608) (lf 9372026945722454507560) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621361844068098120) (lf 10804690958) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522871) (lf 801730896981164044) (lf 3522871) (lf 3522871)))) (node (node (node (lf 46732801155093) (lf 3178869) (lf 1044932977064558606) (lf 46732801155093)) (node (lf 105015642841239) (lf 7822176177757792567324) (lf 105015642841239) (lf 105015642841239)) (node (lf 120960574963908) (lf 7822257255745224917044) (lf 120960574963908) (lf 120960574963908)) (node (lf 1684415537923153974) (lf 801730902282879012) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 17044242358287) (lf 981879282806915107) (lf 1126008766681628692) (lf 17044242358287)) (node (lf 12685107357) (lf 8855419025868775440412) (lf 12685107357) (lf 12685107357)) (node (lf 8255152219) (lf 8043708259921224646714) (lf 8255152219) (lf 8255152219)) (node (lf 115457138711704186634616894) (lf 675614712372756488) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 89462576903014139050622984) (lf 7379508356586416799760) (lf 1107976775717404698) (lf 89462576903014139050622984)) (node (lf 116561924391109) (lf 9371720700947792756776) (lf 116561924391109) (lf 116561924391109)) (node (lf 761889) (lf 141296371138568) (lf 761889) (lf 761889)) (node (lf 3244315) (lf 7748524298456525225992) (lf 3244315) (lf 3244315))) (node (node (lf 7583703081) (lf 7527055291976643887128) (lf 9224263840848648126502) (lf 7583703081)) (node (lf 6241755149) (lf 7896017206044386557996) (lf 6241755149) (lf 6241755149)) (node (lf 9150666052579048063144) (lf 127554154201102) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227973) (lf 945853783786012684) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1188989886728896521) (lf 3391821) (lf 90162369560590) (lf 1188989886728896521)) (node (lf 133603213631667) (lf 9371765728147973521432) (lf 9224416969833048768562) (lf 133603213631667)) (node (lf 5436448785) (lf 7600959372857044434988) (lf 5436448785) (lf 5436448785)) (node (lf 17114734823) (lf 115459526115348) (lf 17114734823) (lf 17114734823))) (node (node (lf 117658348617879) (lf 3375485) (lf 882787994900283412) (lf 117658348617879)) (node (lf 8120639541) (lf 7379508363183486566428) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 9371900851529957670964) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372063017957162926262) (lf 945847189870624806) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270361) (lf 1135026961187029027) (lf 7748371183765775745046) (lf 270361)) (node (lf 12819325103) (lf 6862999530218191224862) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 9298140907827865796680) (lf 6241869901) (lf 6241869901)) (node (lf 3219847) (lf 747672307484491784) (lf 3219847) (lf 3219847))) (node (node (lf 8560118005452542083208) (lf 9371873810140984098832) (lf 1108013059601661978) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 9150404808059149271080) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445732885817342951584) (lf 17247092748) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162407) (lf 1744994316) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1207006483456327693) (lf 3539291) (lf 1125982378402168846) (lf 1207006483456327693)) (node (lf 101716973740197) (lf 7822347312344609701912) (lf 9224416980828165046342) (lf 101716973740197)) (node (lf 1522266157846528083) (lf 8043744281021662281772) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1657395039200477232) (lf 945844442500841494) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 972865490711134344) (lf 711647908310794256) (lf 801730896981164052) (lf 972865490711134344)) (node (lf 34638576115739) (lf 9150404801462079504412) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076770979996205891734) (lf 7822320307239519846454) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732002907) (lf 1157562555134066738) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1026919682631073957) (lf 6862891436130552741904) (lf 7305793441184017317910) (lf 1026919682631073957)) (node (lf 1056817) (lf 8043618172535514284062) (lf 1056817) (lf 1056817)) (node (lf 14832738461) (lf 9372026965513663807564) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 882780298318921736) (lf 3326217) (lf 3326217))) (node (node (lf 1450157) (lf 6198817661073102192664) (lf 7305793448880598712356) (lf 1450157)) (node (lf 110514274869385) (lf 8043699242826365239336) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 108862456250380) (lf 15638257831) (lf 15638257831)) (node (lf 3506479) (lf 1044917583901540364) (lf 3506479) (lf 3506479)))) (node (node (node (lf 26939175837705) (lf 3211625) (lf 1107975676205760526) (lf 26939175837705)) (node (lf 65424633159703) (lf 7895918118056491204636) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 8043708253324154880046) (lf 48933972254741) (lf 48933972254741)) (node (lf 8120868917) (lf 127554154201114) (lf 8120868917) (lf 8120868917))) (node (node (lf 51129237069837) (lf 783713199668355102) (lf 945853783786012692) (lf 51129237069837)) (node (lf 4094124085) (lf 8043699236229295472668) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 9371927874227233570870) (lf 16711885015) (lf 16711885015)) (node (lf 1135045111048782010) (lf 945864784204152902) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1384489) (lf 6420241635954756255760) (lf 801730896981164058) (lf 1384489)) (node (lf 2105505) (lf 9298140884738121613342) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 9372063014101892137072) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 7748380183268449107976) (lf 3211543) (lf 3211543))) (node (node (lf 1433767) (lf 6715389545532692463640) (lf 7748434242956652068902) (lf 1433767)) (node (lf 7181295693) (lf 6641611587432091074604) (lf 7181295693) (lf 7181295693)) (node (lf 136905372803303) (lf 90162369667086) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 1044925280483049484) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1243039680132481045) (lf 3342709) (lf 945863679390810126) (lf 1243039680132481045)) (node (lf 105015642742935) (lf 6715389547731715719196) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254343) (lf 7527172400960118521908) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775538391) (lf 945846087204503585) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 52228882915343) (lf 981884780365135907) (lf 1108013059601661972) (lf 52228882915343)) (node (lf 16980091061) (lf 9372026939125384740892) (lf 16980091061) (lf 16980091061)) (node (lf 6376087579) (lf 8043735281518988918842) (lf 6376087579) (lf 6376087579)) (node (lf 17114816735) (lf 882780298318807048) (lf 17114816735) (lf 17114816735))) (node (node (lf 97318121824421) (lf 7527091316375616405520) (lf 945853783786012698) (lf 97318121824421)) (node (lf 1630279) (lf 7822203205952626606120) (lf 1630279) (lf 1630279)) (node (lf 663585) (lf 747672307484598280) (lf 663585) (lf 663585)) (node (lf 3391773) (lf 8560235080896750436360) (lf 3391773) (lf 3391773))) (node (node (lf 11879702673) (lf 6715425574329711493144) (lf 9076843010646034153510) (lf 11879702673)) (node (lf 120960239378628) (lf 9371756731943835041836) (lf 120960239378628) (lf 120960239378628)) (node (lf 9150666052578913616040) (lf 137449758998542) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162439) (lf 891820483057057804) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 110512261177481) (lf 3490127) (lf 108856348934158) (lf 110512261177481)) (node (lf 133053390684339) (lf 7896044216647034552344) (lf 9076689904751377694788) (lf 133053390684339)) (node (lf 14027448525) (lf 8855337969871575646252) (lf 14027448525) (lf 14027448525)) (node (lf 17114734767) (lf 141302814277652) (lf 17114734767) (lf 17114734767))) (node (node (lf 1253401) (lf 3473789) (lf 1107967979624251412) (lf 1253401)) (node (lf 12416639157) (lf 7896017197248293535772) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 9371927873127721943092) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147481) (lf 1107976778603741222) (lf 8121147481) (lf 8121147481))) (node (node (lf 1319065) (lf 5829855753602429288464) (lf 6567788570245471715350) (lf 1319065)) (node (lf 12819292319) (lf 6863008537417445982238) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 9298276015816687157320) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 1044909887320129544) (lf 3285391) (lf 3285391))) (node (node (lf 1433773) (lf 6198808653873847435288) (lf 7231871364596804927524) (lf 1433773)) (node (lf 57730333745223) (lf 9150422822457658785832) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990885) (lf 10804740108) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 107756703088652) (lf 3326247) (lf 3326247)))) (node (node (node (lf 43432789811215) (lf 3440993) (lf 107756703137806) (lf 43432789811215)) (node (lf 103366442524850) (lf 8043744270026546003992) (lf 9224480037820018114642) (lf 103366442524850)) (node (lf 120410953392339) (lf 9372080991117006307372) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974481) (lf 1157560354231730198) (lf 1974481) (lf 1974481))) (node (node (lf 32437673631771) (lf 981863889644052496) (lf 1044925280483049492) (lf 32437673631771)) (node (lf 11585104751533025091634) (lf 7527109337371195686940) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973401685) (lf 7822338321638029361206) (lf 5973401685) (lf 5973401685)) (node (lf 13946306040904549089338) (lf 1157533969039278148) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1368103) (lf 8043483056850111528976) (lf 9224254824853300346902) (lf 1368103)) (node (lf 1564849) (lf 9371783745845017919518) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 9371927887421373104206) (lf 6376087631) (lf 6376087631)) (node (lf 3260685) (lf 1125974681820807176) (lf 3260685) (lf 3260685))) (node (node (lf 11879686309) (lf 6346436649659320827928) (lf 9224254832549881741348) (lf 11879686309)) (node (lf 119310502125705) (lf 7896161319033439420456) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 127550328414220) (lf 16577781959) (lf 16577781959)) (node (lf 3277107) (lf 91262015455244) (lf 3277107) (lf 3277107)))) (node (node (node (lf 82209907429036952849055752) (lf 3285391) (lf 891803990382395406) (lf 82209907429036952849055752)) (node (lf 93696104730988573316399126) (lf 9297870667660967264284) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704818709) (lf 6863008549512073887796) (lf 5704818709) (lf 5704818709)) (node (lf 204517216518196) (lf 137449758998554) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 85837127663781805736280076) (lf 927828389891694622) (lf 891820483057057812) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 8043708243428550230044) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 8043681238323460374586) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227422780) (lf 1044950573076250706) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 26940786663433) (lf 7600833256674315042832) (lf 1044925280483049498) (lf 26940786663433)) (node (lf 1459212463857270853) (lf 9372080983420424912926) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587343) (lf 10805583884) (lf 17114587343) (lf 17114587343)) (node (lf 3326231) (lf 7231925392399170682888) (lf 3326231) (lf 3326231))) (node (node (lf 3288719405) (lf 7822194189957278826520) (lf 7305793449980110340134) (lf 3288719405)) (node (lf 181426532761676) (lf 7822203208151649861676) (lf 181426532761676) (lf 181426532761676)) (node (lf 136904835899593) (lf 91270269943822) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408193) (lf 882796790993436684) (lf 3408193) (lf 3408193)))) (node (node (node (lf 47830836387863) (lf 3277175) (lf 1044943972181000206) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 7822194192156302082076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 9150485879449511854132) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672183) (lf 1157552658589745188) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664234464075638292494) (lf 1144016568389681187) (lf 747680004065935382) (lf 86441664234464075638292494)) (node (lf 9298010295745849426076) (lf 6862945487022662680606) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8255135771) (lf 8855419042361449857082) (lf 8255135771) (lf 8255135771)) (node (lf 2105473) (lf 1125974681820692488) (lf 2105473) (lf 2105473))) (node (node (lf 97318121824393) (lf 7600896307069098344464) (lf 891820483057057818) (lf 97318121824393)) (node (lf 179226167279687) (lf 7527082322370501181480) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827025) (lf 882794046778015752) (lf 1827025) (lf 1827025)) (node (lf 3522845) (lf 9224416946743304585224) (lf 3522845) (lf 3522845))) (node (node (lf 11879653521) (lf 7600869289869380583448) (lf 7748515314347014651954) (lf 11879653521)) (node (lf 5302181903) (lf 7822239236948668891180) (lf 5302181903) (lf 5302181903)) (node (lf 16980517069) (lf 10804740116) (lf 16980517069) (lf 16980517069)) (node (lf 3293511) (lf 1126007667169984524) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 1122313) (lf 3539273) (lf 1044950569250865164) (lf 1122313)) (node (lf 11289668611578937106466) (lf 9297969744653746339864) (lf 8560181060790966075442) (lf 11289668611578937106466)) (node (lf 122059751022790) (lf 7379535393577343860780) (lf 122059751022790) (lf 122059751022790)) (node (lf 15369609389) (lf 97867339808788) (lf 15369609389) (lf 15369609389))) (node (node (lf 1252047979033067543) (lf 3449251) (lf 1108013059601661966) (lf 1252047979033067543)) (node (lf 1515577) (lf 6641611578635998052380) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 9371864822732938641460) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 1157522971909570598) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 122056529404054) (lf 981897974504865827) (lf 1044917583901573142) (lf 122056529404054)) (node (lf 4228309039) (lf 6715389548831227346974) (lf 4228309039) (lf 4228309039)) (node (lf 122060556427474) (lf 9298239979323086733370) (lf 122060556427474) (lf 122060556427474)) (node (lf 2105599) (lf 801715503818194952) (lf 2105599) (lf 2105599))) (node (node (lf 128104984289445) (lf 7600959357463881646096) (lf 945864778902454298) (lf 128104984289445)) (node (lf 117661570236615) (lf 9150395800859894513704) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105565) (lf 1157540562082611208) (lf 2105565) (lf 2105565)) (node (lf 3490079) (lf 91262015356940) (lf 3490079) (lf 3490079)))) (node (node (node (lf 109962438312073) (lf 3293523) (lf 738672804676943886) (lf 109962438312073)) (node (lf 3557187621) (lf 7822320290746845429784) (lf 9076843027138708570180) (lf 3557187621)) (node (lf 16174948557) (lf 8043699245025388494892) (lf 16174948557) (lf 16174948557)) (node (lf 139654084739278) (lf 738678859641421846) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 84626873552489231146975240) (lf 3408255) (lf 107756703137812) (lf 84626873552489231146975240)) (node (lf 12416622745) (lf 9371756723147742019612) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 7379535399074901999670) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315055288) (lf 891810593559330866) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1351717) (lf 8043465042451602014224) (lf 9076545764274534137878) (lf 1351717)) (node (lf 516157) (lf 8043600158137004769310) (lf 516157) (lf 516157)) (node (lf 14832853205) (lf 8043735291414593568844) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 7748308125674411048968) (lf 3416479) (lf 3416479))) (node (node (lf 26941055082509) (lf 6862891440528599253016) (lf 9224119724561060380708) (lf 26941055082509)) (node (lf 57729259970569) (lf 7822320299542938452008) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 91270269943820) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 137447140917260) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1216014783430656015) (lf 3162467) (lf 137447140966414) (lf 1216014783430656015)) (node (lf 31339772796967) (lf 6420178592157042720796) (lf 31339772796967) (lf 31339772796967)) (node (lf 133055538430163) (lf 8043591159733843034158) (lf 133055538430163) (lf 133055538430163)) (node (lf 16577880243) (lf 97867339808794) (lf 16577880243) (lf 16577880243))) (node (node (lf 1270064574955225115) (lf 774704900767768604) (lf 891803990382395412) (lf 1270064574955225115)) (node (lf 16845873339) (lf 9150422815860589019164) (lf 16845873339) (lf 16845873339)) (node (lf 8120901717) (lf 9150512902146787754038) (lf 8120901717) (lf 8120901717)) (node (lf 139105067229371) (lf 1044942872669356065) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1324087980348203042) (lf 7526983229984559317008) (lf 8560235088593331830806) (lf 1324087980348203042)) (node (lf 1548449) (lf 9150503881753393463326) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 9372026971011221946454) (lf 6376054815) (lf 6376054815)) (node (lf 3440913) (lf 7748371176069194350600) (lf 3440913) (lf 3440913))) (node (node (lf 11142112670088899641358) (lf 7527028270378879615000) (lf 8560235096289913225252) (lf 11142112670088899641358)) (node (lf 128106595131529) (lf 9298140890235679752232) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 141303753916428) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408183) (lf 135247849275404) (lf 3408183) (lf 3408183)))) (node (node (node (lf 936845490254913672) (lf 3482023) (lf 882803388063301646) (lf 936845490254913672)) (node (lf 135802102669479) (lf 6862945485923151052828) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679573217476) (lf 7896026217641687826484) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528440148023) (lf 1157516374705487908) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120958896832669) (lf 1144001175226703902) (lf 945864778902454292) (lf 120958896832669)) (node (lf 8389107741) (lf 9371900838335818137628) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 7896125300132025040954) (lf 1794139) (lf 1794139)) (node (lf 1153060609606779068) (lf 1157562558757945448) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 57727649128485) (lf 7379481334988652527632) (lf 891803990382395418) (lf 57727649128485)) (node (lf 117111747322053) (lf 7600833269868454576168) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056863) (lf 141296371073032) (lf 1056863) (lf 1056863)) (node (lf 3490073) (lf 9224173752363426136072) (lf 3490073) (lf 3490073))) (node (node (lf 3288702993) (lf 6715398552731947221016) (lf 7748524314949199642662) (lf 3288702993)) (node (lf 5436448781) (lf 7527082324569524437036) (lf 5436448781) (lf 5436448781)) (node (lf 132506789159081) (lf 107762944606222) (lf 132506789159081) (lf 132506789159081)) (node (lf 3547567) (lf 1125991174495322124) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 40134926082057) (lf 3260747) (lf 1126027458379579404) (lf 40134926082057)) (node (lf 102816619602099) (lf 7822239225953552613400) (lf 9076743938051301589042) (lf 102816619602099)) (node (lf 7583965263) (lf 8855274919476792344620) (lf 7583965263) (lf 7583965263)) (node (lf 131956697825452) (lf 141300398063636) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 118209782161559) (lf 3219847) (lf 738672804676943892) (lf 118209782161559)) (node (lf 8120639543) (lf 8043564128240474112028) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215052822) (lf 8855392017465150701620) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372063017957968363702) (lf 891803996489564198) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1318945) (lf 1144031961552699427) (lf 6567779563046216957974) (lf 1318945)) (node (lf 8523341871) (lf 6862972508620426952734) (lf 8523341871) (lf 8523341871)) (node (lf 137453853434066) (lf 9371864833728054919240) (lf 137453853434066) (lf 137453853434066)) (node (lf 3162371) (lf 675614712372822024) (lf 3162371) (lf 3162371))) (node (node (lf 6789194545579406164104) (lf 7822338300747308433424) (lf 1044950569250865178) (lf 6789194545579406164104)) (node (lf 1646665) (lf 7527091329569755938856) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 1107974028146950152) (lf 1777825) (lf 1777825)) (node (lf 3260709) (lf 127550328258572) (lf 3260709) (lf 3260709)))) (node (node (node (lf 42334217707533) (lf 3424599) (lf 891795194289242126) (lf 42334217707533)) (node (lf 4094074917) (lf 7600977376260437671960) (lf 9076743949046417866822) (lf 4094074917)) (node (lf 16174948497) (lf 8043708252224643252268) (lf 16174948497) (lf 16174948497)) (node (lf 139653413453998) (lf 1157522970835828758) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 84628054252200188107194376) (lf 3539327) (lf 135247849275412) (lf 84628054252200188107194376)) (node (lf 16711622809) (lf 7822239228152575868956) (lf 16711622809) (lf 16711622809)) (node (lf 135804116066455) (lf 8043618185729653817398) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979499) (lf 1107983372787269665) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1315079681447600162) (lf 6420169578360718196752) (lf 8560090973405255712790) (lf 1315079681447600162)) (node (lf 499761) (lf 7600896314765679738910) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 9371909871923351961676) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 738665108095582216) (lf 3547567) (lf 3547567))) (node (node (lf 1351112876781576204) (lf 7895909108658213191704) (lf 8560090981101837107236) (lf 1351112876781576204)) (node (lf 114912455614661) (lf 7600977385056530694184) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908967) (lf 107762944606220) (lf 1908967) (lf 1908967)) (node (lf 3408175) (lf 882787994900283404) (lf 3408175) (lf 3408175)))) (node (node (node (lf 26939175854093) (lf 3309923) (lf 891802890870751246) (lf 26939175854093)) (node (lf 65424633258023) (lf 7379409283991684235292) (lf 65424633258023) (lf 65424633258023)) (node (lf 5704933445) (lf 9297996778346138517550) (lf 5704933445) (lf 5704933445)) (node (lf 1126035163082014898) (lf 108862456250394) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 33537051025429) (lf 1080949679992365084) (lf 1125991174495322132) (lf 33537051025429)) (node (lf 16845856947) (lf 9371846795140289593372) (lf 16845856947) (lf 16845856947)) (node (lf 8120901657) (lf 9371909859828724056118) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663513306) (lf 1157560357318737988) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 126455515512999) (lf 7600815242275805528080) (lf 9224416954439885979670) (lf 126455515512999)) (node (lf 2105529) (lf 8043744273325080887326) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 9298276025712291807322) (lf 14967070935) (lf 14967070935)) (node (lf 3178773) (lf 6567788562548890320904) (lf 3178773) (lf 3178773))) (node (node (lf 1450159) (lf 9371702677753190219800) (lf 9224480012531250675748) (lf 1450159)) (node (lf 8560262142083443769480) (lf 9298275998224501112872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361844068098088) (lf 17247141902) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3359035) (lf 882795691481792524) (lf 3359035) (lf 3359035)))) (node (node (node (lf 46732801187861) (lf 3195253) (lf 1107983372787269646) (lf 46732801187861)) (node (lf 100617327796375) (lf 7895963154052764991516) (lf 100617327796375) (lf 100617327796375)) (node (lf 120960776315076) (lf 7896044232040197341236) (lf 120960776315076) (lf 120960776315076)) (node (lf 1684412239320891446) (lf 1157522971775352868) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 34636696870935) (lf 927837185984806947) (lf 1044950569250865172) (lf 34636696870935)) (node (lf 16980091067) (lf 9150566931048665137180) (lf 16980091067) (lf 16980091067)) (node (lf 6241869851) (lf 8855364999165921312826) (lf 6241869851) (lf 6241869851)) (node (lf 14093889002893577273406) (lf 738665108095467528) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 89464347790445215167578120) (lf 7822230214356251344912) (lf 1125991174495322138) (lf 89464347790445215167578120)) (node (lf 125358017413317) (lf 7379481348182792060968) (lf 125358017413317) (lf 125358017413317)) (node (lf 729169) (lf 725162012505718792) (lf 729169) (lf 729169)) (node (lf 3277083) (lf 8560181037701221892104) (lf 3277083) (lf 3277083))) (node (node (lf 7583703057) (lf 7600842268271616311320) (lf 8560235097389424853030) (lf 7583703057)) (node (lf 12249052440094493409292) (lf 8043591158634331406380) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8855486620552901755048) (lf 141302814277646) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260741) (lf 1044932977064558604) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1188989886728962057) (lf 3457357) (lf 91262015406094) (lf 1188989886728962057)) (node (lf 102266796671155) (lf 7527109335172172431384) (lf 9224480020227832070194) (lf 102266796671155)) (node (lf 7583965257) (lf 7822320301741961707564) (lf 7583965257) (lf 7583965257)) (node (lf 16175128783) (lf 115457378631700) (lf 16175128783) (lf 16175128783))) (node (node (lf 963870386419859607) (lf 3391869) (lf 891795194289242132) (lf 963870386419859607)) (node (lf 3825541145) (lf 7527082315773431414812) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 8043744285419708792884) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372058511608756486326) (lf 1044926379994693665) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270353) (lf 1144034160575987747) (lf 8560027923010472411158) (lf 270353)) (node (lf 12819325087) (lf 7822230222052832739358) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 9371927884122838220872) (lf 8389369947) (lf 8389369947)) (node (lf 3227907) (lf 801715503818244104) (lf 3227907) (lf 3227907))) (node (node (lf 8560118009301034123400) (lf 9372026932528314974224) (lf 1126027458379579418) (lf 8560118009301034123400)) (node (lf 40136939708425) (lf 7379535391378320605224) (lf 40136939708425) (lf 40136939708425)) (node (lf 876579) (lf 10804690956) (lf 876579) (lf 876579)) (node (lf 3211559) (lf 90162369560588) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1207006484530069517) (lf 3318163) (lf 90162369609742) (lf 1207006484530069517)) (node (lf 103915996995749) (lf 9371873814539030609944) (lf 9224480031222948347974) (lf 103915996995749)) (node (lf 185823237144659) (lf 9371909854331165917228) (lf 185823237144659) (lf 185823237144659)) (node (lf 13577380161131920359472) (lf 1044923634303172630) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 972878685320454294) (lf 783705503086960656) (lf 882795691481792532) (lf 972878685320454294)) (node (lf 67624193450011) (lf 9297978754052024352796) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798002144061472918) (lf 7896107283534492270646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727731871803) (lf 891820483057057825) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 125355869667493) (lf 7379400270195359711248) (lf 7748515298953851863062) (lf 125355869667493)) (node (lf 96718788214909369626001440) (lf 8855274911780210950174) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 9372062994310682837068) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 945830694041632776) (lf 3178765) (lf 3178765))) (node (node (lf 12684992677) (lf 6641539518842936737816) (lf 7748515306650433257508) (lf 12684992677)) (node (lf 128107132035271) (lf 9371864816135868874792) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023655) (lf 108860308766732) (lf 2023655) (lf 2023655)) (node (lf 3522863) (lf 1107967979624251404) (lf 3522863) (lf 3522863)))) (node (node (node (lf 82208726765350394861289480) (lf 3260777) (lf 1125990074983677966) (lf 82208726765350394861289480)) (node (lf 93694038668630720082395158) (lf 8043492070646436053020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385237) (lf 9371873826633658515502) (lf 5973385237) (lf 5973385237)) (node (lf 8389304373) (lf 141302814277658) (lf 8389304373) (lf 8389304373))) (node (node (lf 51131384569877) (lf 819741997224189982) (lf 1044932977064558612) (lf 51131384569877)) (node (lf 4094124077) (lf 9150503880653881835548) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 9372062982216054931510) (lf 14564384921) (lf 14564384921)) (node (lf 1144052310303523002) (lf 1044943976006484038) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 31338833174565) (lf 6641602564839673528336) (lf 882795691481792538) (lf 31338833174565)) (node (lf 9445588753034933305504) (lf 9371927861033094037534) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 9372081028500401651824) (lf 14967038159) (lf 14967038159)) (node (lf 3227927) (lf 8560036922513145774088) (lf 3227927) (lf 3227927))) (node (node (lf 1564847) (lf 7379472332187444281368) (lf 8560090982201348735014) (lf 1564847)) (node (lf 7181393997) (lf 7379481350381815316524) (lf 7181393997) (lf 7181393997)) (node (lf 128108608430249) (lf 90170758299662) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522875) (lf 1107975676205760524) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1243039680132513813) (lf 3162487) (lf 1044942872669356046) (lf 1243039680132513813)) (node (lf 135802505322663) (lf 6862963500321660567580) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 7600959377255090946100) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775538359) (lf 945846092506480676) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 52231030431771) (lf 1116992771199516707) (lf 1126027458379579412) (lf 52231030431771)) (node (lf 12684992669) (lf 9298275991627431346204) (lf 12684992669) (lf 12684992669)) (node (lf 8255135827) (lf 9371900854828492554298) (lf 8255135827) (lf 8255135827)) (node (lf 17114816703) (lf 945830694041518088) (lf 17114816703) (lf 17114816703))) (node (node (lf 101716168335525) (lf 8043600150440423374864) (lf 1044932977064558618) (lf 101716168335525)) (node (lf 47834058006599) (lf 7895990182247599030312) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194915959185433296928) (lf 747686057956655112) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440925) (lf 9076743914961557405704) (lf 3440925) (lf 3440925))) (node (node (lf 16174686383) (lf 6862999526919656341528) (lf 9224416963235979001894) (lf 16174686383)) (node (lf 1695823) (lf 6863008545114027376684) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 88520752545812) (lf 1007723) (lf 1007723)) (node (lf 3211591) (lf 945863679390810124) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 110512261243017) (lf 3162451) (lf 115454224007182) (lf 110512261243017)) (node (lf 133053390700723) (lf 8043618169236979400728) (lf 9224263857341322543172) (lf 133053390700723)) (node (lf 14027448521) (lf 9150485875051465343020) (lf 14027448521) (lf 14027448521)) (node (lf 16174932143) (lf 135250735710228) (lf 16174932143) (lf 16174932143))) (node (node (lf 13745439023113) (lf 3506557) (lf 1125982378402168852) (lf 13745439023113)) (node (lf 12416639145) (lf 8043591149838238384156) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 9372026952319524274228) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445145505848) (lf 1157562554328760358) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319057) (lf 6641512492847125954576) (lf 7231871356900223533078) (lf 1319057)) (node (lf 17114325175) (lf 7527091324072197799966) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 9372062992111659581512) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 1107960283042840584) (lf 3293443) (lf 3293443))) (node (node (lf 1532077) (lf 6346382606463792283672) (lf 7305658340891777351716) (lf 1532077)) (node (lf 48933166964745) (lf 9297996775047603634216) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990887) (lf 90162369667084) (lf 1990887) (lf 1990887)) (node (lf 3375401) (lf 108856348934156) (lf 3375401) (lf 3375401)))) (node (node (node (lf 43433863553039) (lf 3473761) (lf 108856348983310) (lf 43433863553039)) (node (lf 101167217918116) (lf 9372026936926361485336) (lf 9224480049914646020200) (lf 101167217918116)) (node (lf 133605361361107) (lf 7379508373079091216430) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974449) (lf 1125988427595989014) (lf 1974449) (lf 1974449))) (node (node (lf 50029859676187) (lf 702645107102547992) (lf 1107975676205760532) (lf 50029859676187)) (node (lf 94905178124558541550665754) (lf 7600896313666168111132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401673) (lf 7896125297933001785398) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140467) (lf 945863679390810145) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 30239724216359) (lf 9371648630159615164432) (lf 7748524306153106620438) (lf 30239724216359)) (node (lf 1564833) (lf 8043681222930297585694) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 9372026966613175435342) (lf 8523604059) (lf 8523604059)) (node (lf 3211535) (lf 6125057697579801018376) (lf 3211535) (lf 3211535))) (node (node (lf 12684992677) (lf 6420223625954293252120) (lf 7748524313849688014884) (lf 12684992677)) (node (lf 128106595147913) (lf 8043735271623384268840) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 127554154201100) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 97859890528268) (lf 3309875) (lf 3309875)))) (node (node (node (lf 96767761850504) (lf 3375473) (lf 945847186716147726) (lf 96767761850504)) (node (lf 101717107957927) (lf 9371657643955939688476) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 7379517383576880857140) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 204517484953652) (lf 137447611514906) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 85837127663781805736230924) (lf 963857187447529502) (lf 945863679390810132) (lf 85837127663781805736230924)) (node (lf 4094074909) (lf 9150512887853136592924) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 8855337977568157040698) (lf 16711885001) (lf 16711885001)) (node (lf 16980599005) (lf 1108000967859552338) (lf 16980599005) (lf 16980599005))) (node (node (lf 57727649128487) (lf 7895981161854204739600) (lf 1107975676205760538) (lf 57727649128487)) (node (lf 1459212463857270853) (lf 6641602578033813061672) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14966972575) (lf 10805583898) (lf 14966972575) (lf 14966972575)) (node (lf 3375385) (lf 7305712368694143107080) (lf 3375385) (lf 3375385))) (node (node (lf 3288719401) (lf 7895981166252251250712) (lf 7748515307749944885286) (lf 3288719401)) (node (lf 181426532859980) (lf 9371729710346070769708) (lf 181426532859980) (lf 181426532859980)) (node (lf 136904835899561) (lf 91268122460174) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440961) (lf 891803990382395404) (lf 3440961) (lf 3440961)))) (node (node (node (lf 47832447000599) (lf 3309943) (lf 1107994367903711246) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 7895981168451274506268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003799) (lf 9371846808334429126708) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775440055) (lf 1107975676205760545) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 86441664369572614550798358) (lf 981894675969933347) (lf 801723200399687702) (lf 86441664369572614550798358)) (node (lf 4228341815) (lf 7527028273677414498334) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357961242) (lf 9150566947541339553850) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056895) (lf 74768132980744) (lf 1056895) (lf 1056895))) (node (node (lf 128104984289447) (lf 8043618164838932889616) (lf 945863679390810138) (lf 128104984289447)) (node (lf 179226167328839) (lf 7600869298665473605672) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105567) (lf 1157532865501102088) (lf 2105567) (lf 2105567)) (node (lf 3359007) (lf 9224479997138087886856) (lf 3359007) (lf 3359007))) (node (node (lf 16174686377) (lf 7822230218754297856024) (lf 8560172053591711318066) (lf 16174686377)) (node (lf 6375989263) (lf 7896026213243641315372) (lf 6375989263) (lf 6375989263)) (node (lf 16980517037) (lf 8657256468) (lf 16980517037) (lf 16980517037)) (node (lf 3342663) (lf 945864778902454284) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 22541666230281) (lf 3162443) (lf 1108000964973576204) (lf 22541666230281)) (node (lf 1378131176279400482) (lf 9371756720948718764056) (lf 9076689894855773044786) (lf 1378131176279400482)) (node (lf 1712209) (lf 7527109346167288709164) (lf 1712209) (lf 1712209)) (node (lf 16980222125) (lf 141299189956628) (lf 16980222125) (lf 16980222125))) (node (node (lf 1252047979033116695) (lf 3473785) (lf 1126027458379579406) (lf 1252047979033116695)) (node (lf 3825655861) (lf 6862972507520915324956) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 7822347327737772490804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310192311) (lf 882796790993436705) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999903581619609750) (lf 981902372551442467) (lf 1107967979624284182) (lf 999903581619609750)) (node (lf 4228309023) (lf 6862963501421172195358) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967399051474) (lf 9372026955618059157562) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105597) (lf 891787497707782152) (lf 2105597) (lf 2105597))) (node (node (lf 101716168319113) (lf 7822320286348798918672) (lf 1044943972181000218) (lf 101716168319113)) (node (lf 126457663258823) (lf 9371756729744811786280) (lf 126457663258823) (lf 126457663258823)) (node (lf 1810593) (lf 1044909887320236040) (lf 1810593) (lf 1810593)) (node (lf 3522847) (lf 97859890429964) (lf 3522847) (lf 3522847)))) (node (node (node (lf 900812294652559497) (lf 3342675) (lf 747680004065902606) (lf 900812294652559497)) (node (lf 3557187605) (lf 7896107267041817853976) (lf 9224416979728653418564) (lf 3557187605)) (node (lf 14027432081) (lf 9150503889449974857772) (lf 14027432081) (lf 14027432081)) (node (lf 139654084739246) (lf 1157515274254319638) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 84628054144109948558278664) (lf 3441023) (lf 108856348983316) (lf 84628054144109948558278664)) (node (lf 16711622837) (lf 6863008536317934354460) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 7527109351664846848054) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302006923448) (lf 945853789087875122) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 29140078370853) (lf 9371630615761105649680) (lf 9224119716864478986262) (lf 29140078370853)) (node (lf 516153) (lf 9150404802561591132190) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 9150539935839179931724) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 8559964864919107715080) (lf 3449251) (lf 3449251))) (node (node (lf 33538124849165) (lf 7379400274593406222360) (lf 7231925407792333471780) (lf 33538124849165)) (node (lf 99135164195684672269221896) (lf 7896107275837910876200) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876165) (lf 91268122460172) (lf 1876165) (lf 1876165)) (node (lf 3506477) (lf 738672804676943884) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1216014783430770703) (lf 3195235) (lf 747687700647411726) (lf 1216014783430770703)) (node (lf 65424767508519) (lf 6641539521041959993372) (lf 65424767508519) (lf 65424767508519)) (node (lf 133055538446547) (lf 9371756733043346669614) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846315731) (lf 97865192325146) (lf 16846315731) (lf 16846315731))) (node (node (lf 1270064576834273307) (lf 837755296490479644) (lf 945847186716147732) (lf 1270064576834273307)) (node (lf 12819325107) (lf 9297996768450533867548) (lf 12819325107) (lf 12819325107)) (node (lf 5973385241) (lf 7896161326730020814902) (lf 5973385241) (lf 5973385241)) (node (lf 139105067032763) (lf 1044942876494856260) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100617059377319) (lf 8043492064049366286352) (lf 9076743922658138800150) (lf 100617059377319)) (node (lf 2105533) (lf 8043708244528061857822) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 9372081014206750490710) (lf 8523604047) (lf 8523604047)) (node (lf 3457297) (lf 8560027915313891016712) (lf 3457297) (lf 3457297))) (node (node (lf 1360121175547961382) (lf 7600815246673852039192) (lf 9076743930354720194596) (lf 1360121175547961382)) (node (lf 128107132035209) (lf 9371927866530652176424) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 137449758998540) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424567) (lf 137447140966412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 29139004497941) (lf 3506545) (lf 891810587452260366) (lf 29139004497941)) (node (lf 135802102669463) (lf 7379454319987958022172) (lf 135802102669463) (lf 135802102669463)) (node (lf 120960776315090) (lf 9371765743541136310324) (lf 120960776315090) (lf 120960776315090)) (node (lf 69826975031351) (lf 801730896981164065) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120958896832669) (lf 981877083783626787) (lf 1044943972181000212) (lf 120958896832669)) (node (lf 12685107381) (lf 8043744272225569259548) (lf 12685107381) (lf 12685107381)) (node (lf 6241869907) (lf 8043699252721969889338) (lf 6241869907) (lf 6241869907)) (node (lf 2089087) (lf 1157562559697469558) (lf 2089087) (lf 2089087))) (node (node (lf 57728185999397) (lf 7527055287578597376016) (lf 945847186716147738) (lf 57728185999397)) (node (lf 125907840344261) (lf 7822194198753371848744) (lf 125907840344261) (lf 125907840344261)) (node (lf 761945) (lf 88519812956168) (lf 761945) (lf 761945)) (node (lf 3522841) (lf 9076680864566774104072) (lf 3522841) (lf 3522841))) (node (node (lf 7583703085) (lf 6862972505321892069400) (lf 8560181054193896308774) (lf 7583703085)) (node (lf 6241755205) (lf 7600869300864496861228) (lf 6241755205) (lf 6241755205)) (node (lf 136904835670185) (lf 108862456250382) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178821) (lf 882803388063301644) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1188972293469110281) (lf 3293515) (lf 1126035154961088524) (lf 1188972293469110281)) (node (lf 133602945179827) (lf 7896026202248525037592) (lf 9224317890641246437426) (lf 133602945179827)) (node (lf 5436465169) (lf 9371783753541599313964) (lf 5436465169) (lf 5436465169)) (node (lf 138554572898476) (lf 108862456250388) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 118209782210711) (lf 3277179) (lf 747680004065902612) (lf 118209782210711)) (node (lf 3825639465) (lf 6715425576528734748700) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 9150539922645040398388) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957968232630) (lf 945847186716147745) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270367) (lf 1080983764853276707) (lf 7231862349700968775702) (lf 270367)) (node (lf 8523341855) (lf 8043564129339985739806) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 7896161336625625464904) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 74768535683080) (lf 3187075) (lf 3187075))) (node (node (lf 8560118009301034123428) (lf 9150503874056812068880) (lf 1108000964973576218) (lf 8560118009301034123428)) (node (lf 44535120453701) (lf 7822239234749645635624) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105553) (lf 1125988426656464904) (lf 2105553) (lf 2105553)) (node (lf 3309861) (lf 137447140868108) (lf 3309861) (lf 3309861)))) (node (node (node (lf 42334217805837) (lf 3359067) (lf 1044917583901540366) (lf 42334217805837)) (node (lf 3557072917) (lf 7822338305145354944536) (lf 9224317901636362715206) (lf 3557072917)) (node (lf 1728595) (lf 7896161321232462676012) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 882794047717539862) (lf 1974385) (lf 1974385))) (node (node (lf 119307280507017) (lf 684626310546522128) (lf 137447140966420) (lf 119307280507017)) (node (lf 1531963) (lf 8043600157037493141532) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 9371783759039157452854) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979483) (lf 1107983375673507890) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 99517413531813) (lf 6641530507245635469328) (lf 9076599807470062682134) (lf 99517413531813)) (node (lf 466993) (lf 7822257243650597011486) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 9298140910026889052236) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 747672307484540936) (lf 3178761) (lf 3178761))) (node (node (lf 11068316686594672459788) (lf 8043483061248158040088) (lf 9076599815166644076580) (lf 11068316686594672459788)) (node (lf 119310502125765) (lf 7822338313941447966760) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 107760797122572) (lf 16577798375) (lf 16577798375)) (node (lf 3440943) (lf 891795194289242124) (lf 3440943) (lf 3440943)))) (node (node (node (lf 44531361898509) (lf 3342691) (lf 945846087204503566) (lf 44531361898509)) (node (lf 65424633258007) (lf 7526983236581629083676) (lf 65424633258007) (lf 65424633258007)) (node (lf 46734814781461) (lf 9371783754641110941742) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389599317) (lf 115459526115354) (lf 8389599317) (lf 8389599317))) (node (node (lf 51129237069845) (lf 1116978477548199964) (lf 882803388063301652) (lf 51129237069845)) (node (lf 1126004373065261234) (lf 7822338307344378200092) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384981) (lf 9150566945342316298294) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663513274) (lf 1126007669787672644) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 126456052383911) (lf 8043537100045640073232) (lf 9224480004834669281302) (lf 126456052383911)) (node (lf 1450145) (lf 8855419026968287068190) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 9372063002007264231514) (lf 14967070927) (lf 14967070927)) (node (lf 3277077) (lf 7231871349203642138632) (lf 3277077) (lf 3277077))) (node (node (lf 11879702695) (lf 6420241640352802766872) (lf 7231925408891845099558) (lf 11879702695)) (node (lf 8560262142083443753096) (lf 9372062974519473537064) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621357445551554600) (lf 88520752545806) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391803) (lf 891802890870751244) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1243022086335823893) (lf 3277173) (lf 1125997771565187086) (lf 1243022086335823893)) (node (lf 135801968418983) (lf 8043537106642709839900) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 8043618184630142189620) (lf 1761367) (lf 1761367)) (node (lf 1684415537855774774) (lf 882795691481792545) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 52228882915351) (lf 981880382318559267) (lf 1108000964973576212) (lf 52228882915351)) (node (lf 12685058221) (lf 9298140883638609985564) (lf 12685058221) (lf 12685058221)) (node (lf 6376087635) (lf 9150512904345811009594) (lf 6376087635) (lf 6376087635)) (node (lf 14093889002893308837950) (lf 747672307484426248) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 89464347826477860678582280) (lf 8043591143241168617488) (lf 882803388063301658) (lf 89464347826477860678582280)) (node (lf 125358554284229) (lf 7527055300772736909352) (lf 125358554284229) (lf 125358554284229)) (node (lf 1056857) (lf 88519813054472) (lf 1056857) (lf 1056857)) (node (lf 3293467) (lf 9076689871766028861448) (lf 3293467) (lf 3293467))) (node (node (lf 11879702701) (lf 7822203197156533583896) (lf 9076743931454231822374) (lf 11879702701)) (node (lf 14027432133) (lf 8855247897879028072492) (lf 14027432133) (lf 14027432133)) (node (lf 9150634525732254580904) (lf 135250735710222) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293509) (lf 1107983372787269644) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 92919001391241) (lf 3490125) (lf 97859890479118) (lf 92919001391241)) (node (lf 1089973376620331187) (lf 7600896311467144855576) (lf 7748524331441874059332) (lf 1089973376620331187)) (node (lf 5436416017) (lf 7896107278036934131756) (lf 5436416017) (lf 5436416017)) (node (lf 16175128751) (lf 141301337702420) (lf 16175128751) (lf 16175128751))) (node (node (lf 117659959230615) (lf 3416479) (lf 945838390622994452) (lf 117659959230615)) (node (lf 8120639529) (lf 7600869292068403839004) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 9150548929844295155764) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 1044926383820439590) (lf 2039929) (lf 2039929))) (node (node (lf 1319071) (lf 1144050653250650147) (lf 9076536757075279380502) (lf 1319071)) (node (lf 17114325179) (lf 7896017198347805163550) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 9298239987019668127816) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 891787497707831304) (lf 3252619) (lf 3252619))) (node (node (lf 8560118009301034107016) (lf 9372080975723843518480) (lf 1126035154961088538) (lf 8560118009301034107016)) (node (lf 57729796874311) (lf 8043618178033072422952) (lf 57729796874311) (lf 57729796874311)) (node (lf 23757406242) (lf 17247141900) (lf 23757406242) (lf 23757406242)) (node (lf 3260711) (lf 91262015406092) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1207006484530167821) (lf 3375457) (lf 91262015455246) (lf 1207006484530167821)) (node (lf 846777897163571364) (lf 7896161310237346398232) (lf 9076843034835289964626) (lf 846777897163571364)) (node (lf 185823505580115) (lf 9371927868729675431980) (lf 185823505580115) (lf 185823505580115)) (node (lf 13577380161131920359472) (lf 1157552657650221078) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7969822190145161576584) (lf 837748699420712976) (lf 891802890870751252) (lf 7969822190145161576584)) (node (lf 67623924949019) (lf 9371765730346996776988) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798001593970114710) (lf 8043681236124437119030) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827243499579) (lf 891820489163980868) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 125356406538405) (lf 7600761199080276983824) (lf 8560172038198548529174) (lf 125356406538405)) (node (lf 1564861) (lf 9150422816960100646942) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 9372081008709192351820) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 1044909887320178696) (lf 3195149) (lf 3195149))) (node (node (lf 1417381) (lf 6862900447727854010392) (lf 8560172045895129923620) (lf 1417381)) (node (lf 114912455614601) (lf 7896134297435675148328) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892551) (lf 115459526115340) (lf 1892551) (lf 1892551)) (node (lf 3162419) (lf 1125982378402168844) (lf 3162419) (lf 3162419)))) (node (node (node (lf 82209907429036952849072140) (lf 3309929) (lf 801731996492808206) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855654) (lf 8855148809891132719132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820741) (lf 8855419035764380090414) (lf 6241820741) (lf 6241820741)) (node (lf 204517485248596) (lf 135250735710234) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 85835946946058649289785356) (lf 837756396002107422) (lf 1107983372787269652) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 9371864809538799108124) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 9372080996614564446262) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 1157552660871446598) (lf 2072701) (lf 2072701))) (node (node (lf 22542605918217) (lf 6862963493724590800912) (lf 891802890870751258) (lf 22542605918217)) (node (lf 1613893) (lf 9372026940224896368670) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 9372081032898448162936) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 9076545756577952743432) (lf 3277079) (lf 3277079))) (node (node (lf 12819226791) (lf 7527046284777389129752) (lf 9076599816266155704358) (lf 12819226791)) (node (lf 7181393999) (lf 7527055302971760164908) (lf 7181393999) (lf 7181393999)) (node (lf 136905372803301) (lf 90168610816014) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 1125990074983677964) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237015) (lf 3211639) (lf 1107993268392067086) (lf 1237015)) (node (lf 135801968320663) (lf 7379472334386467536924) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470535) (lf 7822320306140008218676) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204444672231) (lf 1157540563961659428) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 34636696838159) (lf 963872580610506787) (lf 1126035154961088532) (lf 34636696838159)) (node (lf 16980091053) (lf 9372080982320913285148) (lf 16980091053) (lf 16980091053)) (node (lf 6107586587) (lf 8043744288718243676218) (lf 6107586587) (lf 6107586587)) (node (lf 17114783967) (lf 1044909887320064008) (lf 17114783967) (lf 17114783967))) (node (node (lf 92919941079177) (lf 9150404794865009737744) (lf 1107983372787269658) (lf 92919941079177)) (node (lf 1468220762757857351) (lf 6715425583125804515368) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 1157516372826439688) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 9224317867551502254088) (lf 3473693) (lf 3473693))) (node (node (lf 11879686313) (lf 7379508360984463310872) (lf 9224480013630762303526) (lf 11879686313)) (node (lf 5436465223) (lf 7379517379178834346028) (lf 5436465223) (lf 5436465223)) (node (lf 16980517093) (lf 141297310679060) (lf 16980517093) (lf 16980517093)) (node (lf 3227975) (lf 1044942872669356044) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 92369178460297) (lf 3195219) (lf 127550328307726) (lf 92369178460297)) (node (lf 1482805) (lf 9371783742546483036184) (lf 8560235113882099269700) (lf 1482805)) (node (lf 16174948559) (lf 9371846803936382615596) (lf 16174948559) (lf 16174948559)) (node (lf 17114652879) (lf 141303753916436) (lf 17114652879) (lf 17114652879))) (node (node (lf 31337759285257) (lf 3539325) (lf 90162369609748) (lf 31337759285257)) (node (lf 12416639129) (lf 8855247889082935050268) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 9298276004821570879540) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456473) (lf 882803388063301665) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 303139) (lf 6862873421732043227152) (lf 7305658333195195957270) (lf 303139)) (node (lf 12819226783) (lf 7600878300367170224158) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 9372081006510169096264) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 1125974681820758024) (lf 3318163) (lf 3318163))) (node (node (lf 1532079) (lf 6420169582758764707864) (lf 7748380198661611896868) (lf 1532079)) (node (lf 57729259986953) (lf 9371783751342576058408) (lf 57729259986953) (lf 57729259986953)) (node (lf 16242229476) (lf 90170758299660) (lf 16242229476) (lf 16242229476)) (node (lf 3424553) (lf 115454224007180) (lf 3424553) (lf 3424553)))) (node (node (node (lf 43433863667727) (lf 3490145) (lf 115454224056334) (lf 43433863667727)) (node (lf 103366241173668) (lf 9372080980121890029592) (lf 103366241173668) (lf 103366241173668)) (node (lf 1089990970954121427) (lf 7527082325669036064814) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16175145169) (lf 90170758299674) (lf 16175145169) (lf 16175145169))) (node (node (lf 50031738724379) (lf 711652306357305368) (lf 1125990074983677972) (lf 50031738724379)) (node (lf 11585104751533025091610) (lf 7822257242551085383708) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901719) (lf 8043699250522946633782) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140443) (lf 945863684692525124) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10846928735012546469922) (lf 6346391609265000529936) (lf 8560181045397803286550) (lf 10846928735012546469922)) (node (lf 2105535) (lf 7600977379558972555294) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 9372062995410194464846) (lf 6376087583) (lf 6376087583)) (node (lf 3244303) (lf 6567779555349635563528) (lf 3244303) (lf 3244303))) (node (node (lf 1433647) (lf 6641584554839210524696) (lf 8560181053094384680996) (lf 1433647)) (node (lf 128107132035269) (lf 9371900844932887904296) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 127552006717452) (lf 15503777959) (lf 15503777959)) (node (lf 3326259) (lf 108856348983308) (lf 3326259) (lf 3326259)))) (node (node (node (lf 114359947894920) (lf 3408241) (lf 1044926379994693646) (lf 114359947894920)) (node (lf 101717107957911) (lf 6346436651858344083484) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530437) (lf 7527091336166825705524) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 747687700647411745) (lf 2023543) (lf 2023543))) (node (node (lf 12617777309) (lf 981871586225446942) (lf 1044942872669356052) (lf 12617777309)) (node (lf 8389107765) (lf 9371873816738053865500) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 9298059835337991585850) (lf 14564270233) (lf 14564270233)) (node (lf 16980598973) (lf 1157560358258262098) (lf 16980598973) (lf 16980598973))) (node (node (lf 31338833174537) (lf 8043555114444149587984) (lf 1125990074983677978) (lf 31338833174537)) (node (lf 178125984563269) (lf 6715389554328785485864) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587295) (lf 141302814277665) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 7748434226463977652232) (lf 3408153) (lf 3408153))) (node (node (lf 3288719377) (lf 8043555118842196099096) (lf 8560172046994641551398) (lf 3288719377)) (node (lf 181426532859982) (lf 6715425585324827770924) (lf 181426532859982) (lf 181426532859982)) (node (lf 128108474212521) (lf 97867339808782) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473729) (lf 945847186716147724) (lf 3473729) (lf 3473729)))) (node (node (node (lf 47832447049751) (lf 3342711) (lf 1044950569250865166) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 8043555121041219354652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317907527) (lf 7822338320538517733428) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775308983) (lf 1157560355171254308) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550798350) (lf 1117002666804314147) (lf 882787994900316182) (lf 86441664369572614550798350)) (node (lf 4228341807) (lf 7895963155152276619294) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 9298140900131284402234) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 675614712372772872) (lf 1056893) (lf 1056893))) (node (node (lf 101716168335497) (lf 9297996761853464100880) (lf 1044942872669356058) (lf 101716168335497)) (node (lf 118211393167559) (lf 7822230227550390878248) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 891801246032773128) (lf 1826977) (lf 1826977)) (node (lf 3408159) (lf 1342291980) (lf 3408159) (lf 3408159))) (node (node (lf 16174686353) (lf 7896017195049270280216) (lf 9076680887656518287410) (lf 16174686353)) (node (lf 12322848423588720590862) (lf 8043600165833586163756) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16174915757) (lf 90170758299668) (lf 16174915757) (lf 16174915757)) (node (lf 3424585) (lf 1044943972181000204) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 40133852274697) (lf 3195211) (lf 1126015363751493644) (lf 40133852274697)) (node (lf 1378133375302656034) (lf 6863008534118911098904) (lf 9224263847445717893170) (lf 1378133375302656034)) (node (lf 5436465229) (lf 7896044227642150830124) (lf 5436465229) (lf 5436465229)) (node (lf 138554573095116) (lf 107756703195156) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 100615985504407) (lf 3506553) (lf 1126035154961088526) (lf 100615985504407)) (node (lf 3825655849) (lf 7527055294175667142684) (lf 3825655849) (lf 3825655849)) (node (lf 103366625961301253300994070) (lf 7896161325630509187124) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805189939383) (lf 882796797234806822) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 122058542678175) (lf 1117010363385823267) (lf 1125982378402201622) (lf 122058542678175)) (node (lf 8523341879) (lf 7527046288075924013086) (lf 8523341879) (lf 8523341879)) (node (lf 137453853442267) (lf 9298276008120105762874) (lf 137453853442267) (lf 137453853442267)) (node (lf 2105593) (lf 1044909887320080392) (lf 2105593) (lf 2105593))) (node (node (lf 128104447385737) (lf 9371846788543219826704) (lf 1107994367903711258) (lf 128104447385737)) (node (lf 126458200129735) (lf 6863008542915004121128) (lf 126458200129735) (lf 126458200129735)) (node (lf 1777873) (lf 1044923633363648520) (lf 1777873) (lf 1777873)) (node (lf 3178789) (lf 108856348885004) (lf 3178789) (lf 3178789)))) (node (node (node (lf 24740957921293) (lf 3391829) (lf 801723200399654926) (lf 24740957921293)) (node (lf 3825639461) (lf 8043681219631762702360) (lf 9224480030123436720196) (lf 3825639461)) (node (lf 16174948553) (lf 9371864818334892130348) (lf 16174948553) (lf 16174948553)) (node (lf 131956832059566) (lf 747686058896179222) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 84628054252200188107210772) (lf 3473791) (lf 115454224056340) (lf 84628054252200188107210772)) (node (lf 12416524441) (lf 7379517370382741323804) (lf 12416524441) (lf 12416524441)) (node (lf 122609976533143) (lf 7822257256844736544822) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058409375531192) (lf 1157540564901183538) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1315075283132653602) (lf 5829873768000938803216) (lf 7231925400095752077334) (lf 1315075283132653602)) (node (lf 516145) (lf 7379535385880762466334) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 9371900864724097204300) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 9076473698983914684424) (lf 3482023) (lf 3482023))) (node (node (lf 11068316686594672459788) (lf 7526974227183351070744) (lf 7305712384087305895972) (lf 11068316686594672459788)) (node (lf 99135754527527676485877768) (lf 8043681228427855724584) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876133) (lf 141298384551948) (lf 1876133) (lf 1876133)) (node (lf 3522861) (lf 747680004065902604) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187857) (lf 3228003) (lf 801730896981164046) (lf 1187857)) (node (lf 34638307680295) (lf 6715326497336932417564) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 7600896323561772761134) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 141299189956634) (lf 16846315699) (lf 16846315699))) (node (node (lf 1270064576834289691) (lf 927827290380066844) (lf 1044926379994693652) (lf 1270064576834289691)) (node (lf 138001528610995) (lf 9371783744745506291740) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901705) (lf 9371900852629469298742) (lf 8120901705) (lf 8120901705)) (node (lf 140204578857147) (lf 1157552660737228868) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 100067236446375) (lf 9371657637358869921808) (lf 9224317875248083648534) (lf 100067236446375)) (node (lf 1515697) (lf 8043735266125826129950) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 9298239996915272777818) (lf 6375989279) (lf 6375989279)) (node (lf 3490065) (lf 9076536749378697986056) (lf 3490065) (lf 3490065))) (node (node (lf 1360121175547961358) (lf 7822176175558769311768) (lf 9224317882944665042980) (lf 1360121175547961358)) (node (lf 8560262142083443769540) (lf 9298239969427482083368) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 141304022384652) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473719) (lf 747687700647411724) (lf 3473719) (lf 3473719)))) (node (node (node (lf 46731190542357) (lf 3539313) (lf 945853783786012686) (lf 46731190542357)) (node (lf 105015642841255) (lf 7527028272577902870556) (lf 105015642841255) (lf 105015642841255)) (node (lf 118761551708356) (lf 7379535397975390371892) (lf 118761551708356) (lf 118761551708356)) (node (lf 1684415537923154006) (lf 801730904430362660) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1302559) (lf 927836086473162787) (lf 1107994367903711252) (lf 1302559)) (node (lf 12685107373) (lf 9371909845535072895004) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278171) (lf 9371864826031473524794) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243728991) (lf 74768132964360) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 57727112224777) (lf 8043564121643404345360) (lf 1044926379994693658) (lf 57727112224777)) (node (lf 1026937276964864197) (lf 7895981175048344272936) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 761937) (lf 88519813005320) (lf 761937) (lf 761937)) (node (lf 3195163) (lf 9224254817156718952456) (lf 3195163) (lf 3195163))) (node (node (lf 3288670225) (lf 7379481339386699038744) (lf 9076689888258703278118) (lf 3288670225)) (node (lf 5167947789) (lf 7822230229749414133804) (lf 5167947789) (lf 5167947789)) (node (lf 9150666052579048063176) (lf 115459526115342) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195205) (lf 891810587452260364) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1188989885655154697) (lf 3342667) (lf 82464848642062) (lf 1188989885655154697)) (node (lf 133603213615283) (lf 8043600154838469885976) (lf 9076843017243103920178) (lf 133603213615283)) (node (lf 5436448841) (lf 7527172396562072010796) (lf 5436448841) (lf 5436448841)) (node (lf 138553767592108) (lf 115454224113684) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 100066162573463) (lf 3309947) (lf 801723200399654932) (lf 100066162573463)) (node (lf 3825639449) (lf 6862999529118679597084) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 9298113875234985246772) (lf 135804250415315) (lf 135804250415315)) (node (lf 9150697582724241866934) (lf 945847192018108454) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270365) (lf 1117012562409111587) (lf 7305649325995941199894) (lf 270365)) (node (lf 12819325111) (lf 6715425577628246376478) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 9150566955237920948296) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 738665108095533064) (lf 3195139) (lf 3195139))) (node (node (lf 8560081976655523119240) (lf 8043708236831480463376) (lf 1126015363751493658) (lf 8560081976655523119240)) (node (lf 48933166964805) (lf 7896026211044618059816) (lf 48933166964805) (lf 48933166964805)) (node (lf 1712289) (lf 10804641804) (lf 1712289) (lf 1712289)) (node (lf 3326245) (lf 82464848642060) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1206988891270283277) (lf 3490139) (lf 1107967979624251406) (lf 1206988891270283277)) (node (lf 93089501971846011145191444) (lf 9371864807339775852568) (lf 9076843028238220197958) (lf 93089501971846011145191444)) (node (lf 50033618231379) (lf 9371900847131911159852) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200673872) (lf 891801246972297238) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 828750302635278472) (lf 702640709056036880) (lf 747687700647411732) (lf 828750302635278472)) (node (lf 67624059232283) (lf 8855256896282189807644) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061571222) (lf 7527172402059630149686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827377979451) (lf 1157560356110778418) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 98967590600869) (lf 6715317483540607893520) (lf 9224173760060007530518) (lf 98967590600869)) (node (lf 1056825) (lf 7896044219945569435678) (lf 1056825) (lf 1056825)) (node (lf 16980353229) (lf 9371927886321861476428) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 801715503818293256) (lf 3211529) (lf 3211529))) (node (node (lf 11879686309) (lf 9371648634557661675544) (lf 9224173767756588924964) (lf 11879686309)) (node (lf 128106595147973) (lf 7896125290236420390952) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 108856349040652) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 945838390622994444) (lf 3457327) (lf 3457327)))) (node (node (node (lf 26939175854089) (lf 3178857) (lf 1044925280483049486) (lf 26939175854089)) (node (lf 65425170161703) (lf 7600770212876601507868) (lf 65425170161703) (lf 65425170161703)) (node (lf 5704933397) (lf 8043699246124900122670) (lf 5704933397) (lf 5704933397)) (node (lf 8389599285) (lf 141301337702426) (lf 8389599285) (lf 8389599285))) (node (node (lf 33537051025421) (lf 1144000075715076124) (lf 891810587452260372) (lf 33537051025421)) (node (lf 1548349) (lf 7896125283639350624284) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 9298140897932261146678) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663316666) (lf 1157562556342026308) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 126456052433063) (lf 9150341744470226436112) (lf 747687700647411738) (lf 126456052433063)) (node (lf 2105521) (lf 9150566932148176764958) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 9298276037806919712880) (lf 17114587355) (lf 17114587355)) (node (lf 3326229) (lf 7305658325498614562824) (lf 3326229) (lf 3326229))) (node (node (lf 12819226791) (lf 6641602569237720039448) (lf 7305712385186817523750) (lf 12819226791)) (node (lf 6107553869) (lf 9372080988917983051816) (lf 6107553869) (lf 6107553869)) (node (lf 1621361843598065704) (lf 10804740110) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3473723) (lf 945846087204503564) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1243039678521868309) (lf 3309941) (lf 891820483057057806) (lf 1243039678521868309)) (node (lf 135801968418967) (lf 6641602571436743295004) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254355) (lf 9371783757939645825076) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204444672243) (lf 1157532867380150308) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 34636696870927) (lf 981883680853491747) (lf 1126015363751493652) (lf 34636696870927)) (node (lf 12685058205) (lf 9371927859933582409756) (lf 12685058205) (lf 12685058205)) (node (lf 8255168603) (lf 7896161328929044070458) (lf 8255168603) (lf 8255168603)) (node (lf 17114816759) (lf 801715503818178568) (lf 17114816759) (lf 17114816759))) (node (node (lf 89464347826477860678565896) (lf 6863008529720864587792) (lf 891810587452260378) (lf 89464347826477860678565896)) (node (lf 125358554316997) (lf 7600842277067709333544) (lf 125358554316997) (lf 125358554316997)) (node (lf 1056849) (lf 738678858701897736) (lf 1056849) (lf 1056849)) (node (lf 3375389) (lf 9224263824355973709832) (lf 3375389) (lf 3375389))) (node (node (lf 11879702697) (lf 9371729699350954491928) (lf 9224317884044176670758) (lf 11879702697)) (node (lf 14832738501) (lf 9150395803058917769260) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052579047833768) (lf 135248588226574) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342661) (lf 1125997771565187084) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 110511187435657) (lf 3359055) (lf 107756703088654) (lf 110511187435657)) (node (lf 133053122248883) (lf 7822257240352062128152) (lf 8560181070686570725444) (lf 133053122248883)) (node (lf 7583965201) (lf 8043681230626878980140) (lf 7583965201) (lf 7583965201)) (node (lf 17114734799) (lf 127554154201108) (lf 17114734799) (lf 17114734799))) (node (node (lf 117659959279767) (lf 3441021) (lf 1044917583901540372) (lf 117659959279767)) (node (lf 8120639513) (lf 7822230220953321111580) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415255) (lf 9371909858729212428340) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147497) (lf 1157552658723962918) (lf 8121147497) (lf 8121147497))) (node (node (lf 1319069) (lf 5756068777307456864272) (lf 9224110709665224228886) (lf 1319069)) (node (lf 12819292335) (lf 8043591150937750011934) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 9372026963314640552008) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 945830694041583624) (lf 3260675) (lf 3260675))) (node (node (lf 12550791341) (lf 5829873772398985314328) (lf 6567788577942053109796) (lf 12550791341)) (node (lf 44535120453641) (lf 8855274917277769089064) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 88520752545804) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 97859890479116) (lf 3309863) (lf 3309863)))) (node (node (node (lf 25840603766799) (lf 3408225) (lf 97859890528270) (lf 25840603766799)) (node (lf 846777897163571364) (lf 9371900836136794882072) (lf 9224416987425234813010) (lf 846777897163571364)) (node (lf 185823505596499) (lf 9372026947921477763116) (lf 185823505596499) (lf 185823505596499)) (node (lf 1974505) (lf 1107974029086474262) (lf 1974505) (lf 1974505))) (node (node (lf 972878685320454280) (lf 927820693310300176) (lf 945846087204503572) (lf 972878685320454280)) (node (lf 11584834534455804051482) (lf 7379535384781250838556) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1777753) (lf 9371846809433940754486) (lf 1777753) (lf 1777753)) (node (lf 13946297033705294348346) (lf 891820487016497220) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 125356406571173) (lf 7822122127965194256400) (lf 9076680872263355498518) (lf 125356406571173)) (node (lf 1564857) (lf 9297996769550045495326) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 9298140911126400680014) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 1107960283042889736) (lf 3244301) (lf 3244301))) (node (node (lf 1548461) (lf 8043492068447412797464) (lf 9076680879959936892964) (lf 1548461)) (node (lf 128107668906183) (lf 9371873823335123632168) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892519) (lf 141301337702412) (lf 1892519) (lf 1892519)) (node (lf 3195187) (lf 90162369609740) (lf 3195187) (lf 3195187)))) (node (node (node (lf 82209907429036952849072136) (lf 3342697) (lf 882796790993436686) (lf 82209907429036952849072136)) (node (lf 93696104730989123407855638) (lf 9150296715071022415900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820693) (lf 9372026949020989390894) (lf 6241820693) (lf 6241820693)) (node (lf 204517485248564) (lf 137447141023770) (lf 204517485248564) (lf 204517485248564))) (node (node (lf 85837127663781805736280084) (lf 918821190502735902) (lf 1125997771565187092) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 7822347314543632957468) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 7896107285733515526202) (lf 16711885013) (lf 16711885013)) (node (lf 8389615709) (lf 1107994370789785670) (lf 8389615709) (lf 8389615709))) (node (node (lf 57727112241189) (lf 7379472327789397770256) (lf 945846087204503578) (lf 57727112241189)) (node (lf 46734412161093) (lf 9372062969021915398174) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 88519813898248) (lf 14967038111) (lf 14967038111)) (node (lf 3293463) (lf 9224119709167897591816) (lf 3293463) (lf 3293463))) (node (node (lf 1450033) (lf 7600833261072361553944) (lf 9224173768856100552742) (lf 1450033)) (node (lf 181425459019852) (lf 7600842279266732589100) (lf 181425459019852) (lf 181425459019852)) (node (lf 132506789388457) (lf 141298250317838) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375425) (lf 801731996492808204) (lf 3375425) (lf 3375425)))) (node (node (node (lf 30238650343447) (lf 3252619) (lf 1126007667169984526) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 7527046286976412385308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 7896107282434980642868) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672215) (lf 1044925284308811812) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52228882882575) (lf 981886979388424227) (lf 738672804676976662) (lf 52228882882575)) (node (lf 16980091037) (lf 6715371534432717832222) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694811) (lf 9371909862027747311674) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099733975230) (lf 1107960283042775048) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104447402149) (lf 9371765723749927010320) (lf 1125997771565187098) (lf 128104447402149)) (node (lf 179225630408775) (lf 7379508369780556333096) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827033) (lf 801729253485199368) (lf 1827033) (lf 1827033)) (node (lf 3490077) (lf 9076842994153359736840) (lf 3490077) (lf 3490077))) (node (node (lf 11879686289) (lf 7527082313574408159256) (lf 7305793456577180106802) (lf 11879686289)) (node (lf 6375989319) (lf 7527091331768779194412) (lf 6375989319) (lf 6375989319)) (node (lf 16175112365) (lf 2214805524) (lf 16175112365) (lf 16175112365)) (node (lf 3260743) (lf 1107993268392067084) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 109961364504713) (lf 3227987) (lf 135247849226254) (lf 109961364504713)) (node (lf 33538661834789) (lf 7527172385566955733016) (lf 9076743947946906239044) (lf 33538661834789)) (node (lf 14027448465) (lf 7822338316140471222316) (lf 14027448465) (lf 14027448465)) (node (lf 17114652847) (lf 137449758998548) (lf 17114652847) (lf 17114652847))) (node (node (lf 48929945329673) (lf 3359103) (lf 91262015455252) (lf 48929945329673)) (node (lf 16711622839) (lf 9150395794262824747036) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 9372062981116543303732) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315186392) (lf 882803394304573490) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 319523) (lf 7379382255796850196496) (lf 7748380190965030502422) (lf 319523)) (node (lf 17114325167) (lf 7822239229252087496734) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 8043708269816829296716) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 6124994647185017716744) (lf 3326211) (lf 3326211))) (node (node (lf 12483674284) (lf 6641530511643681980440) (lf 8560036937906308562980) (lf 12483674284)) (node (lf 57729796874309) (lf 7527172394363048755240) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908965) (lf 141298250317836) (lf 1908965) (lf 1908965)) (node (lf 3522857) (lf 127550328307724) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1215997190170869775) (lf 3514795) (lf 127550328356878) (lf 1215997190170869775)) (node (lf 103366442524836) (lf 6198817663272125448220) (lf 103366442524836) (lf 103366442524836)) (node (lf 119861130461395) (lf 7600869301964008489006) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846348531) (lf 91270269943834) (lf 16846348531) (lf 16846348531))) (node (node (lf 50031738740763) (lf 981868287690563608) (lf 801731996492808212) (lf 50031738740763)) (node (lf 12685107379) (lf 8043618171436002656284) (lf 12685107379) (lf 12685107379)) (node (lf 5973401625) (lf 9371864823832450269238) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140411) (lf 945863682545041476) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1324083581899038754) (lf 6715326490739862650896) (lf 9076689879462610255894) (lf 1324083581899038754)) (node (lf 1548473) (lf 7822338308443889827870) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 9372026969911710318676) (lf 6376054863) (lf 6376054863)) (node (lf 3375377) (lf 7231862342004387381256) (lf 3375377) (lf 3375377))) (node (node (lf 26941189316623) (lf 6715371531134182948888) (lf 9076689887159191650340) (lf 26941189316623)) (node (lf 114912455598217) (lf 8043744278822639026216) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 141302814277644) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 115454224056332) (lf 3391797) (lf 3391797)))) (node (node (node (lf 114361021759633) (lf 3441009) (lf 1107976775717404686) (lf 114361021759633)) (node (lf 135802102669491) (lf 6641584557038233780252) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330785989) (lf 7600878312461798129716) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511255) (lf 747687708901818404) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14765260957) (lf 1116979577059827742) (lf 1107993268392067092) (lf 14765260957)) (node (lf 4094009373) (lf 7896161312436369653788) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 9371846811632964010042) (lf 16711884953) (lf 16711884953)) (node (lf 139105067049149) (lf 1126015366369067090) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 57728185999399) (lf 8855211853688846254096) (lf 801731996492808218) (lf 57728185999399)) (node (lf 178126521434181) (lf 7379472340983537303592) (lf 178126521434181) (lf 178126521434181)) (node (lf 778333) (lf 137449759055994) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 8560090965708674318344) (lf 3424537) (lf 3424537))) (node (node (lf 7583703087) (lf 9371720692151699734552) (lf 9076680881059448520742) (lf 7583703087)) (node (lf 1679437) (lf 6862999537914772619308) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 97865192325134) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506497) (lf 1044926379994693644) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1252030385236410391) (lf 3408249) (lf 1108000964973576206) (lf 1252030385236410391)) (node (lf 9076653869361651826838) (lf 9297933718055750565916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 7896125296833490157620) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310421719) (lf 1157562554194542628) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 86441664369572614550765582) (lf 981896874993221667) (lf 891795194289274902) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 8043537107742221467678) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356819) (lf 9371927876426256826426) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 738665108095483912) (lf 1056889) (lf 1056889))) (node (node (lf 128104447402121) (lf 9371783738148436525072) (lf 1107993268392067098) (lf 128104447402121)) (node (lf 127007486189767) (lf 7896017203845363302440) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810649) (lf 1157533965012746248) (lf 1810649) (lf 1810649)) (node (lf 3440927) (lf 82464848592908) (lf 3440927) (lf 3440927))) (node (node (lf 1466419) (lf 8043591147639215128600) (lf 9224254840246463135794) (lf 1466419)) (node (lf 14027448519) (lf 9150404810258172526636) (lf 14027448519) (lf 14027448519)) (node (lf 16980418765) (lf 141298250317844) (lf 16980418765) (lf 16980418765)) (node (lf 3457353) (lf 1107994367903711244) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p38928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c667386b31a5d17be2f885970bdd2d5e6bf8d7b072236225a4c885128f218c3ff485f80ea334c03b89470af60d4419e885f02121c1c382870316b22d5c3268b48928f1c24381857b06a20cf4209810916a9217e2c4858308d61c24381858d0af60d441a7833d10be04245aa81eb00be251a42fc3550af60d4419e81090e121c1c38186f916aa2d5c2e083a90c6a1ff4441885ea68f0ea41aa846aa68b1cac3cf5343830e04ca9a0c36308d54cfe1bc835f2677498c3f84cd38e061c1c669870519aa16242c1933b0b4a19342358cc6a67b07ac20b863491272254449533b8e0a1c0c3838cd319aa0d2c1a2864f18ca4a4c11f5339a6720d821acc35926731fbc3c7812aa66f1e343f6c8330fd94cd6271846d08894cce096823ea6631cac3b24e1d9c3a1a5c70c47e58b2a1f94997c88910854cb62d38608904310dc38bc0011042216438b532b8b66188a3ccc5b507111cb6444872c8e231e643888378a65312841c45327845a04aa992c7030ab21642071c52901c54c8e1898106a64317843534a7fa6420b5c1698a7ea64329cc1708ac4a63f12f437f828b0606198c199869b0e4a1f6a988c42126214b5696a80daa63b1c0c312531b867a15ec08340e1822e038298bc6fb0a1e1ad42b993170dd14c662b992bd262f227c41a5315822e0ba41878352a6030c5c0a2930125f14c4e9838502a6230d8c1e4530f89aa1192348c54d26161a42986c3630a560fc2985c5230a4a0dba984c7d906651a4620d86910b214c1e21f84410c8a141a976d2ed06654c1609681948d230eb4201468d8d1a166c348530384924322980c27f25ff190c10c52fd913e1dba97dc72b10814be60a282768e4b1c9444052d58ae61dc444a883688b7143c22d40d5a5aa035297bc7d9104f22543d0445b8a6e116a117c2fb045d14c608b853101c5116e25c842f0ae6116c41b8895104d20f6394883d0ae54bd61708814a5e715dc20148158a3a06b41f587a5107e2052978c2850cca4bbe19992bd25db1f5c44fc8a1113d1d9e3b3875191161d423dfc4f5238d08be168828504020ccc11787bf112a1f62975c4db0d494ba6063881f0ed321dc3b452e78b420db2972c2c704ce4b8e323821a8bcb17943534d9f83ea0bb40968d9d9b3e36741a952e182324b342c48352a5bf18fc2ce52dd825a0bb411b52db8b3e167296cc2ed03ea0d4a057c119015d040608a8100a5af0d8c1e652d58eee0ccc39487dea5a7045408c89b0a5a31bcc31252cf8c8e167205ac11909ba02d2966c11901694aae08a831302011e4e9558792a597202440f52c98b6a1672963c5b30b394b1643b873c8ddb1bec2a086eca5871bbc2d986928f9722843e552c19026218c3ba52bf8df6151437652bd8df61bb295dc8950ee14ae6199886110c61f72959c89510b94a3e321859c9053228441448179142205a942d291027d21164228594a4ff1e543aac8590ea93abe2c68351069e017a5cbc7090e0e2e645c985c1172d050e38287032546050a3fcc8330ff1391e93987909c731c4c3b44e2b87e6493a390c7210f3137863cc873b86f61c4639087fa828704e438287030b0615ec0a1863f0b661b2c9428502828704e438487050e06160c2bd835106960cf413c87110b2e166431186250d961b341f981bd09c60ab4083814324fe391c6f08503256638ac07480c7008a1d9c38cc88b0e75050e19e871102720d2c13c8eaf0af60cf41a881070e0a1c0c2cc86cd055a1b2c27187090b2e18940de8623023e050c71c92b31dba1c6494752b38b1a15ec20192a98942025a388c7090e0a1c0c95486230c52166c0ce86cc8287047c3888142a5531c24382870325664aa293fc11f049649fc93c52b78b56179a3dcc7b90e331c6495ac71700014ace2c685830af6140c322859d0b6a100a958c5830af6140a957c477255b0dec21b87f38fe64aae445881ca5531b3c365859b254a1892404c87710114a9e1b0870d8fca1c34385c70b000149e608f9278a54b065c304478f8e421e3a951c64725430b2c366529fa4c6206a949c7090e0a4a4a92dc00124b604aa3a5c8890e954a7606480c4a5374a2c21a48239066208a424c8490b294a6632992978b2a10d4424c849252b21644105293836a1822948c5950f26222c422528f8f72208421a9271089639f42d48ecaa51b10dc104928b904620cc3dd4e39849638e2944c157028149b608f824b0b2a49b4104528787e60e22942c7070e060d2c19e86890d16128c13b47118f261c443db8208a507066c09b5281819201ca93fc14324fb49243db527b833604ca102c2050f6e1c443c981409c73092471c52798496082293bc8490b2949d63da927391121e1a938c223040d1cce4448732a497492c404526f8e121c14303526d909249ae42c87b88e2721dc389524fa49e0f72406c833101939be73781571d8d1c561ed88090e2a49a63898000a49f493c4045267a4a2201a932c80524c722243f252618e0e1c0c24f8688a4bf050c92ad2550f251c762ca884b0e371c7438d8000a4bb000492dc78711121c2a92cc37b24af1fcc92ac7110e1f1c3c0005253908a494644587f2a49f1c54423c8470b2949362508444a49721dc423524991161e4a923c7090e0607443125245823e050a101c1210405490e0908204a483104c0f485c50c6548fe1a7834b028a063291ec37d078d) (ReplayFast.packedGroup 6 0x188a031c7090e06160c1a8834500c6039457840f98762007a031c7030e1216341a8834f06960d1419e80f900ea08d403192e1132628ec34183590052358c04d8d948d071c0c38387091aa20d3c19e8345069603e403a823525c228ec2c6835100c6264c3828d530c9a193c69f8c9b261a345c9a680071ac6009c9998c36846b043c38287030e12354c29082e318ae34fc11a872301b21a0c3d083588d071c1438187091aa61484171800318ae34fc11a868314761c1c6a884cb052e20542c4858300ca326c1a5834508d608fc087872301b216341a8834f06c62f22391c7030e12000c62b8d3f0d0628ec3828d530a420b8c11a87071aa2132c14b881500ca326c07c86f90b12160c2bd834b068a1ddc394889b08d608e45aa835906c6345c42f86d904161aa43914b558e0a1c0c3848d530a420b8c0018c571a7e08d43418a3b0e0e35442658297102a16242c1806519360d2c1a2823f08d616a41ef926e902b043c40a423581f201d438487030b1215ec1a8834b067a04145aa80b90176341411a8d4899a7130c087829700ce20560558d7f01ad1f6610582cc8d0703e403a9364846b08d40598a3a846b1c0c384833d0af603e403a8351020a2d543828d530e0e35442c4858300f201dc6a18cd3087212bc34386830b3a193c2308c9b0b52082c11a40f98e0a1c0c3848d530e0e35441a5834501f2193c11f8c9a81f31c1438485a70c0e1c2438187051aa61c1c6a8864d1a7e03e42c4858326811e8638487030b1a0d441a7802926f11dc62d4836e834f16a41b640f98e0a1c0c3848d530e0e35443b881a701f22052391cd050d66141c6a441a78e121c0c3838d5126a617bc6df80c91ca503e609180f90e461e843818709025a30dc38287030e12354c171858d06a20d3c02f8993004e078c0d347718fb216341a783510e061c243828d530a42043c07c87230ee23ae43838d510c9e326c5e4d3790e121c0c0238027186e04b401047d981f21c8c3818709179234c438187090b1a0d3c1a8806313261c146a98521021e03e4391877117923ae4014835918ae34fc2c487d925ad2f26384870318ae34fc2c6834f06a2018c4c988110e0a354c29085890b062f24235835506c60d64014841107d52f26381870906a20d2c2c480b71476019464d858d069e018c4c98d17269a2f240968027186d34c668b87030e1216341a7835100c6264c2c4834b016e35a40038a3a98af1c0c38487051aa61c1c3268d5097931c0c384858d069e0d4403189930b120d2c6b18007016e28ea3eccd310e061c242c6834f06a2018c4c980f90e461dc43828d5305c6148408785830af61f641b18359005203646d381431b8e141c9b348158c9e326a3ecc5890b0611aa07cc7050e061c246a982e3021e1c1c6a8858d0b12160c1a8834f0eba4df464d80f91476132c14b80a9014e000c03380631a7e264c00280071792345c3ec8123025a30dc013846b03c60d541b18359082220523ecc34b068a08fa07cc58906a20d2c059887f0e061c1c3848d510df216341a8834f26fe350c25e87d91326018c9bd8015002e2f242f782951b7e386434d80c901f11f6638187070e1235449bf8d430fb20a5498d8bc88fb31c0c384937f1a861f6408787050e061c246a982e30df2315c199883726360d441a58589016e011c01087030e0e1c246a884bd0e0a354c290810f0df216342bd938116aa150c2b98411081a0d6469d93630762100a9c0c7090e0615ec1a8808719a60bec9918d04a6370d441a58589016e1c0c38387091aa212f441b87051aa6148408786f90036345c20a85730a864c6c5aa537f8e061c243ec87051aa60b8c08787071aa21be4044808b16aa334c145830506661c0c384858d06a20d3c62b9378a6fb1c0c38487071aa21c143278d5298af1c2438181e303ba30dc0cc8c56a6f7005400b935281f320dc3be87050e061c246a98521021e1c1c6a886f90b1a0d441a7866319a6021c5aa85430ae603e4026937980be264a9bbc1110a42019475c53758e0e1c0c2dd826d0c861a2a9adc11126b54dce19980a90fb61d7e441875ea6e31f6c199536f8b42179a97bd2f706654db638487030b6a189298ec70926394dae08880ab00b24da63af88830e854d9e27c8d488f931cac3e447c191421f029b2c3510696162405953638b1a160c1f85355910e4d4641f8762a69f17149a84eb985c6036a5abd34f16ae3ae41ce8ec6a6a71c2438193530b824d529a9c7090e064d4c68b53618ef620d29afc57326bb1d7c44188388e4f1c9c3a2477b91421dea9adc0ab1afe036a9acc7b710eb222c43a4e6b823a04847354205823e08129a7cb5707464d3a9abc11d24ba04a29aac5c717914d4e2e18ba8a6a300246c4534f87263b529a6c7090e0e17bc3818d5114762f2468b85c7001636229a5c7090e0e16342c4834f0696062c1e485b10bcd08d61a5834504694d261e1836aa6731cac3a45253a4a61652959d2b30f41492e12581431dc934c62d187090e0e16c40bb85e89a17210c2ca49018b2a492c1ec4359a692087438287090c1a068438189010e0e34cc69a8d310b1a16242c1864d1a4e4d2c93785970b32167c2d2846126721a5c2e08d0b078e498476583591cf94ce673c93391d8d4d2e3828709036a18329a4c7050e061c1c6998d350c9e320a6bfc771112a1d726bdc72710c1)) (q (ReplayFast.packedGroup 6 0x1c0c0319353179a171468d4849909210da68ad29102812f36383870326a62f32426c84d0b292f1e236837a9313353c5e385c71a29034e35a86b301a525964b28989007a250a698c58d0b2e1c2438287030af616d420186290332182268ec11f2509259e39e8945007a259a39ec03900762c32389c0e9008a0004389873c9a2f043c03382930155342600381e3004e4daa682c1f700bd328621581fd00c130e621085250b2118ce3808632979f10a402f4bc98a5a1b8a5acc705054a1a8a5abc64308892d5617186d895eb18fc5ce4af18b424d2251ec08b053a1be251dc5a506d522062d2836e90c3133c2a9841b0b21217e1ab840f07d51ffe2b9936101fd1e7e260835707491e1608782d5017a035a3b2c4bf00f2029a3b1c10f05be009c06d4749844608b48674747800238e40604745852e132c388c57326ba029a37cc4d301650d46388814083d316941b641098e121c1c2d780f7875e4dba072c5b901ed034e07280d3021207a41d78d0883d3042407280d30e0a1c0c3838d5500c616242c1834f06960d1411f81e91942170c5e78195031a0ec400d888108d628f40348d408213039438287030e0e35540318d1d0b8204240f4ce790e0a1c0c1a583451791042638380d301ca1c242d787fe81eb169c94940e58e0a1c0c1a8858d069e218406980f501ca0ec41dd810881cb1c1438183450b060d4407a80e515ea018c02387071aaa347401085c1030e1e12084c7050e061c1c6aa85890b0611ac6a0810906960d142278d050ca23b047638ca10d2e08e476586490b724982084ce0b1c3a112c2dc8e1501ef190493040f58e061c141a8834b0b1202dc51e812301a6018c2c1834501ca03dc57a806700ca3504650846b0b5203d40138029187234d40968363179e217c57840f586aa1c1438187071aaa018c1a5833d1ac603d40028d1d179e0d8c6cf8a3a81a71c1438183510b1a16242c1834f06960d140698061132a02dc0728a3d15ea03dc033879f1a82042498883cb147616ac0cc931c82131c0c382858d069e0d440698061132a1c1c6aa80631a3a17040848deb1b1201246df4109821216a43848707256d042638187050b1a0d3c1a880d300c2265438487070b120f240848d1d16ae168c95b41098b1216341e487090e0e2d542f7859f269503de6ca8d690092372a07ac4cb082e07ac08985c1000e01641d487490fc6200a069c7050e061c1c6aa806300061d942e085c31a3a2f3c0f4801b003228f44ca8111052e132c20b876300b24dac3a387490e8a20fc3f188630fbe21043b080a90e0a1c0c2bd833d06a201d40848b590df2160c1a28d9101ca03d407b8af50666034c2b947638e061c1403187071aaa1d942e08d1d0b862f3c00c8995003628f40f4800306a2160c1a28d170ec6039457a802700ca30e40968ca08ec7018c20b87050e061c1c6aa8a3d09960a5c08886f901561d8c41f88650c61345e03187030e0a1c1c6aa87650b8234742e18bcf003628f42df834f069606343cf88818e0a1c0c3838d5506960d1470e823f1bfe4dd465082231c091e7e382870306a2160c1a5834501ca08fc57a806519411d963b2879f07861c0c38288811a2e2f3a440c1510e121c1c2d5859f0bd11e7e3b281e900c61c1438186f906a216341a7879f0c66105c430c05f13291e7e3b281e900061c1438187071aaa0d2c1a2886110ce218c3f1879f110228f400d8bcf052a05bc0918bc99c3208fc1168ca091031d844428d5d1daa1c1438187071aaa1be42c4857b052e132c34d80a90cba120c03a8bc883d3018c382870303d207ac5e7801913291d9600187050e061c1c6aa80630df2347420984c70eca28f44408e191a0a0ea4400883f10ca18cc92081eb179e00544ca4d058e0a1c0c2c4858306aa116468248818e0e1c242f781870b561ffe2f385a11a111d963ff80750e0a1c0c3838d551a3a131c031841300061c24088829701521d943f1880307520d5444085ef1a2f061c684c7050e061c1c6aa85890b060d2c1a2823f08d632843288d4091031c1438187071aaa1be414b8d1d098e000c3ff8075022202a403184130eca1f8c42083510af60cf444085731a12041c5ac4d099bd603c4729488180c61c143818d1d0826000c3838d55098e01d4088829701521d943f1880307520d542c4858308aa34123ffc7050e06347400183510af60cf40848b5926ca28f44408deb0ffe38d2440c7030e0a4d9451e8d1d00061c2438385ef030e3424382870306960d1411f888119413426381870526ca28f42bd833d06a204245ac8d1d000638943ff8dd691031c14381857b067a0d440848b59045a37d46e587ff81ee043438287030e0e355426380630b82104c37c85890b0615ec14b80791a8a12cc32e869b11022214443888310c620fc41c87ff0ec615cc1d480ab08ae0d54682c46b1a81326e2d5862298af20fc3a34c3783d6105c02a4bc9896635125cec5ad0b39174e2e9859c96ab018c38287030b1a16241a7834b032a0f2c5e78af1a69e347252dc4a1012128ee38487050c19264e1d8836a8eef20fc3bb485f8e121c1c2d785e88f430ec4011435986b22bbc56380bf14b50d661ac8b39017633fa3c2cdbf1ca6032470c472b8e0a1c0c36747298e561e1231ad2b90c691c8e1d880208d07018c38387031a12170c5ce4359817a02e45a942358b6a) (q (ReplayFast.packedGroup 6 0x21e43ca53f38b624fca9fcd06307263c0a9fbc24102814fd623b8378a7e705dc0a552eda5da1baa9f8c2a103254fbe94388a0a7db168c0c383bb0bd54fae21993e987164f9e2368386a7cb0f7c1b753e38b2e0e129f0c22d1f294f7e2509329070e106c1c393c3076e4f1a9eed269277a202493053db8c8a110c220848d278d4f661ff93aca4bb497409353d78a1e0d829eac29f0d450ece1ff83b30709492e2db814b0bc6189a140c3f9249509f6140833704f9492e9258376a7a70e441ae53d1837a49129e7c161028149861c59260a79b138c23693c2a7970aa435153c983121a8a9e3c4fd09fe16429e2c2511bad4f0e3228444a783498c1ae53bf8866207c40d880924c60f64975835aa77b1c341ae53bb8ff20de29dcc6e50cd905ee2d881cd02f6052a9dbc44f08654c3627a930ca76b09349c853b387864b9a9d8c3b106d94ebe14b87e0a75b0eac1c253ab8b5e0ebc1c253a982aa049a9d3c41906d54e762d7939ca74b094492253a38f060cca441c87911054e863239392a73f093c12287e0a73b0ebc1c35253a4a60de29cdc3df088e0dba9ccc2a9272f13443515395844604aa9c9c5a10b39499693283d8a723088c921538f87164e36223836ca71719ac2e38140a7130e441bc5387a51a1baa9c2c39d06f14e0e120938182a205329bfc4f5086a113c86c537d8d2e19629bdd2570b294de61bc87f38fe610ca9bac09b26df020c3aa92b4a6db1c6c9b3c7bb24854d961608218a6c30a6c13d535d80d210ca9a9c22524854d3e35d859ca69b166409b534b8b5204da9a4c53305ee0382378c6f10c454d062db81cd02e2052a99ec04900654cbe1fc9258a64f0e2c1bc5323a34e2254823532188ee11ec8875261a4c20e1298ec44b089e42ca98dce6d0fc14c5e0b38126a6230544093528788da4a1a986c3dd25962282980c8230f194bee1c5835ca5f3113c11292f188664a2e9459242a5d70e2c1f98384a5c306f496ec62d0c4d4b662268d16a5ab0124934873700654ae61119275a48649d409552b78c8e09ac10d52a387b24a4e932835ca523112c219528d907a22a2944c24d1a9d4a163d7871ea4e31a5c2278658a4c30fcc1ec5257904610ca925c3d907160f7c1b552478e1e490692883789a2f10cc94f83609a1308243de880e99a71b943334b55843a04aa450c4f5086d22561fc837a911718c4444cd7b106d220e33684370dca138c3694877860e4bc2436c10f25a9035608780d490d30c0498b4863882a34223a2c1110e89217e14d930090b3146c6694851898a345a3cfc40f0f3d1d960888764909f145c42f483f8dfa2d52419c707264120be15092d88fc70a6c97c45e58e0e179234dc6ff0d35036608780d881af043c06b40db821e036a374c6fb0dd11bae37d86ea80a7044c0294127823a049a094c11d02510166089805880ab044c02a462f8e0218ba055c1110155029608880a4814f044405340a38222028a054c11101511b6637e86d88c631c0431847d38fc61f4a3d9c7e30f651e9e3f187a68ef31f8c3bc4819907e20ba400c83f10311f5641f88008f0720fc3c140018faa00023dec7d50f791d663ea87588e9f1f543a747318faa1cc23b6c8330ed91d5e41987569027218c40947af90c61eba3d1c8630f4520ae441882a8ffb220c3fe47c591061f12408c89510211f3644a87cc905b2284416484b90b221b23b5c8590ed51d3642c874c8e6f21dc39b484191162142397c88b0e5d20ee4448868907322244274595909616522b9c8410ae520de41d8572906b20e42b947df906e15ca3eec8350ae50cce3ef83328e3f1f7419940018e3e000276ac7091a621c0c31140fb821a03ea07ec10d01f9015e08980569d83048493842078242081a0a0c11f028104f608f813c827f047c09f40ff821a03fa5e4c70517913ae638392ea9a0b046c6824bcf82362f3a37cc1190df130de0898c368f0b14543c24e538e024cf271cc11d264d389626a931081c7045c0714e1d822a4c8a70ac4212619382e15092dc80bb046c02e405b8236016a030c11b00c1017e08d805e81bf045c06f40dd822e0372082c115020938163809240816f046405b40b1823202c2059c11901651a9e38386a68d4b1c1c35246a38e0e1a8a350c7070d411a7e383869e820704540814107822a041a37bc7030ded1b8e38286e29943046c6504a3d823228f26ffd36d1aa937d62db924682db05b43edc3330fb61e76441879c9a831b5436847e1866615cc97d87e0908716546a088428faf1f5c1994deb86661f8c3f04dd7823e4a226c8c4771b2116262c485830af611ac28384429b97191496d4da78c924b6a3d4c8a10f51367e08f83509b2b04849464d9189e64ab26b4d26707b9358e12082169abb19242ce4d559a621c24381858d0af6100c3114d53a4a21eda6a8d25706ed351e08e8d469a33120c1bd4d0f8e0a1c0c9514cc38e0e1c1468c86ad1a1d2c966618b25007225d26a7c6970cd535361bd866b0fee21e642c887882570474095488d90b222326a4d24b1d61082609082089a8f04ac3c3c595265e1e1a031c7070e06018c6a685c317893516384870500c6351c3578cf89a8737849224d4191121e1c0934d3f89ea4aba680d2490fcd336e2f984f907b91cee39d87bc972f2f34384870713121abc5cb8d010b8e336a4c4c7090e0e1c144c44bcd8e0e) (ReplayFast.packedGroup 6 0x38726bac4df0d4d35564de8b7d00ce297a6a5c63f258d35262d586370c4d3516292852b088534c631b860a9a371c643a88045250e021268bd1290896449a031c0632811323e03193de989b018c9ed4c3980c64f1a590c0631871218603188608d23018c348482f80c620ba2c8c06326290d4e0318590847b018c1a9423b847a0cfc11d4aa181d20934590498993122d42501cc8f1406019c5504ac581762b12625cc4b189a1ab4624484382a2210a68ac3611a271fb44374d11904621ba687c35f1a0f4cdc0944d0382a204d266ec44f044a3232661c30d0dd531e62258d16979b152418687e08fcb1f941b04bcb913e1baa584cad1168202e46724b0594822c2405e8b04978710e42814b9b908221d42e793830cd51f9608e87e497330a5c265869b0c6622166bd8884972f047c68a4b8382c204fa1a8c11f090609441a84b5595ee2e3c03c89be967309249214b2f895609e24c4ccfd01722bb2424c71900851e1e0ab8d1c8ecf09ac047472b823a1e1c094472389ea10d2384c72510691c1e225835e8e0b49dc381d26b248516363f6835e8b1306845aa458381d2031c3b38084869f11ec424434b965e2c6403d89b482871ab459c4109888e0d7a07ac65d0dd10396322859c81a703ec394857280c735542c681090b4a1c2438286090342018c1ef80f51bea034c1f9834b023a050c48085f30b1203946879273272a3a0a0a1cd550b1a0fcc06980f51bea018c1ef81090b4a0d2c38487050c1206840ab89890be6050c2c4434b9cc6047c48085f3028639fa084d36300c7018c06980f502120d3c1a58df5031a1c0c1c58bcd1bfe1c2438387050c1a51440cb8589172e1abc2e285c1173103966fa80d31aaa16341f98dff037a1e4440283d709c61cac47e8e9a81a735542c683f3021203d473c811d0b06039406989008b0735542c681091bea3a5c07a834f0696063473c83f31bfe06f42d2926f07be3abc2c18807249204fc3918d7481cb04240728ec69313047442148fd82ae04fa381c38b0e0e1c144c485c50b822f2a2c6c063071634c41c2436582ea04ca084c063071634c438487070b3e179a031c36500c604246aa457b845a04a2031ced500c603d473c83650b4a49bc38487050c1206841ef83f30b062014939857a8b070f641eb85f309c61cac771457b9c7238621b2c7090e0a16342c183650b3e0fc4303436580c603d473c8ec701ca0d7493180d3023a342a072c3e71b7d034e2f983651dc5018e6ff8d310e121c1c38287030b1a160c2df80d31aaa03d4072857b0e562f0c47e83f10c0e1664344868b08da48fc0318ee11d9e371c22583e706ba4a7c21948fd9786034c2bd872b01ea16fc69887090e0a1694304859d0342190c73588fd00c63ac473f822324b523f607a834f069637d40c6457b9aaa0394958433da536081a069c0d3067a10b42c1857b0a061caa2c4c1a11bfe06f407a8df51cfe3a6c0ab81271c8e04fa069c0d31dca37fc0de869701ea37d473f8e9b02ae173c09f83458e42215a19ec0d3068a3b84698833d0c9216742d28588867b03d473f8ee50d2e16fc383834f06960cf46fa8e9b1a92063413c815717210d162df8707069e0d2c1a288fd1dba1a5c6aa80f51a1e0d9473a82371d4e088c63c83b11b0606540b38b8291fb19140a187030e0a1b2c2718d3128a216741ef85a51a621c2438186231bea0fcc744929307ad1a0e120821d042d0d962c6858307e25142031cb9b00c5034e47e8dff03320d92031c68301a6018a1b2c7090e0a16342c1860d0c120d941f84bc3833a37fa5cdc7090e0e1c145e180d30d5a340c68385c317352f0e3828d451986170c5e186af1729330e38387051a961abc67d48fd99ba16fc38385f319863b2c07a869711fa211442085cf1bea39bc7444cc38be61aa438387030b0615ec68886971a36141c6614d1181ea39f408e85950fda0d741f38dc299bb16946ff87090e0a3444304819719b934462d286a91bfe34c438487050b0615ec2ce8609032e3444280843b06d9337606987050e063372688c7050e06336468986af1a21337666f86ad19b9512e08e944aa87b50f431854598fe60dea333c6970ccd515e1ae9455a66e04aa945c43304464a2aa29c3df06b951466ff87090e0a1c0c3068607032e1664366472b9bfe1c2438287030d961cac2cc92a4a89f223435c544d87ce4b62a25c7e506bd51262d3859ca88f4fa42e7544589e610da6a4cd491d35510e09394418f1249240a0543f9082173a92ad255028150f66bd88a6a87705d40a54d89872236229e0d33b06ed36261bb93c10fe135d6a1d8d8902ae35d2a1dc15502ce3a5aa1cc113106e20d4393875f00ae0cb405554378afe15dc26c84d3262550d62918506a8670c74083543180360a9c05b542f88da1102a16c6970b9550ae1c585eaa8531a543354d539aa6490a71ac099004538ce71a8e3306a5509e23d9374a84b224c984542388f610caa10c44709c6110aa0fc2410299507601d8056a837092c0a0541984a20502a0bc46d282b111c22054138b561672a08c46d088e10f2a07c341068e08e2a06c3f30c55502e1268208a8130bb40f68352a80f16d41c24db79b6e36d41a94e4f9c9e39341a952d183aa4b42a02c6970b9d500e225865aa803092c92146578d2e195a9ffc151027d4d96323823326c94ff626c80b2a7f7)))) (q (q (ReplayFast.packedGroup 6 0x22b440283df0c16183c0fd8ed505e2186c11e82c9033d20163a9811f0242201c93291cd0b5206d409b821d0b260f64402874b290d522e31b8608900f111c019811f0242473422c90be8067048408f87530b26069c3b8838b07be0f64403880524a21cbc3998377239e047c09083b11e960e2c3a985a91fae52340d0948b0065523e2da8626a91b048408f8fd71e961d4c09981510022522e0249054a4cb164c1f3926506c1522622388050e960874090811f290f42fc940915ea90b04dc1508132a90706140995481886a51fe688937ca8fb061409a547b87460d72a3cc75307be06d43055477899a12ca483c11f02423ac448394710ea606cc1f98341066a04dc82a915f1fae0bbc1fc90bf239e0324a038799179e22bc01c88c10aae041aa3ac049002151960ba9464a8e7136c35354718b4e1d4aa37c52b06a5519609982ed026924562558094920f1d4c2d381b3026e0bc430487530366048408f82e505de067c75890bf0c363f5c46380c922bd1cc639887ee91af1f149b8475391ae1d4a479c8f3120e199448a4753823a04843a9811f1d5e465aa31c2a7011d51862de814ea8a3026c00954318d2e3b2c2e753db89e65142991c4dd28614c362a68553088923e61c8835e8ea74f6c090811d023e465c8238753234e4c8ca31910b04e2098413a91ad03a216dc048915107f24c348d488f9235e13e4a30862b1206153c37b54618b6e0744a3085790a9a15644768625249622e401b88dca8c3074437b9460a61b164c23b930c91f3048408e9047234e22b408f919703a216dc0a583f927b64f0ca1b84ff09fa0d4c47c94610d92067c0fa81b7047923e646c862711d610ac01b88b6919f233c05c88f8a8c74c8c3a9946328c951b62209435088951ae0e481fb02955196090811d234e411c1fc811d0242469c9ed88db090646b423c91a90c82047c8cb88d908821114291854d03a2141c3779460a8c70474090904701d24542991c11d02424c8c8a847db823a047c00282930fb605a2991c121023a411c3a991a708da518c1bd87f5258a51940de8045264603a48855465823a04843a991a708da518c1bd87f710f2519408f919728d6154ca30546b8242047408f9467232d51a60bf814aa8cf16dc315546588da090408e81210dca1a1433691aca8c704740908753234e0fe4823532388da04740908753234e090408f919704ea46b446b932307e6154c1bd87f710f219b437294618b6e1894a2fc41d08054c8e090811d023e465c2db862b0dca19b443d87f926455176215924b83fa017a46bc11d0242047c0e891968ea7048408e904711ae11b4090811d023e465c2de82410ea60fcc763838b03a2189c315814b249618b4372868502a246ac8d685cd0cda1d5e43c88528ea70474090915108da047c8cb85bd0482164c98691a90942127c88591ad01d202143a98757258a202443d804507ba336c33681bd09c646bc372814b0c8a0a6c369830f04f5516e2678b20a8a30f74965d2cb086d4f1e14f86a691af4f1c2718121023a047c8cb85bd07120fcc1c3841b208e4f6c2c991511f920f740e888071016052c39787190ed65144048910b01d20104061804900523cf446b83b10a4a0fc2a28c1510716047409080990036004c79e48e191c21abc47153c78242047408f91970b7a0e241c3841b03a2052c14d8121023a411c9ed915128a2442c07493c711b9514608e81211f92454482393db28a246a4048801b09ea3cf402e80491171514621f809109aa006c05b54098b7a0e22046c319011a155c08253df8aa2041a9edc11d0242047c9ca9196a78f13e427a91af278646a29cac1d10b6e4e0c7588319020d4e0e2ad855d0c550b9e0fa82e704794c5622c835ea53705dc2d885ec9dc310d445dc74f104922b609088ad023e3a0477092b11aee045c08d8da91c06377445d8e42915b4e0c3b3811d023e22b498a8dcd25364cda456c349022a045c1a1834d0676047445692b11bfa38f46e98d9d01d2032446053838afa046c08a81170b1e046408f8e011bb238fc6d180c9115e230402480e9007235cc71388c7003e02449b1c37d08054cde7118d6b2563046c08c92b0a62b368c3b38d96a537046c08b811f009222bc45e87671be6032471048bd9c7e032470048bb8192012445748ad8236046445d8df91ada373c6cc809b009222b245dc117023222f46c78d651b92032404d88ba917b045408b80e9118222f46b080c91acd22f608a811901d222f494d809b1b251d9e08a81190ecd4ac60ba801ca537046c08a80e9009222c2772cee506c149be16585049b8f16e46e3523f87be0d82772d29f08693b8e23c92ac9dc3048408e8e669dbb19242204ed585e217e45e487709d9f182430582f10a5e1b8a765c7f910a93b1e2de83849d630744757c5b7029d3a9e2ab81029d3713342a983529d2f16cc37786889d13191c10c4e83a49249441bc8663028139fe32382169cfb047c12492548cf70a7c9ea86a70ce619ec96d4e798cfa4f5273ac4cd087212ba737c2ed05ce0cfc19a821904f539ae25186410881179615485e49cc7019425f80a69c8f209c0d54e19810e02ca6ffc55506361a1437b434582c2173c1a281408bbb137c05945d38bba174a6fac0b3016e2bc4233846b0946190429184449b8f12ac1c44dc39afe029a6dfc783107a013407e4d838aae) (ReplayFast.packedGroup 6 0x167471f8e4f1c7a39440c685a502ae3924230844b17755326320849f08894ebe0248d6c9a6b07ac318488b83d6105c4454cad89964eba4cac21b0b3a111413594ca92ff3954a0581ff0692045408b833b023238fc13c824b140e2c646568203154a532429e830d05b61454a6a497d92fa1acc356897e92fb25f435a89949a5b001c60145f18be234b435a8d34aa97001400e8d6ca9a30a4ca6845f18be21ab43578ce4aa9307440a552cba5960f6a6dfc2ff1b7d1a6617f82d50d3236fe6df87d105792d4e3bb87848287050c35986af16a5050e0a18b30aa8f045c08a8119132e12fc2658a512a76295aa95d331267254aa661c54919852bb60f584cb052e0b8caa380f301e203b41998c5726a22bb2aa3c2e30a42105c0f584cb052e1f842b980ef01d64ce461b80c90e89551608a8b31022e0c3418283592a6232aaaa1d35118ae1324a9655418b16045414985e515fd54fe2c58349115654f6374865d0d4554ee2c583490cee1a8aa9cc115022e0bec1808b232a6f54c41ac55298526079c002833329a2315ca9455358b164f52a99cd7b1ca554c62c5867927a954be2be834906761bdc13c86470da154b600384152a5702aca94c0c900b1534600281e729a202aaa93c21b0d0a2d5aa92c11b0232007aa91c7c104ad548608a8117017e02f43598a58aa3f046c08a894103d62ccaa8ec115022e2cd405d8ac2958b045408b8ac4aa37046c08a8941082e103459986171655268e08a81170232268c05d89b495db30dc06480a695d7046c085811702322afc5768aeb127226b457482af05661bf414b81eb082e54666f588670c612d3e57580b9169d545e05c852116a126de08a8117023226dc05c89ac8e131bfc14b84cb0e121a6a9d1c07705124e8c07f5515822a045c35a86af13112cde08a81170d5a2b165628b36aa2709b432182170c8609b437785b70d160a94a8985b70299544e2db826d0c861bbc34592c309a21a9c2ed859caa2309b4a87c6430435543614c827eaa1711dc9db5509a9fe1fec1bb550788da526a38bc717086954161e6842708421832929c2bf043122cea7e88b29d571da40614e938722494a6c2c4d9016d35c67498d8502ae35c2749c15502ce3a4a73dceab044639eaa81c4bb0a7e15caa80c2a50d4d53fe08f8000a9fb0e1c20d8388a9f718fc36952e9a96613dc97454f990821e22a7bd2b50e9a49ac03980bd040d53d61d88386a9e7157437b54f188964df2a77c3ad06d93a6e20c86451a8a19149e18e9b088553b61ae83d106ed53ae2268434a9d31d343c554e78b5a4e4aa72c5af075e16842f54b2f8692045419d8119011e2cbc04854e38dde4caaa70c5b703a2189a6cac47b1b29537e0a885eca9bb162c2c2846506cd536e08d81190039536672583931ad9296e08a811914b5535e2d986410b39535606b80fb0ef61dbaa69c3791c9553463af9370a99f370c06d54cd8a920c3407e54cb8b1615f42dd85bd09651ee63dc8208a993019410154c7823604640a88005004a3582a62c06700ca343aa61c3a3072235f2a60c64705821b32a5fc29d029952f620f9488a9770a8414c814ca973166417682f10c1d52de22c94b587461a5c1af94970b9d2f0e291854b178552ce27b8436a9630eec1c24d05803a008c2148d04a95f085c172821aa95b167ca095369852e132c05484b5a6d2015a258c4b50aee12c2a55c3e107ca20d2a54c29b03de05140c954a78aba0412a52c649294e086c9558313020e1274a5254a78c920c640468107294b154422254a389ee10d2a50c4d5099a0e1aa4fc4af0c9239baa4ec1bb037208f2a4dc433253f4a7c1af549985e22f22a4bc7ed10a952562dd92dea927134434f54718e5a0042138c271029d4fce23c84329d5f1d3c3f749078a6603823a9c5a9026900ce3a981b500661d4ca38813291670f341c34033806622cc0e781c90ea622b40b98145120e08f2475c1b5033d2366190855d020d22ce3a981b5033e067445948b78d2e3532459c753006622cc0b9819b116322c40a548b3833600cc3a988ad0b4e04cc09b817105ca08f41878eae9163165c09948079166236440388b0916723ac459803d116d23ae01b880711d505de0bb85a3026606649f95491836a169c305548d8b462bd2a44c1f100bd3b962258ee4a8f31abc35a8910a8b7153c36486f6a77f136c26b81a6a4cb15646c1c31b0ded239e22790be91a3152c1a984cf099a069a402c54b28b514a61f3835c806720140e581bd0242047c7eb803307e6164c82a83f9239e074c2da8529008e00e40248f4b280e1e641c583b108da47341f3835d0fce234488c932923a2112c9df48d18ea21d4c4568d1b0102090404c8907003a061411e48b5836a169c3074529823e0484019905507f2473c2da880503960fcc0ce94070f32457c2678bcf116a22bc45880bf01d214a445c91190b0215e49948502915f155ca194529915a02fc05c88b9115e152c2948352900b00cc1f98121023e20140cf905507f2473c2da94070f32189c6c1880711a222cc01e88b091a307f45e74807807600e44684805836a1d4a019c11f0242201c7eb9265239a00cc3a985a90b2606d40998137290a2014473947929120f62a43c4f3086951e63a985a907be51e4015836b0bc607ec45b8019032520163a9811f0242201c93291cd0b5206d4a4281370266)) (q (ReplayFast.packedGroup 6 0x39e410d494b84ee045408b898892930c04374493f8b160d241a1858500ce019411c846518d11f4693e81408f0f4a043a5870a8cdb02e454d44e5822a045c5a7435184ee045408b8cab163202ec55242779b3209dc2c583490686163c2c2834d06760d4427283f10b4a1e1c2cd86470c8a18fc7278e550d461f44336836d125f162c2c284648cdb163c2c283f1125e20743368432925f0e2c49747d19c86163c2c283f106920d0c23684771c964e741c38e511c2a37e411c869719b9139608a835104ee0d241a1834d067604643e8859b0b32191431f8e4f1caa1394a6e866d127e11b423d80911c4124fe1c58433103a24be92888431ca20ebca6948438d2e2e6a336c44f1bf113961a4858b04ee045408b87d10c7e1a8c19d8343069a191472786a91ab6046c08585850232392423083e70cda3384691898b159a2cfc5168d2505aa14f427284cb1b7d1f4613b86d1022e0d442c5834902361f4472a86a30b6e52b42ce8e510b4a180434b8e4907ce30944c6802715a51f4613b86ef0da51e1e36886d30b6e17fe2ff934e8cdb11646fc461d8b3e18dca5694d50d76181a1a8c1151c7e09dc2c5834902360cec1a883df07ce39242d2861d1ca21a9c336819f0c16186c30a8dcf1a96167472a86470d2e390c13c824b164919b608b8e3f0c3a3944456834902360d340d081b51c7a06340ab812724e6342c1e98a6d0052253230ec3df07ce39242d28e3f0692046c08b8343069a2bc46b68d31036a38f40c58df9047e055411689490052297a1a8c27706a213be37794fa86a3045413b834906860d3419d81191caa0d4432386d10da61b54372821b048209fc744821d09de393c30e886b10ea19b434cc46d0121187632b94030c07394472485f18b564e4a277c2770da61b949e18443295a11b42238e510cda4df441d887289db06d411f43518692162c13b86a3022a045c72a84ef1c7e1aa46ad810b06760464721827904961a641a884ed13422ac452384cb0d2e14f47288637295a2abc35d888b0a262aca276c33b0d520d2408a8343069a009c28a85f10a7a14e42768b1d16062c6c727861d0c0603922f8ce430692162c35185f11ca90d4608d8115022e163c2c2896f12e224fc497897505aa0fc429e82ff0d2e0af42d28e510fa218dc2d585e90bce1e0c0a8838b075e03ec1a88e4a8d330d242c582770d46045408b8e550d52046c1a1834d06761b4c36786451c9e1394276869912de24fc497897512ee0b5417f865f057a4be45a987d08d33356c08a810b022e04642f889a115622aa45238aa5099618146df82d314e117c66ad80270be206d495c8e3c8be3009c08a810b17fe2c0c34c8bf289df045c71f82770692046c19d84ef0da61b3ca7d86471caa390c13c824b12e632f45568605004e2ff2277c2770dca1bbc27786d10daa17c43c3824125c51e1e2f881151caa0d2413b833b0232086c13f8e89043a0244236866d10e620ec32b94ad1ca117c61a4858b0d46395471f833b1c8609e41258ccd295a1a5c72844ef822a045c72a8e3f04ee1aa435d86472a5e390c1258ccf19562c8c55682e30a420bfc15e883f09d31f4c44e427784ee13a471f42779cb209dc0de819f034206d42f98e3d115a16dc421814a84ef15f419d82770dee366472c83490236163c1a6811903a253542db9467033e189420181b50bf617f40a58c4b0be206541f380f91c9113a66e7857d067609dc37b8d991cb2163c3c384ef09d216d4725840307f2263a277c59b027236642be83490236163c1a681bd033e06d4a5685b51c7a0634a6d8e511c96100c0ab8d6d07f201244a544e989d213bc2cd8d5b0b1615f41a4811b0216163c08c94ad0b6a1a94725840307f225b435a8c4719da28544bc86150996222c675496d8236042c08c8c53132228cc69e86150996222c69d47879cb217cc13b857d06761bdc1a48343069a1e1c2798e4f12da330472a81391cb215f419d86f706920d0c2c286490dc6390c13c824b248a1e54935897f0d6a1acc66a496d827236641a4811b069a04640de819f036a5354312818d0bf634149d7897c8f0f39642f982770afa0cec37b88ad0f0e06f4715862a8f0f39642f98d9904ee15f419d86f70f0e38f40da85a7026e04cc0a8813f0f2e20341ee83db07e60f7c1f386230c1e3b5472447879cb217cc13b857d06761bdc4b683f30c4618dc3c3496d9cb217cc456924e84ef396462181bd03a238fc13b85b306920d0c1a6833b0be613cc66086411c9d09de62181d11c7e373c2d981bd1b3239641a185850be6347c3718cc10b32190c4b681b50c12186c6e3827692db390c45683490236045408b83431c7a08dc1119269162e25b454d8809007200a41ec4cc1a89252b471e87878f0e394213bce211c7e0d2408d81150676390c13b824912e6330401c8b229a3f39642f98dcf115a392c615c3f9249d263e08d8117131e34e46748ad90d5e009c0148d371856181468f4c51823604545a2898f006e3142621c19f1cb217cc456834906860d3419d85b31886189431585f707e616743208e4f09e6493a621ce59033e06d471e8dcf0be606841a48343069a0cec62184f31c9e1904a938e430446351a621c1151c7a0d2408d83432996390c11b8223162e25b401b8c42a9ab18dc2d58624a99716cc2c58349068616141a6833b0c865444a939449295a) (q (ReplayFast.packedGroup 6 0x54c427282970e3e0ccc393878300ae03fc001800700f22b24572837d1c4915be08b805312960fec28c8ae1022a09dc28e8b090abe2afc16b86fd064a294c17f8119135a046c49c810b00724e8c556953109ca0a5c38f872700ae001c70a8ac88a431b5c4a543fb822e014c55f894b05ae1bf4192811514a60bfc08c89ad023624e413b810b07f61abc1ac82b315b200e42a393a3195a2ab4a9884e485671aa42be833b022a045c13b894b00a62afc35783590dee162c1a482b315d61a9c33794ac87f7045c0298abf05ae1bf408a8a5305fe04644d682770b160d2408586d91122227444f8deb05120a5c55684e52a620d642a4953c864b045c0298abf022a294c17f8119135a046c49c82770b16042c2b785670822105c2068b0912e62b642fe85f9129629fc15986d9113a37ac1498289052e29b455684e50bc24f1a159c277022a045c35780cf8c2e0d62029c277115a046c08a80cf136e02e44a2867b0cfa148419282b305fa54e427284cb07f6252ca8b883f112e226444e875f0e4e1cf4055952b01520324206871300a51cf613b80cf0172045408d8945136e19ec33e8521064a0acc1fd9517129620fc44d9543167622646bd82fd161a0bec5918003000a2bfca5485bf0bc6394c4b943fb84ee033c4db80b90cf619f4290953909ca132c08a811706020d6417e8b0d05f62c8c08d894505aa042c30c8973082e1cf45828605168200a428f885d10ca315c41e805507f618845a2485d823604544a28763882e34d239ec417004e06ac3d2882718ae217402c8633000600142df94a915fd19f608d811504ee033c05c89450e021bf44b98b510bf22d040148d588cf7046c08a8277019e02e44a281dd03d62c344b986190236045413b80cf017225140f58973022e078c58285fd168200a42fd894b0d9e050c6e24521822a09dc06780b905aa26dc0858117068616142908561097e132c2648b4b09ca2ceca9d954106b237aca9f86a90dc65452290c11504ee033c05c89b7022e14841448297051e2c8c2728b172a620d642b6894b2a2e545441f889b1122227c33d8541169619f4a9a467b8236045413b80cf01722514085883d082e1ba44b9865d12d915b62c583430b0a2d64a7d86e28a43046c08a8277019e02e44a282d5136e162c08581170b1e1c7c6f5930906661e8c4098d7b113a4aec9a8954316761484a94856d0cf61f84a8b851f019a146c58480ab168e17e4001836312e60f342df86348cf709dc06780b9022a046c4a282d50abe18c44b9867b12961b640a186170c321cf45a2467b8236045413b80cf0172251416a89b7022e17ec2fc8b051682009c0d68763298a0faa2b6c10b019e0b5498485210e3e35ec393811b022a09dc05c8945022e01540138029160a2c242fe8d3512e5148608d811504ee033c05c894505aa045c2088417161225cc2fe8b05004e391a276c5ad01e718fc96d40cf8232286c2c580cf05120a5c1a8867b09c9033e1a185850a4233f4371811b12f613b4604802703c6033c08c8a1b022a2cc413b858b0692042c2b680cd00ce01946788c6d08d6119411f85a5129a191409184e50b3a1b4c0d686ff0996209c984861f0c2203cc184888b18a915b608d897b09da30240f180cf0232286c13b810b12de15b42b284cb0ec613943bb9545066525be1a185850a4233f4371811b12f613b4604802703c6046450d82770b16045408b858f10c633644b785670a3e146c9b58b0919e2000c0028363172a0f3423086450ba525be08d897b0232286c2768c0910c6336401381e3019e045459882770b16042c3b1935b0ee61ddc002875f172a029c2f280eb09ca1bfc19945218a4213943268cf10c9e31b408c8a1b052e25bc08d897b09da302401381e3019e09dc2c583490686161411f846b02460d8c0d68cd92a861e92290c11b12f613b460481e30a4233e437e80cf0232286c13b858b0692042c35395451066177c5ca8cd90526550c199496f823625ec2768c0903c6148467c80270232286c2c5834919ca25bc27286a71066177ca638b9492df046c4bd841109da302401381e30b160d241a185850c9e19346368cf1047e11ac091835525e913b608d897b0b160d241a18979129613b40f381eb172a33e441984e50c9e4ccc63644ed92f2252c08d897b022a2cc42908cf90bfa3394208802909da1c9c02a80370072312430d8ce889db046c4bd89791296148467c85fd19ca00a408c8a1b06920d0c3ba937709da31b2290c5210dfa033c08d897b0232286c08a8b3104ee162c1a4810b022e2bb420b84e50d4e55142df8e5310ca219c6bd8c571bd625bc1448b9506a21794a988cd906b213242a4883692f3033c08d897b0232286c2fd860519f23394014851f12f21dd406d897d00ca31b24bec349068613b24bcc11b12f6105c0f582e39af618c2067c277023625ec08c8a1b06920d0c2c2834d06520cac16f80cf05b6032c1718c0918da33f42fd8cf912f2000c0028007172a33640968e0b0dc6065432385d292f3046c4bd84170232286c2c5805926d6315c265886509ca18cc2df95008c6b07ac20b863492ef045c08d8939157e09dc0f181eb14fa17ec4b94975882e22264448e5292e7045408b8ae901722d324b7c005052601640678dea92db162c1a486370d49139613b84e519f525361a4858b0d460d0c11c864116ae) (ReplayFast.packedGroup 6 0x1aa43718b368147013c08a81171492145408d894100a609dc4d1829709961bfc08580a301ea16fc31b8975166503d608a81171492046c4a0858b0216163c0768b330c2e546c30c8b2b0fba15cc585881726724cc4a95803b07fa54b4001837107962c9a076c10b1115028e13b84f1009d014e02782770b160d2408d81150216045c08c80530176145405e8941136a2cd407685e50d4e20cc59385bf01462ccca8f84c90e02394c4329543107a0a2429d953706a103b6027827700a602ec08a80bd15f209dc0278053017a046408a80bb136a046c4a0800503ce2cd42c58349022e1a8c35385ad014603b402c802700522c14594860525b62b1433786730ce218fc0a1834b012638ea076c115023625041a4858b0d4e028c2df8119136a00140f385850e86315c3af87fd10ca21443198b2d1666177c59384c9268d028e20b84151666177c5934053809e09dc2c583490236045c07a86a700a603b44d189310146051420b84151582177c55b41458236045c4988a63000a079c0a280568147046c08b893114c600140f38293022a29241a4858b0d4e16fc085834301d203bc31b8ac10e02394c31a886510ce4d449a280a302de048c114823f151d08362558386828b046c08b893114c600140f38115149214f41a4858b0d4e16fc085858502321d0c62b93390ffa21943198ac10bbe009455b8d5709920ea42b983550a1e11ac55e40ed8692162c02786a70b7e03b432e8277022a045c05f8145147e083431b8a54841b045408c811704ee013c05f89970236249c00281e7052622b40858701082e394c42d886510ce227c62b934500b205bc95a92690e9a1cdc106954706b20ace35a8948841b4d44149883d015614442879281024a00d2029c277009e03d41a4858b0d4e16fc02985e5041a22b408d81150216045c4d1893114922b0455b853d0e02105c72984c9000e21943ea883d0752144428792a6841b0d242c5804f0d4e16fc13b88ad023604540858117023202fc493899714aa292c38084171ca6132400388651af61f541d480010fde051441b851127ad05160278277022a045c29d853706b254ec52840f5822a045ca8e80bf14ad03b62c583490d45014e2c58349022e014c4198ac280a7013c13b858b0692045408b80bf1066295a027c2770b160d2408d811700a62afc49c80ed03ce07ac5368973009e20cc272404f80a603b413b8117157e046c49c81eb12e6013c4bb894b03c629f42fb81e714da0774545832d022a294c08c89ad06920cec26580f5015201d403b8079155a2b940a287e304fe193c54d820d0d0e167207ac05301da25dc4a58117023624e40f18a7d04ee2afc0f589730bfa2b4428e841106560cc408a8a5302161d743af8893106a1b642a382b315b1014607480f126be02a2027c117023624e4028804f1b1d03b608a811700a6294c08c89ad023624e455f827706920d0c07a80ed01d200dc01c8a8b15b21884192832905a60b4453e8a9b0ada139426583fb015200149998a6c87f7045c02980ed022a294c08d8939006e2a2c01c8ad90c422afc13b83590ade03c417f8bcb0eb50c9608a811704ee014c07a80ed14a6046c49c8037151600e456c862106b21bec2b780f101d22afc17f8119135a162c1a4810b064a148427283fb0fae227ca9e452189960a5c9b943258ade045c029811514a6046c49c80ed006e2a2c13b80f101ea2afc17f8119135a0d24085834d000600140038a6d15920c9427286ff052e1f5c44f85210dd60d6435d861f0ba651240ca456f81ea0d0c2c2856e81db03d41a1858501da15be35486e281db045c0298abf023226b408d8939115a03b40028a6d0e361e342b782d305a229f40938a9b025a374a2b7c119022e014c4d680f5023624e4076800514da001c564832509ca0a5c37f8abf022a294c00182ff0b160d24085858f069a0ccc3c185210ade1aec2e983cb032606542de94488adf045c0298abf022a294c17f8119135a09dc1a4810b06760d64a7d86d30a92191c07f93a300ea09ec55645218686161437143258b161792076c58b069203b433e81170236014c49c832500ae315c07a8abf022a294c17f8119135a162c2be834902160cec37f829726d20ccc03a807700f20b4c1688aad15ca29f454d827b04fe12bc300820d132903b608b811b00a624e419280570e7e227c62b8abf022a294c17f8119135a09dc32e852109ca4da403b807901da2ab457286e90d0a0d62290c0f5022e014c55f811514a60bfc08583fb0ade0ccc16982d114fa2a6c300856d0cde14822b7c11700a62afc13b81150e021bec6af897306b21aec2fa85218cea16721fdc119022e014c4d68289051e2ab454d95310ad903d6192811700a62afc13b811514a60bfc08d893912960fec2af851d0a322c2457085210ade0d64367867b0e7a015c39f86d7113e03d239ec119022e26b408d8939115a001c56493bd06c63b3236bc11700a62afc4a582d70dfa045452982ff023226b42c583490216315c19982970cfb1a8c272467b80a6045c08a8a53023624e401c8ad9006e2a2c13b856f06b20fec2908325157e186c661943d12e515be08b811500a6294c08d89390ade2b6433d80370c422a2a33dc053022e15bc56c894b07f61464570811504ee1474584855f157e0b5c37e832514a60bfc08c89ad023624e408593a3155a))))) (q (q (q (ReplayFast.packedGroup 6 0x22424cac223280126461c8835f26764fd24c7c391131b4f041af498b859614f24c4c2cb043125fe1c8850892fb148c1a9497b87760e1a4bcc49f088125de3a8808292eb13d438a446984462ce2233c4690afe119a4b9c7f90fda53b24b7c1290ca2173a4b6c157129b088c094494b9a020d7a4a4d40d06f50f4e1e987169283047c49fc4f30be64a5a498c1570722343a44ec46d04821a54347489b8726055468748998a0a013a44bcd110cb1224622c901a91172094a5148778df62f32382c1210e0921a637d887690c7044ca684821824220823edc1130fb5217626c8df4907f16bc64748338a7621a240bc5a709cd05be0f1816e8e13044438447f38812540a3f1c12100011d1608e871a8e871324431473f8dfe1d121a8c5ab06a10c9e20c83268e7b0a3c7314051899601420c8c6490889063e0c88347031d1b5e14e8e188d5b152c73a46878b464a6a33ec63f258519ee31f8e968ceb0744a33464f8b6e4b4231ac5af27d90ece2da83b28c2f0aa4419460589ae5402300c5af29610c8619094f28bff0c84a5345e98b7a0e1a2f2c2ab1ae9178e2688e788bbb0aac2ee45d3862a516a2b7c649043515b62d4836a8a7b192410c45218722142e74185ce8a13112c9fa84770fe5139e0da813689cb0e8c1af43fb854e02ca1f5c41f00bd0d662de859c86a318dc2f4434ba976085a193c5810b0e106c2328368864b142c2ba85088647113c94b42e38b6e09de0e6814e8453120c1bc41458b7609d40a741438c8609bc10b40f5898e170434d40ed85e20a94075c6e30afe1a9a067c5270dc5028e17586c30dc5014e0ef863280a30a5c34d404f84ee013c02880a309e2014a051c3430b0a1aa4371952080a7045408b8277019e0d64029804f00a202f408c80bf132e132c08d89270dfe042c075832305fa290c07680a314b21b6444d883d082e186452a40a380a61bfc13b804f00a202f405f81150232045c4cb84cb01d60c8c067835905fa290c07681430f4e0c9c08d89270216028c41b8d7b028a29340b780f5160905be01581aa828b028c08a8117028903b608a811706861614289851114b2293430f85ff0dc503ae08a811704ee014c0278051017a046405f89970996046c49386ff01d6219c0768b0505a6078c0a185670a26144452c8a4d028b17e43188a548287227408a810b022e15cc36c80a314b103b608b811b022a249c08580ed0ae6104420b8a4d0bfa2952076c115022e050a075c05304ee013c02880bd022a046408b80bf132e0a5c08d89270dfe042c0768b0501d6050e289851114b2181452640eb84ee045c08a804f00a202fc08580530dfe02f408d89270232265c14b80ed160a132c0758a5901eb17ec4458a5481db0b4c0f18dea81d7014c13b804f00a202f408a8119022e02fc4cb82970996046c49386ff02160b5c36c8deb113607ac0f1883d14aa2c1420885fd1499033e0298277009e014405e81150232045c05f8997052e132c08d89270dfe042c35a853b0602033c52c851305ae1b6444d889d107a37ac208841703c6293452a85fd1609033e0288301009e14ec35a805304ee02f408a8119022e02fc4cb82970236249c37f810b019e144452685f90c0a295458281eb05a64bb2067c277009e014405e80bf01460c0429d86b500a6045408c8117132e132c37f810b270d028e08b811b022a249c2088417149a17e452a40518236045c0278277014602ec49889a30686161406785130a22143c2738ac5157a1b8c028800501d6298a028c277009e033c05180bb022e144455c850f157a046c49880511582105c0f5805313460a5c26580ed01d202a4171876081d7045c55c811b126222b400380eb156e4ef42e983630c8a3af2076c11b022e24c420b81eb0b16161402b8c5710ca394c2e0846b06c62ada075c11b022e24c42c5858f0006001c96b8ab6819f046c08b804f04ee028c05d893100a22b0429e80531346132c37f80ec80a3046c08b804f04ee028c05d89310a7a014c4d1829709961bfc08a810b028a014453180cf0ae620dc41e93391026226c0a18a7303c603d455c85f901d62b1453f86ad0fc20d6418486191509050e08b8349068617ec562864f26662a3a07ac11b022e24c42c5858f03c600ac02c83eb0006001c1aa8ab70bc60f32075c145022e17f42fc8a7f0db22b12067c04f04ee028c05d8117023624c402989a3052e1bfc08a8411081a2ae455d85fd14e6185c0f18359061a03d40a1405184ee013c05d81450236045c498853d00a6268c14b84cb0dfe045408580510822103455c8abb0bf22b1407586ad019d03ae05d8117023624c408589a30a7a05140288411157217e456285fd14fe00140f381430db203ac44b875f0151051608b85130a222b142fc8ab880a300140f380510ae64ce402b41438236045c498810b0ace104455c85fd0bf229fc5628deb113a1b62051c1150236250413b81170146547c0f181dd160a2c2c2fe8b29082218640a140a3809e045408b8a490a2a046c4a0805304ee268c14b86ff0216028c1ac80f50286104420b840d16522ccc59585fd0bf2186c5828ac516160b7c36c830b2849050e13b804f022a045c1ac80f50a76292428a80531346132c37f858b0afa0d2408583430b0a0cec08c883d113620fc56286e329f61b4c3238645127e1d1403a827b095e0d2a07ac3430b0a) (ReplayFast.packedGroup 6 0x53de0de88eaa9e707442db814aa9d3072c11e4e199c321b3292fc12124bd51d61d1816728e9510e0ab94429b2b0ad46ca54dd8b6205fc0a654d38ea2207421b54d18f7a4d1a93ac5a30b393f2e0908fca94c7112c1118a631ab50d962258364913b112c111865908662274921523fa48649d43dd81a10fda48faa65c6370bcd531e2d592cea98b05fc2f554b1845a5032a54c0990125528e225937987224de2a0fd25124920ddca0f813ea8cf112c9bc546588f2518e090925907aa20829acd3590cd5367e1c881571b3d516e34a85eca8ab1334347407f821a044403f545388ee10caa20c77b01fd4bf697e92bc9b2b09346ca4aaf8b6e2aba64dc637193550f608f811d229d50ee0fc8060a8571b94a6a53ef89ea209440793ef07b9509631b85eaa83f0544a15540d88b24df2102c21d02a208129fdc29b04f148fe91f860ea7db11ec1268121256a20843aa926b010a02fca0553eb849a11ec9784d1b81d2346a9ebc1bd1a91020e04d80829c5716544118e2aa747140c0274e2b914213d47154c6da74631b29e0c3e71fa14ebe2f991c6a747048438d537781d2031a38bc44b02421c5a9b9c7bd1ab51ee609087b89f8b17cc7e244a58b7212926a3c44b1a8d38ae2368e2b07114a7e225929f19f1226619d858506860b3444c536d8472139a9b5c5f321951e4e0ab84330f26050296bc24d25ad1c0e3818c54a6d3088c3825361893e12ac8a3535581d24d5495a4d7581d235d495a535fa66222aa9aac755010905d69588174a68f0ad4104534587e6371a99dc09b043a01c2999c7bd26a5495e23d9256a5ef112c92b43658fc6356a0f6c4f907b505d6a32943b02ea0d940a6813503da0c5ca5d823ca5eb047c38e52d7a20a09248b452d18716514a92fc24924bd4b0e3da883b26f94a6e2cc859709561a3a93ec15718a92b4e1308ad2a4c3204c3b0525d855a08227e5c24926d93b5617282389d5f094486a4e97aa021a3a3dcc2490f713a0e1d193bc82130e2c0844e7980522a5a5a4cb49074d39d61128704966b08b422c83e71669398e2cf8ffc9ca311649404e47813601c271dc16718a938d624f867c9c4b1fb4406926106b92afe55f86cd0a9a38662938502995b32b410444a5894a10041c44e0b8446295a6fac25b047936fe08f811d233535d63b580c69ad3208c43d4d5f89260ee61dc83869ab720943f78d469aaf1fb44118d47a7d60d7a661d28d198535062d290b29a7b16947cc4d3b889e10d269cc15724b934de1fc8d69112934d62d291b2968b04845a24d25902620da68fc3d5086d341623c88a095830fe438945ff95824aac2ff86d29a03043c088806c99fb01449aa80a889d313a415e4cfb886a0f541bb4cf988961c8a59acb35250133c62d3915099db169c2d28fca99d7169c2d2915298c703a46314ce988b2295a5e3c3f3178d33965e681570f2249cc62a4ce188964fca3c3c11d045a1e1a66ec01d179e008a5a6c5a7169933662d28faa99ab167c7ef48f9889623e2557c241155d333e0a89548999b11a493e8bcc99831c640204cad818e1db43dd4c8f8d2e120c1268d4c98db1eec1034c69a8823152631c48301093156110812898a70924625c155189351040944c4782a238d2621c4e31a82196a612c15702512f360ab8bcc97ff053c14d814a8087011c0214bf38dde18925e6c24902812e6e10e8128972b02640384b5787223d125a9c14b029e0a6c0ca4b51a35605848cb4b4f82ae15ea4b7c16712dd2d362d2859f23692d1e13a814c968b0004a7b882508692d060b39356967f4c042bd4b3b813608b4227816700e253a42bd4b398f1e15ea4dac47913692cb61ef8b2c9657112c5954b3787260dda38bc4f50e2d0fee1fd8020966b3abc1b04b3382ae059c7a84b3182ce026c1d184e50e62004a596c38b06d126361f9898c8e1b1c342724b2b86be4cec23c8378815f02bc05984dd00412ca62a69434964f11b4a044b2586be10cc1c5846d0bd12c8e2508386963b055c0aa8f069637344c32c4b198746059c6874b17899a11aa43bc10d10ed2c5611d823f05962c4614c856e961f51541b04b0da6b2353a585c30f04792c260a7936102952c0e1878b08951f16642cb8b028cdb2a3c3368a45017a2c5a336c0bf0cd92a3e5478c6d01762c42584c31128c12c0e24694a108812bfe0b394b495f30984a31814c95db165c0ea814f063618aa575c5750aee11aa574c5810b0e11aa56cc6ef0d952b4e0be814c959316642cb86230bea1b2a562c7ef06bd2b0e6318b0f00f227c2560c55102052afe2cc85970c4617d43664abb8b2e18ec0e686268deb167c2cc85970aee1bd455cc693278e1a224d9c9b3162a01dc4fe4ab38722120c99f4ab1853a02ca4d9c07d00f626ca545c44115161112557c1d1029d2ab61ff8639291d2a2e291846a950b1fbc1b04a7f82521c0e381878a94e7212c32c4a638f1e1ef45294a59844608b480a4a57a4e6498c41d812906be171c32c4a558f1a1eec529c12902a2507c9214a5184da085a525d0510bb707440a244978b32165c13a86ef0cfa053434584970bb60aa43534a49823a1c72523c1550025290e156853c947f11dc9bd4a33876e12541c34a1b8f1a04a250ad2f7035526de0ab89a0936b000441288a0935b135c34f49a38f1e15ec80f49a184a205049fd8d4e932f11646e448918896)) (q (ReplayFast.packedGroup 6 0x43447888f705f600cc090811f0386243c145866104aa01563e187c10f9a1f5c02a82d72a79070e26f950f0d4506160b581c301bb03fc0578047006622b41628197047a08c40978173054e22fc02388ad00660b1411e80ff015e065c118812f030a23bc474811f00b622e406e88c9004e01947ca416b815e00cc07f816b046609660ce819903c74d3410c41c3842600ca0d4c2bf0466084a0b5c0af062e03fc0238033115a08f40b4c231102d03fe057811d023e03fc0e8904481ff02bc0e880ff015e011c456816911ba070c478816b047a22bca1988d9120a156c4898903060e19940d492bf0f9222aa0b5c0af02d622bc482416b823a047c0b588c9287a3f1c0ebc0c9215d070e07f80af00660404a19826f0ab654e20b5c0af0066047408f82ef24a6190ca1988d9234215dca9b891282d303fc0578047006622b408e811f287a03a4077910902d2097411e82bf11ee02e446482ef05e60bdc74482191222468c2cc86af122618643044169806650f408e811f1cc2397407f80e1015e011c45688f102d20afc1658197047a23a414182590f821f5c17082df1222232429986e282d323c408e811f1cc2397401988ad024223dc10992e30172468c46482af05de08f414188d704a503fe0578033023a047c19a82c5063a0c5c0e7831f11ee2374a1e891301722324971890728f2468a070c0e11172078c4748199015d038605780e1121a07940cc88e8815f23b405781df03ba243407088b8815f23b407f8047006622b408e811f015e22e40b588dd006e070c3d6879d0f8a075c15f82c5047a0a0c12c88f105360a7447288bf000a05a212cc2830066048408f825304aa01f403b865d120a22fc155890f0cc2244c2aa953083af23b408f80ff015e22e40b588dd006e070c3d587cd0f52044c02388ad024223dc02a88c903ee241c48886fd05ae1f5c14181d7047907de179819e83af048447680ff02d6237408f80af117200dc0e187ab0f9a23dc02a88c90f5a1f143d48113066a07dc47881d711ee241c48886fd05ae1f5c1458289121e177445f41f791da03fc05788b902d6237401b8033023a047c13388eb208905ae47680ff015e22e4089804702d6047c0e288d912261bec47b8033115a04843d687ab0f521f143e681a903ee0c640808107047a021c1378577059e22fc3eb82b9052e0a3ca3c890f16b223ba0fbc7ad0f8a06a43d788a711b2244c47881d702063a9c2ad89051206199495f41d791e2048408f807504a6096414582890cba243c45f84df0d4506a60198121023e0cdc141810100ea0974400416b81fe011c01988ad0242047c15f82c5255608f40838075050609742ad88f11206094c01d87c70f5e070a07fc30b0612244c46c88dc815f23b408f80af038903860239534816b00cc456864705961b4c0cf86d10432086c17a8299063608f2057c0470f52216c02f8405085618c4486405581720b5415b4047823e075c1a081cb11da011c45c81f7015e237446c891306160152057c8ed023e0c2402ac1c511d204743d5882700aa232416f81a880ab23a408e80e10a66244417081a8808f072c476834103ae047c02388e503ea07ec474890d00aa237401b830903861ec462b8c37004e00ac464853111fd011e19c80ff02020d1c07f80af02a2072c47681d7023a047c46e80370612070c3d887ad18ae1e74023904500ae05ac0b4814b082a16fc14a85bb11f63ae448740af800a02d445f4047839623b408f81d711ba00dc18481c30f5205440898341035e23a44588ddb008e23c4143953f0fad011e47481cb11da047c0eb88dd006e0c240e187a901fe054408980470066376c057820b11de0b641fec28d0fad02be47481cb11da237418488f705a602ba07fc151039623b41a081d70066047408f83fd0f3641140d788e900aa23746ed80fe8f37072c476803700aa23721fec26b028d03fea9f80fe80ab072c47683390066529446c8107122614d42ad855707fa240c4828055119103fe03a8113023e00dc18481c30f361ec43d488bf0f061f5c07f82870a8623c40458904815f22e447287db117e0d1c05740b58006002405a88faaa7f0b8416f953d9222241c464479b80660474090811f000a0a4c3ed816905b20b4c3cd88ef11ee1f04105880184a623c21fec5750682038202ac40d03ae047408f803b061607143d887af18ae2004453805507fa4afc013847711d206bc8265539920615dc08f855d272a155c48989052a6e417c1fc9538aa77190c96355398f32479aa9bc65d0cbe199448793d511e14ba601982cb055a047408f953701ce529446c9395233a18aca1e91a325d216cc2da91a108ee36faa9bc11d023e37d4a9b90449beb00cc16282bf115a16dca358df51d6154dea2e8806aa6b10ac02f5531858a0b2c37b48b1835e0724458552fa4861edc9288228aa5b0c5c0f9823caa57136c34f46f18b6a10043785529816e023aa65c59f2995549e2cf86371793182c30382f5179135461ce8d50aa43058c094551f8a4613342a58352aa37546c1b6551d87ce0f6aa8dc36f100a110aa8bc54d06a554560a88a7ea8df0db41b584cd28dd54461c894ec9a0f341c1ae48698a8221a23edc1e70fb5357e2dc8d5e94a3190452843518b3e0d42519c5af146525ee2d7897a841b16e4106550398ae0152a7dc44d2149081609b82050265) (q (ReplayFast.packedGroup 6 0x22b62958464911f16842f648538aa612ba405c39d0b9e3b2c1bc480787224cfa400c7bf01651f6ea5e80248f9f136c9ea47cd89ae11023e4c84b10a51f1e0e6814b03f6523a3e1c62508021bda3e0c2a300a91efe26984d908811ec626895008f5b134c04b47ab91020f1a3d3c4cf24791e8e2d193428f3b1334296835282070c6404a81028f37151437d81eb25dd1afe35f86f68d731064357c3f10a5e18222e9c593245a13e48c1459389ea13cc8c44583885e13ea298c5a902650ff627a80c286130c2475d84591c1d0c26225844f1c0d0be60d782f3830204ca0bac5bd02e909c61c8950884bf1e8c0d542598f4e06aa12ac299161507de31d8ece83e7113c770928083df21d4924925108ee092c9c593f483af075413841cf8b5e16720b4c64926ea4ad4120874d2676085a090c9b31585047e291854f06a504760e994e8808f011c05ac4f509f24882023d18109e645ea019c0330242011c27182cb016a04740eb8121008e138c01982cb0c8e1b4c456831f29d104760b48121008e00cc16581cf023a08c4744411d823a047ca1e84f52339073e019812105962c444c5416983ae00cc0908647059622b40b481cf039208f412d821a83af00cc0908647008e138c16586d105e2494a0b4c033008e138c09082cb016b02d40d8819e824305a409081ef03ae053a0f7c5b702d10486019811d008e04840d9864909c611146ff816904da09ac133825b00c6133445681d70cea078c2a9823d057e527c0cf41e38b6e51ac31241d783a205a20d9c1a922ba13cc8ab41a989f21efa0b5d32108f246fa0b4c121008e047408f943d09f2468a090c03302d200cc456816b02420afc162823d26821b8c02384e30066047c29681a8824300cc09081b30466078a090c03302d6011c271811f0dc606d429681210353018c071416b836a00cc0b582bf04660be412c81f682d7011c01988ad023e04842d3932d02d607cca96823d058a15bc071416b806622b40cf82c5047a07ec0994121806622b49a0823d058a073c0cf40e381c647bc27c916481c713cc27a916a80c7192422140478066018c16282bf115a038c11e804705960c94090823100aa0a6c0cd812e81c7038c01980630596011c283803300c6038c09081af008e0b2c29385a70c1e149428341218066011c03182cb01c607bc1928649058a041c090811d023e41148d1943d057e0ab445681a90ba605ac12a81cb047a09740eb821684ab4ba4314416b823e04748d0910901d2238c12a824104fe0a7c0b542558066085c46986650cc2236c46f82a5272d06a60198649115a047408f85930b66037488480e9018e1db444786b90dca4cac31581f3047a097c0d4821683df00cc03180e302420b2c15681ef008d07f6137869281bb128c06e41ef87e6047408f9045287a00cc2c99435064a141c76e858107ba100c40584a10ed64ddc88441a9854a1a2a090c1210066018c02385d3028f07442db826d029d0486031819d00c616dc6fa862481ff15fc28340e3808e15342a7867500c6011c2a6854f0aa2152c07180ff0af200cc16282bf115a051ca748063008e15342a785510a96038c07f8033287a048402a8241055a047408f825d04be0a7c88491a1208a05ae2c180e911c6197c46f4147823a047c31490452496201a090c03301c61924023854b00c6082c2a6854f01fe047408f8121054a0a84346816b028e46844798697295a467a0b5c19d00c5048603180470a9a153c2a8854b01c603fc01982c5057e22b411e81210396047408f81470c5207f44039044824307bc0fd816a81ff00cc3248577058a0afc45680ff046208f454581af0b52048409940ff806619242bb82c5057e22b402a819b01fe0a6c11e812183de07ec31440ff826216a454540e3808e00cc03182cb06490376137809680c7011c01988ad01c606a412a830900c6072c0e980ff024208f406e943d04de14c4070854f0aee047c08e91a105de0bc417983fd215e1a8c7e388cf0cbe03244664531808e038c0d482550612047c08e806301fe00cc35490450b2614c48ce864928da11b42508d371b7d14c6354842d06490486019804701c606a418480ff04ba037207fc255023a047c8229109024203fa1fec54f0a96242448586af11e903fe0e981cb006622b408e811f287a038406e8fc7053208f417780fe863b15bca86853c824303a48a74063808e038c0d48255023a047c18490450066468c9718e89062e0a6408e811f0066468c45680631f8e50f43238121039608f416782ef05e21b3485786210c32032446088c3118a232c46380ef03ca102c15c86311af61f3a184c1d101c50bce47088d4856f11eca69808484ab00cc12c803304aa0372157c2af23b6113c86042af88b2112c8624255806608c411988ad062e08f403181ef04a7169c09941d784ba0a8c04741c3896212bc26783848353038c02381858aa250ca071c047006622b406e80e3033e038414c82ed036208f20b5c54d0a9e18a2071c03301ba0c6419a88eb0066047408f80e301ba099c1349045287a3f1c88480e901ff075c46040e18a7a3a2419240dd8ade086c3238324815f0b441fe40558c92085a023c03301fe05ac0d4816b11e203fc07080af008e00cc4568121023e037447b82fb030a08c411e831d063e2374489810d0df6070c45f828900ee015412941c38df6) (ReplayFast.packedGroup 6 0x296c75183f90b160d2408d81170ed220241eb83e71d3e169470192c701ca032438d8ead0d4a16dc47080c3126a2b6c3cb8e810cc600dc92240c5867a01d408d81150232013c1568e43111e3a040478275012209047568ddd08da3a9c52d8ea509ea228440e881f10ea1da4404929d018a031c06880f103a2259c1f983d707c600a4335873f12453a9e08c8115067a02442368ddd12063a8a447c33d0272390c19d8343009e0b341568349022a0464701873b09ea3a9444793c29d2b36646da8e9389ea37a2747cdc91bc651346f34e779c962a1e70680c91b61234e54388d31d292cf63fb88791a9d2a1e0aa81611ced259638d8796807b046c08a8117007a259459e8bd5004e2a1a59ec03700762cf2739d29511c9383e92888449bd338dc21b48c594de266c0348a788e774a743b488ec8d0f16dc0e894e101ca17dc0cf43c784424a0219ec3c7067a296c08a81190d0e023c13a809108da090476b857d0b1e100c3f1867510fa4ee2343c33d03fe0d2408a833b0232223c04843c78b1e162c343833d14b61cec1e39525118a1a62421c71b26cd1cee421873b1ba715f42c285068e771cec6e5833c8e7707fc1a48115067604642d885ad0e75210e34381ff06860cec02782cd067a1914221858b0b0a11aa410d2410f6d1c0e11087028e7709e404746878d0e0e2c34cc115023200043fd869906f11a1e19e81ff0692046c08a833b02320244047801f08da128c12082790e7637b438d80010f7621ec3fd92430cd60de441086950d0e210a39dc1150232023c048824108da0fe439d82ad009e138c5e1836907be2c4a39dc46d0e7608226c9c46d12052c4e1fc889524ce0f5a447c08f094609e2410cdc90442374a39ac349068616a49b6433d867a20840ff8735111e3a3c2c58349022a045c1a18585069a0cec08c8465047238441128b131c9a36dc38d80c929fe1eec54b87fb26a611641208ebd0126069c2369326962720840ff8735111e3a3c2c2858b08ca0d0c1a482391c2208945898e73165e0544a6d4b2f96b215ea589ce731b020d2408b834d023204e40aa818b1aa9293e0aa93569043045408c808f0122090423688210e36138c3dd925d009d223e08a811904ea023a421cd65073a37a239ac33d06e20d962c5857d022a04642568090867b293c0ff858b069204541a185850232119411c8b131c1a37e419e8b2f012216f4707846d1c361cd41b28e088e6b4ac46b385bd0ee2069c2d48e8307be0e2c09b8e170342210c6e48d930e6a4cf219ec1ff06860d2411c8dfd04460cf4225888f1c113a0e1d792e6911f046408d80f91ace088c0ff8115165e023c04885bd0482178c53f815102ce385c1d7888e9cc31684a6f4b1383fe0d0c1a482390b0a162c2328a4f0afa046c08c8b13044a113c4b589fb1cc238f4281804f055a081c3da927302520544aa54e61823625ac08b8a971b32009c0da8be69627293c1128b129cbf13d472ec4351c6f00044124b1383fe0d0c1a482390b0a162c232844f067b045408b8a97162602ec05c833c949f045408c8ed1149e38ce120808e958b046c08b8049019224b2527ca4f1d7a07fc2c583490236045c1a1858508c2384411c9353044a11643dd8a9712d61fb41b080291b69293e7088119149e383c08a809108da2b126edc71b0f752b1676d85bd0b160d2435193530f6e1ed443a92731a9e3b641d785a10d0e17b473981510af522662be889894032a7c0338a00949f07fc597495980022b124a8c3e7161524ae08a81191bb500f608d811512b2293c495802d127a00f44a8492b8236045408b892b007a249a527c115022e00ac01c8029148125664ac8029149d256608d811712b200b449a4e2b8c7e5122707c115023212ac0484d7588f2120c76d41699aca05a46e448c59aea231475a4e078b6e51226fac24904a23ab26edc26f011d36fe34b834494cb162c1a4811b022e163c1a6811903260f2c6be8933134a00145324d75918a3b141ce8d789aa3353c69cc87911c92a262be85850676013c18e8502949f045408b8a89006e293a685c37700021fea62bc5b5259d31461a48343069a0cec71b86571c65259e08d811512ce314261bc3f906ed30ae11681671aa92d6638d878c833715f42c2819b27452c46108859c961711644634ad982360464464870b071649cc9888024806700cc92a4169806605a2561c0331aa128fe0198a3e958300cc715493f806624fa4dac0331d050d3e019834e936700cc9aa4975806630aa489c0331a712446019925a921f00cc560470d80661c32486c03312e9242e01989b4921300cc923490580663a4a191c03306450f4e01983d28e3b00cc38e490380664cba480c033252d23fe019924e91f700cc9bd471580661c5247bc033284d23d601993dc91e700cc48048f180664dba477c03326e91c3e019870e8e1700cc38548ed806649a2474c03325692136019884c91cb00cc93b48e38066342a423c033108d16560198594908b00cc422400180660002389c0330e25238601992588e8f00cc3a348df80664a6246ec0331ae9236e1c988c891af29646e948d58c7e2b62469c16702c2397a467c03325a923360058920919716e494748c980664ef238dc0330e35231e01992a6918b530c6c383931da5230e27182ad009d2306689937c917f190c10b48b983ea064a458c83b2805)))) (q (q (ReplayFast.packedGroup 6 0x94e3a382530ee21482447c4f91be11dc60178dc509f223746c745219b32094e12987470a420f9c1a48343069a0cec3b8888f1cb2393c48bc5f309e61c52447c88f117b00bc45e88771dbd22f601784f511b9223e6f88de70be624323b8c57d0b0a141c3b8487789f223723b8c063088e231a129c7471c923b3427c82528ed311ec6f447678236045408b8b07148200a449e4747855a374c027473781d23aac47646c5809e15f42c285048d3338dca75468d8be64f6a329c3f311fd193623c8de88a4315f41a1858506760b34283804e872f06f4068436582ae1482017c03d005e365a096c78f109900be01e8dcd025a00bc01e8349068608fc6f98365088e116471687711c420f7c064839700610d96017821d06c90f261f388c6872f1cdc476412d805e0874096844706cb00f41e48df2825b00f40248d6b069200bc1a1823f2562389c08d8119025a03e41a4802f068608fc0d3838b007a38bc1fc9508825b00f40248d6b1be6045c7168459025a00043f78361005200ac53c412d807a37cc22c8349005e0d0c11f811b023204b4012813d87162562017c817007a388c01e8d97072e04f4017858b022e16146f9846b045a39e41b24397807a04f401788c71c590c3600087ee827b00f40178e2d08b237ca017c03d1b9a00f41868e311be60e5c112822d1c52388c29e80550ea616a409b82ad048205440d08d971c42032401e871b0e161d1c3cb8733005e012401b9337027a389a1cbc397088e00f46f983c91b2d0f8e940874d11d10f26385874b250238821cbc03d061a38c46f983c90ca638a41128dcd07c635ac1cb811b022e046448d806712590f8e01e8df3061a38c41e486531c5208946e6884304821c2c41d83e30b160d2408d83430b0a046407c93b31c5e1a9c32686d50dc61af46288d930d19194e08b853d00aa3b7403185e30d321934328806b0ca62bca326c1170232280c3268a008d330d0c2c286c50dc50f2601e8dcd007a37cc08c811b07910f8e01e804f00c60ab4714822518d90c3601e8df30b16046c2c28119085a113c232830d07930d941e48d6b01f20f8a301c38b034d0f8e01e8e2f0afa045c2c7811908060fe45188ad700ca32121e4c03d072f01246cb43658236045c08c896b126e0194490430d807a3732129c03d1c92378c46e8e2c818b00f42c5857d25be03120cdc63f0b7205762d2859c82b306d412940cb8b5e00f42c5857d0b424e7457a80c581ca12ba05dc24d1d31027e32382cb04350276165856e807b031449580c5013e0b2c02780bb09c6027401e838b0afa04542c281190122140c5e18d611aca11b452d81e91afa35e41f38b12813f045408c809108da027401e838b013e54946c540bb807a0e2ca92409f822a046404782410afa0cec37b803d0716549404f809d007a35b46c6871b0e1e00043cb887b24a220940a092450cd652cc0de85c71b02361c52d85ab129235f204fc09d007a0e2c06287672a4a35ca04ec03d018a1d9c08d81170232027404f80090016066c48b409f807a0d3406287670692000c04f818b017602740cd409f818a1d9c04e8003007a0e2c6d18e01117a02ec04f8e8b07261c2c74387330e9615b40d383df088e00c4003806e813b00f42c5811b0b0a046404e81591c9a032c004800b02aa38f46fc815d1c92118c226892082bb00f41c5858b0b0a11940d34159800600f4062864914b6392ca6c839d0c05032e04e80ca819b190c5ce40cb818a393408a81190122023c236824102821e5c41180cb09c6013c16584f31cb1032e21b8e4c8177046c08b81191252001c4cc409f822a0464062808f14b61d9c2be83490b0a0d340c581930b5e168c96785051622013a04ec09f14b6027401e80c50afa046c08a81170b0a0464004800b122e246405d80b9124649bc48e409f807a03142be811b022a045c2c28119013a00240ae800b02c2056448b8919017602e4491891d0596141406e9531124a15241868a870df600f4085839307360e5c04f87691c11027e06680cb0fc102764b28115023238cc0a0403d818a1d9c08a811906ca296c048846d007a379c6e78dd929fe20946f494b309c637c4165804e807b045408c80c506ca02442368a5b0ece00f471f8e4d1bf253fc41293b6807b031408c811506ca02442368a5b007a38446f484e309ee013c1658e1e807b045408c8365012211b452d8e95007a045408c80c5011e02444958a5b0afa046c08b858500920324493891712661c2c04e809f06fa1cb43998935002200bc018840703c2140c02789392a62082c288893b158a0b6443b43658d3236c470683e306ca031434c8e4b019219246f280c50ece00f4001869914ca162c08d81170b1e01241e48932807b1a6406287670236045408c803d1d1635f40478241003a0544019481f89ee37a20cdc8bd1b4500f608c8115018a02442368a5b0afa046c2c785850a06066c02782cb033a207ca9280f906fa0fc401e8e8f1b1d00f61a48343069a0cec01e89671b6e13cc6e2481f82320454048846d14b635b47498d808feb111c76e4769818a19242f88e16879317c41e443e39256031219ec155025103c62368de881a3259409f40c5867a36a419e8ddd067a390c062857d0b1e1614281850714b6100c271833d14b63a8c1fc8645295a3aa406887f506ee0e2c1ce95251aed0346322833d295a) (q (ReplayFast.packedGroup 6 0x32a1bfc5af265212841bf876682fb05e40be823c8f3b088c1168f12877b10641de836a8ee3154c1b584190bdd1d9e2208b2908891d1e1dd80208e6b13cc47f471387f251621adc39106b51b161fc868c8d2323fc23684e3087d009e01384408d13378409f46878436085c58182e5047917de0b094b4804f009ca8d411d804e04722f7c02728dd17ae013879c823f009c08f458b804e547a12ac02704a91616013949c8afb009c402443d804e3a6a173c02705cd10ee01388d086ff009c41f4353804e31321a6c02718710d260138b208687009c430433b804e1a4215cc02726490ac6013882e84ff009c1a9423d804e08f2129c0270b2e0e242a694fd08822a3c4be423789ae179435382650129083e120846d1a9d082e2f984f32595065e137950e82d31bec1839370824314c43a985a30ada0db42fe85eb0bde16b426b82a50d45046e0dc81fb0a6104661b08117a4c6238a08ac0270b72148c231849f29fa545c1c440f98122032e14e80b6818b009c1d884a107060e1c2cb859b007a0db49268d4508321174a8b40bb87f20f62027c5b90d1100f62cb837f06d500be21d859c804f00bc01e858b0afa0d0c2c2833b056202ec25980270a0e013c1668191018a3b5c2e987691da10316017857d0b0a009c28382b10b1600f405d84b306760d0c02782cd032235d40628e591c9a13cc6f440c58afa161401385070562162c01e80bb09660cec1a1804f059a06440178d75055a22f406280bb0afa161401385070562162c01e84b306760d0c02782cd03220ab445e888e818b0cec1a180270afa1614283804f059a0ac42c5803d017612cc0178115022e046451c8b4b15ca01dc664820b192601946e440c18eb61f2c15c402781760ac401780271caa392c24188e107f2373a013c03d004e03e415883490676030408d80c50e6a09fc04e40c19b8237b470d80c90181031601380f9005e031438792510196111c241811b0e6a4ac444a8168823703140178483017600f407c870f24a20ac42c5857d09660d2408a83430676046411f898b04f6048444a88d681f324bc065c02f0562162c01e857d017612cc06580f9009e0b2c0628d750e1e17dc928889481f3191421e40cb81760ac42c5803d0afa12cc2c29312818b02ec7258e770182379205dc20f004e0d0c19d80bb009e0b340658343041e0cec05d804f059a0464013811b01f200f4158834904f60d3411b85a904a6064c2de946106b203141c481970c361b0c99645f7856200bc6ee8ded1b9e4fb46f34253804e16a493d42378b6a0464013811b01f20d241a681950686083c19d804f059a00f4158827b029a1d9c34385a5018902ee19d803d05620d24107827b0232009c08d80f90b1615f408b83430b0a0d3428385030c8a17dc35285b50b3a08e42d48195029a1d9c34386ad046e02ec5308b91137e2dd40328252817700bc6fa80ba8d0f1c4c3a345f78bee009a107c0270d0e16a43b8859d0d0e009c2d486470c921b1410792828ee30ac401e85bd1512009c34385a90692046408d80f90b7a0d342d7819324f51a1e08c8027023603e4158803d0b1615f41a4834d0d0e12bc44c818b0f521dc4389c713005d22662be803d0b160ac434384af0232009c08d80f9069a16f49ce81d116a51ea62be803d0b1612bc08c8027023603e41a4834d067609fc0c587470ee34e743b3c8d31b0e35bc0ab8d728e8f00bc08a811916a91c4e389807d00f64b4a389c02f022a04644e4807715f91a1e1a48343047e009c32485f70232046c07c82b1007a0d241a6833b0a7a015413f85bd033a2d4a2fbc5af272514862d28d4a85631484a9d82b08b1f16ec947423786920d340ca8343046e045c08c8d771cce3aa46158e0285630ac4290c5a5004d0ac6a6b8d4b1131094e70b86971c3507761c888c8821311b447040278b0a163c1f881091bc636ac0178115022e39240748027149a03247044027805e042412980271bc639240748dab0afa046c08a85850e1e1c640608029007e01040de83f3079e0fe44a28eb50a06523c2da86450bee1672060c02f11d21dac0604027821236ac0138109005e378c0748e48821711e44704109821236641f3810a804f009c3b3410b82122c2c6fc410982120f9c08581dd161637220eec02f01d2009c0da8766818303a406088c30e6d042e00087ef0216265c1b0410b805e045408b80e9004e293446780c91ace2b646fe40278236045408b810b149a009c4a1410b8236045408b802d0056249a084c109005e094c0858d8f11ba1c6c27184f50f76013c6da82cb0c8a36a4a058dc10b665122085c253021200bc1a48343069a0cec6c78d9d11ba1c6c27187bb009e0b2c7608da88213094c15681091b1e042c027870f249215f42c285030c8a0d241a1834d067636746d182b1037a067c0d0891303b90ac632288fd03bb52b46dd410b805e013c38792490afa161428186450b160d246d188eb037a4e944878dc11b62523424f85b30dde1a9c3444109855a013c2be85850a0619147038139005e0ab4027870f0e321c2c939857d0b0a140c1a4810b06860d3419d81091ab236a46c78d9d056203a42908713008206f40ee819f038a06843d4812b015e049a290c3f30d0d04262be8585009e140c2b7824104da00bc387875100021fbc2be85851b1e37044d98c6308da36c498981090bd1) (ReplayFast.packedGroup 6 0x79c418882d10321ca43ee88a901f611cc37441e789f610bc70a8be680332f7c537827f082214d43b7889f0ef620b400c81e716020bfc01c80fb17ca0d0c15c854d17d22fc45f586b50dd211ec27d41e78a6a15442ae8beb17e20c0420540198ede20b43bd889f0ef22f7c53784110a6a043c0f38be900322c042a8855d0ab62fac5f88be50df60c0435a86e9081a13ec237857289170bc417a82f714de0bac5ef82cf066a15dc25b84db099e13742458bef17d2273c14b85dd932e035c3b9875f014e1d9403a81051601175e00180608acb0d045e74411817202f4580855117d5079e29a8bdf0aae152c580866d00330bfc07e401785ee0bd41788a6f05d62f7c19f82cf068215fc297852d0a4e2f8c5f580bd0b161dcc3ba875f0e4e005c2b28a6f17ce273c0308003003221445ad401794de2f8c00b8bdf17d602f44a980291f21005e4b380b72646000c00b8b5b12a600a420881e700b1162e06c80d70052259c4a98565802e02da245c4d509ba259a1a4c2f505e20d240258be505d62f7c17f82f714de02e41a0850d0aca146c28a8be717d615342c5827f17d2136426a89cf17c201e414b80fb0efe1d7c4ae84638006001c0308952874f175c2ce434985ea0bac1788bdf05fe0bdc53780b90af2161c1d3851f0a2a2f8c5f58349084a108c20c8be112a62fb45f285c1007203f4a998780874f0bd417582f105ee29bc36a840500fa111c38d886f0cb501f65ef80b90dfe043c1678be709861f7c2b992bb0e52035c01b896680970bd417582f117be0bfc17b8a6f01721bfc08782cf06820e9c5f4807d00961dbc95d889f0ef603f401c895300c2000c2318be7098621643ef89cf0812005c5f0446385ea0bac1788bdf05fe162c2f58beb0aaa2fc4205c6b50dd501f617882f5074e2fa417b8a6f0a3601f42668be680970bc417a83a717d20bac5ef82ff05ee29bc05c86ff021e0cfc16780d708162f9c4b384c30df200dc03a804b0ffe254a205c2f105ea0e9c5f482eb17be0bfc17b8a6f01721bfc19f82cf0a5a162c26685eb17d615545f8840b0996273c37c8075093a118a205c2f505d60bc45ef86b505fe0bdc53783410efa1baa1d3c2f505d60bc45ef82ff05ee29bc05c86ff021e0cfc1a084bd074e1dec24587dd0816101c2ee47838bf22f8a245c341067e0bc417a82f714de0bac5ef80b905fe0e9c3bf882b097a0cd428d851517ce2fac03e857709b213544e78be100f20dcc245865d0cbe2fc435e86f680fb0bd417882f714de14545f5850d00fa09fa1d3c4bd0dfe043c07e80fb007201d403c8953139e018400a8003002e2d6c5f085c708120dcc1d38947106e146c9fe8be68efb043c454883d081a25aa03ec2f505d60bc45ef82ff05ee29bc05c854b0a9e2fa45f8865f257e22a43c180fb00ea01f403c8bdd1562273a231c0fb0efa4aec3bd86ff021e036423189b10fba131c2658be1139e0d8c05b8be3002e00a44a949b18812101c5f0836317c5265e05c80bd16024f7c5f5404b859e1ca43bd82f505e201ac2238967067e0d0402580b7002e2f84260885f0ae61c04a2e8bec90bf0bd4178840f082617765f182958bf22fb2025c58709be1374269806117de2f845f480150dfe2d6c3f9829517ca1f5ca5e81db17a100de5ef82ff01720cfc1a080fb01fa01d405985dd0df2161c25b84dd17de2fa45f0807d17ba25ac37f8bdf05fe02e408682cf006e10545e887df2576036402587e1052a217c5ad497d881e1f7c95d80d9005225ae02f895292cf25844e7806717cd2586035806513b1257e4af8961159a143c56849618a22145c570495f8a36147c28a8d228fff043420680390a8e1ffa043c087294d1f2e26f82ab0d451afe33286e880ef1afc03b89c900fa26fa03bc07700f22e3a35fcafd136201ec57b46778cee4e5a18ac3150d7d105e20b87ca911f0a3c447495d80f202a24aac641093611124a4d2db0d82033a188c2e5062208f24a1c3e71b1124f631b86229277383c9fa4939a89e239249bc5ab0b3e509249ac24d260524ce7a582231e7524be8968223222924b65a8815502ce474a495d0af02c242e2494cf5907223d6a493c22104963c6a492c1571e21248e7a08b571e7d24861ce83a323ed2476124824b2131246688e912308ee447a16ac2d505be0b6c5ef49139772145c5d748d79c1e0dda469c3ff04fd23462178ebf08b5040e081810691874c748d98459216d22f61168f96913308b411190d2911f01a405548618446435a41fc6370c0d20be1dd820c900b0ccc3bb80d68e7f12dc2bb8587022211b4402806500ce2fac5f38be117da14dc26b87010ae620d45f793310e4a1ff414b85c101ea1cfc0548483074d20162c38805000620fc030882e907f000c25b8587022214dc41f85730ef201843c28d2d12a920fe3808c0b017a37ea402c4b70222201429b883f0ae61c041978c0b102b02f440a483f8ef24cc43c280ab051e2f7a402c4b70aee30245f5828f102a02e40838b048f9707ac02b473f8222000c03087cb100a20bc28a8537107e1bfc3ef92bb0e7e01945f0800712a51cfe39f807500f2035c0828b04907f306c0038960905f305c003895c900b201460c841712ad2016003841312bd1f2e60a800712b51ea62de940929fa153413f433b8a9a148c22e827f06764e9a39bc0c90e6d032e048809709b2))) (q (ReplayFast.packedGroup 6 0x1a6a07ec2f705ea0bc453782eb17be1aa435e8beb017a160a07dc2f705ea0bc453782eb17be0b3c19a84d3139e259c3c280fb0d7a2faa043c2f505e2005c5f0803917da2fbc2e080a500f22fc4069801905ee29bc1758bdf059e0d0419a808717d2134c4e7896701f61af407e40fb8dee37fc879865d0cfe014410a887f21a64aec15a80d6810f0bd41788be117de170417b8a6f021e0b3c19a846d0a7e150c2708be5160218845e881df263e021c5ee40a585ea0bc403c8bf1002e2f8401c8bed0826006419a85eb09ae03ec26c8be917de1af44e785c10dee19745cc870903be14fc5e8862117c901e617a82f100722fb400c801717c201e413f80a509ae2fbc2e081e6814b006403c827f096e034c17a82f1002e2f8401c8bed0826015c17b8a6f05d62f7c1678341066a02945f785c10dba0af42a08be909a6273c4b390f30dce014417fc8850c5d0af6087883d10ca18ba052c4b7021e134426f8be9139e259c2a088350ae61d7c3bc80d701722c04082807508c6029215cc5730ef20ae203cc01900ae0bd4178801717c20bdc53782eb17be0b3c1a0852f0a5a149c5f18be717d6130403c42bb90fe4aec15cc99701ad079e17a82f1002e2f8401c8bed0826006429685eb04fe2fa426c85410cbe1c244e740d385ea0bc400b803917da006402b80d30a4e09fc25b85ab0b7e0bd41788be108260bdc537810f066a1b74a65862f0d3a134443286f717d220f42a08bf081a7034c2d585bf0072005c17a82f105d60bdc1678341066a2fac02980fb01fa137ca65405385ea0bc400b8be100722fb4209801900ae0bdc53782eb17be0cfc167834104fe14bc2968be317ce0d5c260807917e218845e8805310ca1ddc3ea87850752259c00180b681fb2f9c5ef8a6f17d602f45f08bed0826273c4b3873f0f0a2fa43ba84d11af62fbc72988590bae254a07dc2f505e2005c5f0803917da104c00c82f714de0bac1678341066a17ac07d40d3802e006406940fb97d2136439f89ce81a716ac19a86dd127a52b4a65866f0ded01f65f384c10826043c29c883d0ae621943bc8e051ca61e145ad895312ce0054a1d403985ea0bc4175803917e218640cf404b81121be201cc2f505e21e0c00c86e104fe012c17a82f100722fbc00b8be105ee29bc1ef807d0a9215045808be90bd6134c5f3896706ae02345ee866121be17d41b3407d85ea0bc400b8be1081e00641758bdf060200e45f784c700ae0bdc537810f0fba227c95e865f0cc22fa45ee85eb00fa02345804079821e02f429d897c809b14ec9c3404b85ea0bc400b8be100722fbc263801905ee29bc08782eb17be1974025827f0a5e14b42938078809715fc32e82f505d60bc45ef8301002e2f8401c8bef098e006402b82f714de043c36e85f90bea4b1c5f18641081e4c6429d850117d500e600c805705ea0bc400b8be105ee29bc087833f0bea00e402585f917e21a9c2f286a117c612dc26b84d1139e259c9638673081e2fa45ee8541051201ec38840398bea17442ce82f505e2006401c8bf10bc22d6c02b801717c20bdc537810f05d62f7c026865d0d3a19c413f8be90a5e14b429384bb00f32f8c5f38beb081e20ca026c2f505e20bdc537810f067e4e5c35187cb17d212dc26b89cf12ce1504005829301561d7c42f8834807317442fa8335009a00e202bc2f105ea0cd438086fb0dfe2fb45f88bef007217d402585d1009b1a749a786f6809717d419f86110b3a19bc3504039867e0cd413f86df0dee1a9c2d5866f0baa167200cc2f505e2005c5f082f714de0bac5ef82cf068215d42bb801917c6012c01c86fb17e20ae42a78be5079e2faa025c5770aea0bd4178833f0982131c25d84c917ce2fbc5f489cf0d461a9c254849b259a2bc42304039882214d4087897c80330bc417a801912a60d0402f401985e20bd41758bdf05ee29bc208801717c2043c19f82cf082a006402589cf099200e458085510aba156c2ab8beb17e22f945f486b50df60c043f987d3057900e62bb85350aea0bfc026803917ca0ae42a98bf117d21bec03c80d2809b03f43c0877b0e4e1f74198805680970bdc17a82f114de0bac5ef801717c20cfc00c84150a6a043c0268b01006e012c07d404d8aee14d42a8855d0aae1b5c5f58bf117d22f7435a86fb060212ec94686be809710542bb85350aea043c01c803717ca1dec15c855317e22fa437d84bb0fb900662bb80078006001c05b89ce802f0bdc17a82f114de0bac5ef833f059e005c2b28953091609fc208801901ae03640148be30096000c05b896706c62baa025c2cf05e20bd41758bdf05ee29bc08780170aca254c245827f0822006406c802917c6013429a804b17e2157458082ff01fa03ee3c0872701f5012e16782f105ea0bac5ef82f714de043c00b856512a6122c13f8411003203640148be3009a14d437d81e70aa215342be8b0117ca2fa4a66804b081a1e043bd8bef0fba1c9c25f8417139e2fb42ef85e483cf0b3c17882f505d62f7c17b8a6f021e005c2b28953091609fc208801901ae03640148be3009a14d45f586b503ce13ec70a844f17cd079e17a82f110624ce407dc4170529013613f8535009a03ec58085510aba155c5f58bf117d20c0435a81e7106220643e988a905761afc42140fb84fe14d417f803917ca0d0c15c854d17d22fc45f586fb0d6a) (q (ReplayFast.packedGroup 6 0x16f40a6405b83f2016a1b1c6970cae1f242e743498b6a0e141c483ad094e09fa1a2c82b11490d0ea5c8136866309d40a2832fa866025a196c447131a188a18fc24b23190af61d182bc85ff0e8c0b3812929f2173a15ec24b1b7d0aee236941506bd0ae61fc8d8885670e4c0aa8d06852f02542f2868e852b12541dc42538746059c68341eb844646ea0f3d3cf068a1e5c328858c8027059c1ce81290f124944397884106f2004c00885cd0b9e12f414b80a70ec635ec3b041df894203d208fc65901fb20ec47140fb8be6241207ac59904a6111206ed4a501b9035e135946081ab15ac2b394ce81a735fc06d40b383f60a6c11e40a580ce146c6e180d681430b9418787d8811b1bec16886b525d9022616386d30636086a043c99307624f8a03ec91d126a423203cc31f0ded016612590e680af13e42f988fe80a70554025c24b18d100e61258842806f0c3c173402fa8720cbc19884b501550066164823c802f1514204883c802b17045a480f4800f0bd417882eb05ee0cfc1678bdf14de043c00b84050b0e001c5f3851b003200bc4a9842b0852107c2128bed17c22f945f1870106ae00dc4b380b3016e012c0018015106e2d6c4a385c5075100de17a82f1002e00bc4a9800717ce10ac5f68701066a0b3c19f82eb17be0bdc53780190a36101408782b905ea0bc400b802f12a6107c5f2842917c210ac5f682f714de001c5f3851b0af20bac5ef833f059e0cd42a2853f0a722fc45f48beb0d7a19dc6ff86f717de2f7432e828b057603d2017c007002e0bc417a82f714de0bac5ef833f059e0cd401780370ac600e45f084210836109c5f18be517da00a42a2853f0a7207ac5f88be917d61af433b8dff17de2f74145899705f6035201cc335059e0cfc17b82f105ea0bac5ef8017000e00bc01b8a6f17ce146c4cb80d70ee61dd4392881300a62fb402b8be5083200e202bc0170af20bc417a833f066a151429f85390a8e2fc45f48beb16021af433b808d0dee2fbc5ee865d051603d2029c2cf05ee0bd41788a6f000e2f9c28d82eb002e00bc19a8bdf132e035c3ba8813084600e65f18029109d00de537801914de2f9c28d8405021e00dc5f68701057100de5f38a6f084e108c5f0836917c60d5c0148f98805f0cd4167833f17be29bc00c8be70a36161c202810f12ce02cc0178bed084e10742118be106d22f945f18357009600a46d680390ae500be4b3833f0b0e02dc00180b300ea0cd41678bdf00322f9c28d8405021e1c04017802917c6108420c8be117ca012c3ee88370ef620a44a38037160202245f48373074a1134243404b8a7e151c5f48089160100be0f58be70a36101402c8741257600ba00ccbe70a36161c2b084c10986131425c8be117de273c5f484210852109c33b8be312a62fb45f883010032162c05c804b160100663b78775113e35ec95e8e530cba16fc3524007802e161c17a82f1067e00645f6842708462f8400384c709922fbc4e786a310ba1792003c2f705ea0bc4537801700322fb42118be30a3e10ac4a98029083a2f942138be10b0e10142c082eb17be0cfc1678335000e00e4029880306aa0e941e7837317d62fa421c846480a72ba400b40398ef200be4cb80d88033005c2c3840505ee0bd41788a6f021e0cfc380801917d614540178425084210644a98be117ca14e401c8be909760dcc41a87fd000e0e941aa8ae880730bd4178801917d6005c017841917ca14e42108be1084a254c17b8a6f0a2a1c04202810f00722fbc26385c1111100e617a82eb05e22f7c17b8a6f00322fac01c8785002e00bc20c8be50a7210944a985150e02161c2028581021e0cfc16786a30cee119432e867117e2128c18088010f364c6405089ce80730bd4178801917d6005c017841917ca14e42108be105ee29bc28a87010b0e101408782eb17be0cfc3b792bb113e1f7c2638bef0d4619dc32e82b317e1006636e82f505e200645f780170af210142c08335005e1094210841912a62f845f281eb098e1704319850110b610b421c882917d20dcc29f84850cba197c37b8bf0805f0bd431680170c16169457440198e02005c2c3833f0d461a9c2d680190b3e15e42c0802f0a01006619f80170b0e1a8c32e86a7080a160417b82f505e229bc08782eb17be1aa435e86c115ea2fc4a7385d9060211845f0842d08722fa425d85410dd22294454882b107a121428f837317c610645f2401785e20bd417b8a6f05d62f7c19f80170abe159c28d851f17ce2f8c01c8bf10602014c5f784d70d461a9c32e85bf0bf22fb495e8019114d014e17a82f105ee29bc00b851517d6157c19a834927be2c0201cc2f505e20bdc53780170a2a2fac28f8be30a362f9c08f84d509ae13645f08bef139e0a5414b833505ea0bc417b8a6f0a2a2fac2a786bd0dee19742b385c105fe03d200ccd7b0c5d005e17b82f505e229bc1758bdf067e005c5f0801900ae00e45f680d300f209fc29685270d4e2fac5f785c100a601f45f2407985ea0bc403c8bf1002e2f8401c8bed0826006417b8a6f05d62f7c1678341066a12dc052808709a2137c5f489cf12ce1cfc35e86f70cf22f7414485dc810f0bd417880a517ce12dc03c8bf101a6005c5f0803917da104c00c805705ee29bc087833517de1704043883d0ae61f7444388650ef220b407d8be901fa1bdc32e8633065a) (ReplayFast.packedGroup 6 0x42dc11190d080ef0b6401680d500d6036c3b78773113e1d7c03b89bf1392272c053c3070dd901de26280a700ea041403b40d5821e2eec5c68bb9177a271c29d830700f612fc37d806501aa4c6206cc5f90bf6033c371850d0a5a14cc0758283026207840b186fb01b20b64092822f021e00b40d687a5104e1ddc98480db060e01ac0328a0a845f049416c81e106de230c55589a90cbe2b7a06cc65d01b22a6c54c8a97133e2a3429d84b9085e0c1c03d92bd03530d1424440d98df60a0c19b865d021e0b7c01681a901b2036c166866d045e37ac03388ab191214ec95e422f93fe02f44f941a984be1dd20b1c1631932324464b8aa3140a319425c842f0a6e0b7c016806700f6384c0b4c0d510d9058e0f0812502c62bbc5718ae7135e10bc03490b682c70b6401681ad0f4a1ddc06d806b00ca28da075c13101d634ac5d98ad51906309c6978d27024a0b52075c283026203ac5f18a77183e308c5b0896118422fdc08782db085e21a485b816321d503ae075822f02d22a4c56789a715520b6432f4169821e0b7c0d48c7f18ba31f44fb81690972019c3af828883530b7c08786fb024a0cac65d8d211a520c1c03581a910090cae0878869197a32e416ac06b085e42da117cbaf16f22e2c53382d9021e21a2075c32b03c22ebc5bc8b8b17622eb453389c300f601ac25c842f014a13e487740ab86820d1c075408d8bea1672026c6a10bea1b5434a833f05060aac15282a9053e17e42fd859d026254ac34f857f096e134426b86e301460d9c35486bb0c8a191c36080ab009a02341178c6f170a31ec6418c9918ca324464b82d305f60784207851106ae14dc2178ebf0fc108be22d822f196e32fc6688cc714220b54665445b97662f145de8ba91782272c16ac40f06ae01a4468422f83c2049416a822f19e6337c67f8cf719ce10bc1ab91b2845f080473491a5045e1164032934915c50b565148a2f143a28dc1008357234902360888a11140a272c50e812504023992026c2d5009a023422d85690cca39ea2b4c111137e282c5078125085e39c222dc2d90a821bec2b481e110d202bc6558ca5194e281c207835700d2116a057c6fb06022f2c05745698df615a437588a9115637ac0ec85710a1f143c28885171775143e5d8850f175915c637d883d002e103c5d5861b16d915a61808307170d02362a086fb0cda1bac4548569011a2e045bc8511081e20f22b4c1110ad215c44f889f713f60d5c33c408d83c2150433686eb11561bec6f582d313e6002c046466d86020c1c62c408d8a821bec37588a511561d7c6f580a905a601ec62c404d8df601340f0808d192631fc4fe8c6b0a761444207811106020b4c3f0404d8df62e3c5d7891313922efc183840f02220132046c2d903c204943368ca919922834180853b02220232336c6fb060e19b467a8ce3143214ec288840f02221f82336c201234a46a422584331a22195216ac6fb05aa32cc63b8d0d144a335c5d2811100d20784092822e85ab1bec2a082d518b6319c5bb89f5060e0b4c0f0811125d90b5616a8b9317122e8c3368ba685ab0b640f081250cee0b54658865f144519de65a8a270cbf044443442d58a8210bc8e28e710cca328c180808c81571ad4483895f0cbe1a744b382d5021e02ac4ed8b671862301c005881481571bec2a08677081e19fc41a89d916ca1d7c00580aa8d6b30045f88c351866309c6068c1d185e0804217835723f11a765fa8c1317c23054601866d182d19fe20786fb06ae145c33c89d117fa044422d46798a821bec18386651d924c6233bcc1f18462fdc6028be30cdb10bc3328201241519862078309109e145c692465f94e229dc53a8a8112be29ec53c8307081e0c2437d85410cca4c62319c64904d615bc10b462f899e1344a654621845a4df40ab8b3910e1180e3a788708c030e4498a45e1aa561a7c22e836c8bbb055c624456b8cf64b1c2ee867c8677371c25585b90c8239ac0ef924d067615aa2efc0550adf0c442b745dd8b3e16642f187cd278d0c4613b814f29760c422eac8e1118e0f4438e45d18942032c76e45c58932117c13f40fd81fa4df22c6c4f911fd162e2cc858387220aec9c443bd8b420e1c1c283bd0b4212122bec38710a60e122b5d4a106fe22ca2b3c3d1108915961c994ed06ea0f7423684e306be158e223843e8ac31244056809481030444086808087fb043c08683fc8abf17cc39a455d82a21d4a2abc40111a515462f983f90e69020638787510101151e225893e8a8711dc6a6837b28b219446a94539849a03a429acd4f010a1d6443e45158722235a280c24d2a5d060e0c1813289f71914a0944e187222422266c58725e5105e0bf8416856f093415b44c38092330438744bd8b72127c25ac445095311041c494fd0a9a148ca50827e894f190424f8a8a8937078416c833285d30ba44834289851201ec053425585ca0952245c54d083209fa243c4db0d4512162a985ee88df16844bd93b313261804266852b0aa60ef413f4463875e16bc24f838688c3198c32c430f861e04dc09a829b05cd10e626b94548857135c33d44259c6e10ca211c2252586500220bc5b102960f0c5788021084a522220ac3e72545104640084d915621f02206c5b317e5102e2d48137026608740a88e4728a21016223860287731a5ca1f8844875317cc27c871483f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151401d88350f661ff43cf83f9038d013605289ad0016044403080cf188a310461e8c3f0df6103c2a2804d005a4d2454140cf8016023609280cf12450186264811100c1019600584c9022207840ed806197b22f545eb8bd117b600242078517266200ea015c08d005607840ed89cc805726b4052808d005627b44f089ef13d227344f584c1051a1bec20783570a2e151403280d9009a0c1c180802d13c627944ce829f0b2100ae4d680a5011a033c0308d71005604944ea80db13b100ae4fd802b13ed0186069892307460e4c8de402b881e0d5c06980d901b6049450289f90df61514026802b00c2246a06dc517081e13044e789df13ae0a3437d830b0a8a08ac3f040d99cda3a140ab8ec2800b01ec2cb85b3014a18ec2fd8131015626b42fc83670b6e16d430a86110c26005c046859b0d2a0014067c08d005d00ee37d85450ae500be02f8024801313144474005801231d44fa8c3b18f631cc63884c502221bec20385450a2e15cc99c8005194225a2002c1db000a5072004c62d019e328401781e1001100be6098957183a2f4c6088c0f098a01a4002803b080e151428b802e80130b6409280d300123d1c7a28f410b9221543fc93f506f250bc7a1400982220a340048005098a261c4b189831302115437d830b080e15143f040d39e7e46d40b09198819f279c4e98a291442287c18586fb019e328448f40cf880e076c1468113007600aca81849a817b3c644928f0e80ef1bec1859370802f18ec00b406b8df64bb200bc5b3011a26b403d80ab00ee02f405285970c5a184c2fc85fb0c2218542da85b706ce04c434f857f0aee13440678017175a2ef44e38b7116fa2d945dc840f0df60c2c2a081d9051e0b646f5806b1156143c37586a90a0d005e04689ad019e02f40528695002e2de45b689c317562d845d98baf051e01a40ec840905b21bec185806b10d24dc428d8b8b0ebe299c14f876505ee2bec18c823c802f103c28b80d301b22f045b38b7316fe2ed437d830b0a8a005a06cc517081e036c06c837316c62edc5b78b7b05b20764147806a81b30d5c90b91b12432476475b85cb10ae1e3c39080d881b714fc2a08bb681b3145c1ab840f009a20dc093894702520b640d183a5273e4f3a069c51706ae103c4de89c51372272c4dd89c90a8a076416c86fb06160dcc3f082272361033e08889c5138e270c4e4835706e63aca05ec4c10992271a055c5b3135a136c2fc85b50f5501ee2d980a50b2e07ec2fd85b700f501de03b85f9173d01de2d9808d138226b45d184c50222029428b86130bf6184430a8076814b0a94350408d89be0aac352407b855204dc0c6407796be2e845d48b6b16ee27042a284070df60c2c00bc1d9051e005a035c6fb061615043f0406585b2049498d404d8a2e130441b8813109d005e16c87e0801300244668984801300240028a22800f0134003863f0119001e026865d01da02342cc86430c8219c433786730bca17e42fd8077066a0b3c19f82eb05ee1b843538577096e135c26d836700ca001c00b807b00d601a44d5407b80ce01ec1008cd7014a338a03dccbb014a32ca033d0d10896433200bc30900ce01ac00b807b014b0d5c86690db044604dc98e407b8a3601ec60e8a29196e00b4069828880f7146c2a0807b17ea328c016830125fa036a03dc51b014e228c45292bb0ebe036c067802d13a5005e035807b002e287c0758cae80f728bc65f8ce7051e0a2403d82fb0402548c3ad401780d6005c5fb8a09051e1d0ca2e8970802f1bec28d806b014e21a445188a511524aec3af8017019e28ac4ea8a130c3614140ec8785189d019e052806715aa269c554806901d502965658aa7156e02f44d240678a2e103c1ab8067135e2ad4563806904024332033c6fb0a824c6418083071549001e18482f705d60b3c0038067015603646418a0518ca31ec01680cf24c2213a033cc7f153227f463b8517005a019c42792c101b5019603280a5190d01960328aab15be2b8c4d48abd017b0a14053830700f6080445287c504ad01960b1816900ca041405e4169821e288c51b8a2d142e103c37d85410a3e0c0498c410580ca041469380eb19710416032828f0a3e00b406d87730ebe1cf4144876500ea041458f4163985a348451a8d0d198a33bc28f802d051e0194100935b21a60e8c86640ab95462a4c54886fb0a8219b405540d98a361bec2a0866d257a228c45292bb0ebe036403380cf01b600b462e40d993ee27d40168660819f019c14440a593f631f454b8c61192231d4088851f060e1bec2a080a48157145c052c40f263101de05585fb0bca03b432e86e3019e15fc29685330c2e1a9c0988337050601dc0b180a51336273c4ed89d913ba259c0b440a5814a30cc53d8be9185a30c45fd86fb060e0b6c4b384c50a764af443188a512b61d7c2eb8850814b12fc0528bf114de2f74053896701b102960528a7914fa23140b4c42f01a9029625f82db12ce035405280bd97f203ac61740a5814a10bc5fe40a5897e01ec14480a50eb6227c16680a7186a02f4606416396b62da45ae8b6714ba26e45b28961097203ae05380d9a6be0a2203bc5f90bf6033c371850d0a5a14cc0758283066e04c42ba865d01b201dc5c28a5f16fe2dd45be8d55137a1bec16f802d0a8212e403d816880ef01dc5368a6b14d22664217806901ab) (ReplayFast.packedGroup 6 0x1a961118a4e8d43088c34ec71b0d37165c52a468782a24d5a28fc5971f9a3e946a381df1f9d13262f992f485bf112c11692d90a66526c948815302aa206c3a59273107601cc0388e392806147c16f84c901521d74449893f0db119fe07a82510cf311b46a786778e3621ea2f2c9150bca4a6a336c2ad033d19860ab80328c5f1fec2c541f182ae0944624401d804600740f88bce89e30cd41a082c10a9113ae6ff84ea86f7165c11e837b039a052c05987c289d749941c4447188ee113c212438d87f23642042c0e908f20212143c1e11fd63f042cc8219043a086c120838f0b4a3fd42cb88e90e1e244494a81a119f2067c8018f8b037a077c68d8fb083c3376c5ac838f2722088c10382fb1b7a36e4095812903c20b4c1438a1485c3127c07a40818c263f7c1c785a51fea36f46dc859911c21c6c0009509149211b423e847110de02041c685f308821f7c80584471126262c10e89110cb60b8436c447f9f62184c14843e5871e16642cb83e51cd6128c11b868f048209bc14884558446210a1f2c5a51fea01467d880511f810f862b586ef29c6123c564863906990e3e2cc85970b3e51247e843758b3e400a194c56115150a462cf8fea81030f9422a8a8480a300043fd8d1911d21dac3f7880f0e3621bc2cc8cdb00a253b4470838f071a11b423f84450882138c22383d70c5e0f9408794ab0fbe1c94449865f01021a6a087c10d021e030a040c32905221b6432d40518002203c66d87fb1a321c6c437859907ba0f6427184eb09e20f84222844308da111c1ba8081071e18bca5587df0e4a224c32f80510d360a2c478465f8cb2195416e86d88c5f1bf437f8654885f10bc1eb46238b32240ca0b88c68c2f2d649d4461384d617ea308c47b18f117ee2cc85970917122c10b420f8b2e0d2c10780f48bcf0a6c150805483cf166410e8d6303cd175e2cf8d308b2305f40a540418b320a7415182168053030c01480408af3067c15882188ae7169c2cf91bc8ae344448ab88dd209915be2cb826d069515a634b8d390cd10d2e13b859906961a1a2a4c64704361b4410c82f1053208f22a2c44f168915061d6848d070d142e165850a8a6f53d423685368a7f113c72f453b8be61c7229bc44f045a4edc299881b02a21d2c5ca87a08a6715ec98093b68a370a9ca5f451789ea13e49064511829e2ffc5a9833904f5143e34b847b049a4d649da450b8b32310c21a450584825452260c24b098113a60ab84d918a9137e0968c5489b72cfc69d44d98e8a1e32263c4f51a7512de2cc84b6898b092c0ab84c18fa24e4225fc24b189512e6474874d1c8d12de25286ef1c3213ba144c4f30511126e2de88f48823088c20844978d2e511c6a7448b8622086a242c39d02c22104285441988321214244c55326c5116e35984e90db110de29194a10f510c9e2de94f507620c9c2428384864f0c9c9d6442987ce26d2208c16702510e96225871285271bec149422f874a08ba00bc541002d10263248410880f113c2114015882600521dec921125105ae03a816a874b01d496b42e985d24d2a0fec64303f90226323808886f716dc3e341638542058a1a2c5ab0c5d0cfe2da93d883c707240f1432b88361e9a184c5ab299500de14d8036860f149424543018b6251a20ebc5b703ad0bde6a7937d0d2e50b432b86670b9e104c28c830709820dec47185450d564e1a174c5a91102526430740658b5e019216dd1730492459a02ec42900b90b560ca818f05365182155c5b5070d0a4e086854919850a3e2a985550c550a267398436850b154c2aa862285071074315407d80fa435486990b1211e26dc85f4015898e0052033c067089e11648fc42638492092c67e41a983521d248d3425f81da22f47e4418b8672062a12bc91904ae479c23c91ec84af11ec24191e2845f43e41259104835b08b484741a98446089485a4181869a4f0a0b4c6d10a9e1b320b1c1f5260902f67f480c921a1013605e804d125504be29285030af20fc2092d13f07f240ba00bc6650352005a090d3bb0b29044e1e081a709b2007a088ca5104da16ec2b740ff8a9603fc259410584e6098c11e40ed844a088c7c940eb8fda208c6a340db8c82111206cc6f30639034e0c0812e819f0f9c77240ab873a235a053c3e711e502962de814a811b061c1e1812080f7191c4c440778b5e0ebc2d085e709ae3a0a032c3af0779018624b8d4a809b05540b390c6805700ac84a8459226500ee0b38898805b442c112908a8057113c2259090802f19940534009836e08f2003c91d211d001600385970b6602944d6807b0156005c31d86130bf217ec30886150b6a16dc1b38131000a00ac08884c900160134016800917c62fc45f38be5081e145c01d933110a24d245374009814a26b4032800b09920a4c08880610df60c2c0048c1f1852103c2a2808d0fc20b6c03b408d8a3e01de9a48a7880131bec088800926a20ccc16d82d100ee29dc1748c0480ef01a41ab822b216501866138c2f06ae01a486e90c102ae42ca016c04d014a26b4032800b011a13241498111135a02940168c7d1922321420786fb0616151403b87e105be018203bc51f00c34d2454b402d801613241498111014a033c3ae875f102201dc641884f005a018203bc07705be0182067c00b09920444052885100c34d2454a8aa315260c2c37d8517081e)) (q (ReplayFast.packedGroup 6 0x9b40ef85a5050e0dd47fb8fb31dee2cc47d04375888e0a1c2d2826d06ea083c43d88730fda20ec9be822d1f321394773437586ea3f6223fc0f504d90dd657f8eec866b3fdc77b83a303ce2c62196c96528310b7e2cc821904360c7414c8335047d0a5e13785e48523112c23d8424850f167c13682870d82402a143c0ed05220b2c143426d80a2079413683751cc60a5c2cf847f1c6e338214bc59f0b4a3fd2136c05105be0cb414b851d04da16947fb451d8bf60a5a196c51d05be079402880ed0ace3fa419690048acf0e442cc8597089623e459587e71082159c7f68fa9168e09d40a885cf0d2a541c34745678c260cb47d9451d85be01440768fe71ffe0cb613685fa85bf079402880ed065a3f9c7fd85a50c263fc47d68697089611eca11881d10ea0b7a196c1e500a20cb412c82970d2e11dc2fd82411a9e35446a6887b07cb208c68f432d83ca014407683910a123fa43098faf0d2e0e4424182290fee21e416fc3e50cd5079616f81e5065a3ffc2cf900907220aec2ca80010d7511ce23e87e0865b167c16f805101da11cc23f832d1fce0e4415d886f29623e5a15dc5990ff21fb415d8378865b184c7d68391065a1fe43f6837906be12ce23687f4865b0e4434b859710aa21ec2e4862d0bf609046a7866908da1b941968edc88ff03b423f44738b3e0144076847305223ff42fd824111d21d547e08c631f1511ce16f80510d2e11cc241839127121fc43fb883910f2173c6a782410d3511ce34b82df00a203b46d98daf1fce2924000887d0e1617ec1208d4f0cd211b424084731dba111c4639263107619541af851d0d560e7c3ef88930cbd0f9612085fa85bf079402882970c2633642d28ff71fe2167c7fa84830d2e0b7c77885fb0482353c43d87f904520e2c439883b1072353430985990b2e0f940a8814b09c24df422384410886152c25985870f7e522401244e1845a3e621f2c3f30b3e16947fa942d0c5a538216fc1671015079602881e502220a5e07685a51fc9079602880ed03ca04441488fe7072225620f2c44700a207940a38599088211b407682911fce03ec7f741e58b32110423680ed2a260a442708fe680a3079402885a51fb63f647ca830d0c010796028829703ca375c0ab879124e615ec7cd41e580a20a5c6eb87970ff21fb40f2858b00a20a5c6eb879124e6055c2bd8d3c83cb0a5c02882df03ca09662d28ff283cb014414b85dd043a375c3cb882301da07949f98cd90f2611dc2d28fe502863fda0f2c051052e375c2ee944305b21e4441c81570ca2173c2e5839503ca18c412c886685bf375c39080818d762132028c59f0b4a3fd402883750896397c7e040518b3e16947fe8ff500a20fe47c5405181da0a441f290090102014214bc56719aa09042cc80ed0522085c10e85970b3e16947fe8ff5052e0b7c76e84470c0a226c3478ef5201209441948fb085bf167c7fe859f08da16947fa82df08b23e7a16fc59f0b4a17547fa42978b3e16947fa8ffd04820dd414b82df1f623384a7f882485bf3fd403a82df1f3d1b66152823e852f16642cb846d08f211dc7d882972011159e12085670b3203b47eb821b05961b5e3608fe28da71804689940c8d8317cc5244567848203b40ab86c10dae1b4c3f393d30ace09c236bc5991fce086c10b82cb043a400409492730be6238a369d249027e06f442092510b2e0e441bb85cd07e64b72360c24101da16940ab85991fca085c10e93568d7b4a440f0cd691a9d06ae07a82e108da35447e940ed81da06ac111859f03c2169435e8fd90d7f055c9ab46bd8d4203b235dc7ef0ff65442353c3f91a1506ae076859f03c2088c35381ab27221edc3da887514ae33a4223844b1f3a1664220846d1a9e3e6c1708fa08357167c0f080ed0d76055c0a882230b2e09040a681ab19d23e520d5c6a70b3e078407686bb02ae165c0a88241029a3f6c2cc87b5103606ac1268fe105c23f74075886f113906ae353859f03c203b435d81570b2e05440a68fdb1f4e077c7ee81ab1a8d1aee07686b584464d5a353c0ed0446167c0f0839103561c1c300835f088e1aec35a82410d4e055c7ca46b5844616649c88a7f0f6e055c92886b51fb91aee076859f03c20e440d5835f088e180438385990d761af423684411f391af641093908d7703b42cf81e1072206ac1af84470e0e088c120869b0d4f04a43c492511082173c34a86970d4e16642cb868f0882401235ac4410d4f11b49c4469b8b2e4e020d5c0ed0446167c0f087ef0fda1e3c3de812902565484760939102ae059416982fb0356209c34d8da51b424c22076c59f03c2165c2cc944919da03b428fc3910a3d17063008f928a3f166400089090fde1c1c1af94171f9d03b62cb8599289233b47e680ed0b2e1664a2480f51f9e112c0008d5a81db165c2cc94490b3e07846768fcd08da147c7e385c101da03ac7e782e11fa6353c43e93331f251706120824b04923f4c2f28fa481db21bc3dd8f9301da11649a9865926fa090412486951fa64a6c7d2451f8b2e1664a24859f03c233b47e685a503fe147c437887b0d4e3f3c22592911036498c383838b1d8e3e4c11d846701da4be432c82410b82518430d8c8a8a3f165c2cc94491f9a1fb441180eb0a3e3f3c35382e110fa3f4c3de824d01da490a359d3151f251a9e0ef80f505c23e9423692891fa5) (q (ReplayFast.packedGroup 6 0x86c10b86c9052f1ec4345420f805e33b42cb8599289201047e780ed1f92167c14b8fd303564bdc43741ab805e0e3c67685970b3251240208fcf01da3f24a78821d042e090435e413d805e33b42cb8599289201047e79291103620ec0178ced0b2e1664a2480411f9e112c0768fc9027a057e49f8fd4827b166416582190da2087436a9402808300bc2cb8599289201047e380dd805e03747e980ed1f92184c7d2838f1f023edc07485fb048214d4236848301ea3f3206ec02f01da04447e4404181da00bc2cb859928923f2409e8fa5008203747e94041805e33b42cb8599289204f47d2815f0482010422c8f92808303b40178fc90b32085c10e81df1f9a33b41c7937d008221ba0afc5970b325124017813d1f4a077c7e680ed1f9233b41c7826d08da1fd4017838f0b2e1664a24869701da3f240af85690cd217cc4398fd51076262c10e865882bf165c2cc9449005e33b41c7813d1f4a077c7e6826d08fa366c02086970f2e21bc2ca8141248a195432c85f302be056c18582dd00d504f601785970b3251246768355071e01d409e8fd304a2083c1438fcd035603d42c08b16850f0944241826d967a4e220d5c0ed005e3f241c7859901ea06ac35684990be617ac7ea898b0da20afc58a420f84a201d4076802f1f9233b41c78599088211b44d08d4f1aa205440b0887b1dd61fe49c48fcd004a0d4c2f98fd4827b00bc676838f0b2e1664a2482e10a3e3f32020c7ed0b8100be10785a5050e09b4076813d0ade00bc7ec8157165e3e62017c26d050e16fc10780ed027a0a5c186802f05c23eba017c26d050e083c076813d061a12bc0ab84cf08720b8417f82e11abe12bc23f80750b7e048c2cc85970f1249246eb82410436085c17295010d1e3e7411f9315068e0104150838b004a00ba267c25910ae11fc1d184e516b225ba21cc30d095e055c2df85990b2e3bcc24f8edd099e1e249248dd70482085c21c8e96899f15ec77342598f1e1c8412c44af8ade0b847ee447f8fce1fbc924878f04b10c362b7859701d61e343cb886f0b2a09649f0844b14ae500c40d84350d62142c7f142598b32055c6eb82358d0604a209ec5a51fca08d41708fe90b4a3f942cb8259086611b409e838684b316947f2881b117a295a11ac599088e112c4bc8fe8841f03b410785a51fca08d422c8f96846b03b41078fed050e09b42d282351fd2077c07a846d093216fc547869f0d2e3f94091859904763e5c1168ce9191a21cc47186ad15d217ac3338c9d0dca1aac3658fee846b3f942cb80eb1fca112c43788bd26f9083e143820f02ae007413685a5046a0c347ec8f990c26113c7d5925704b10c362cb844b01d6096634b859910de21ec32c821d045a085c7ca82410c26353c23d8f8e846b165c7fb8fa1045a33a440d830d1a8d083e00e85a5050e09b42cb820f1fee3e842bd80eb0f19083e2d28597046a083c30985a51fb23e642278620846b08d47d5847b0a663e6211ac597041f03ac0f3c5990b2e1e3442a887b02521a0c24b41c38482125a00ec01d050e09b412c9005046a40142cb81c303ce0e1c236820f1f5e26dc7ee82ff06961e2412088751a9d083e309820f1fb90cd622c862083cf401434b838b0b9e215c3c782fe8387401434b859702ae3f741a58241038621cc6a7846d070e0e2c7ce8459045a2c6c98a41c382a2055c7ee80a50b2e184c93181c3070e0e2c0f341c39072401434b8597038612bc2be838b0b9218b414241c38aee134c26787db03850bfe2bd8f9c846b3bcc0b394b71f39083e0ab820f02521e2c425940d1f39083e1168f9c83cf4c547ce40d98746079c17f401d850e09b423f801d01b21664221848d03be165c107815102ce055c33c824106963bb4012834d0dad00962cb83b5070a107c01280410df1083e136828708fe007406c82350cee083a11ac26d050e11fc00e80d90b32110c11a84fd066a09b40ef859704820d2c36b82511f6a14762f984e0846b0a1c136847f003a036424c848d0b4a16642cb827f046a14741208217043a1a5c2ea8fd905fe159c77645d5850e1a5c2cc8241042e087413681df0b2e094466c82ff1dd2159e1da83ff0709147611a826d08fe0a1c00e80d9066b11b46a7887310fa49cc390857b02823e5211ac26d08fe1264246827f07fe09b423f8287003a0364763838b0d2e083c3ab85ce81b316642218499091a077c2cb833504fe03641a5825b046a05440b38ef7076a0e1420f851c846b4d5c1168fa081b33f840ab81df1fc213842f9900d07fe18e416580d904691386471884d24e61c840948141081308741bac24100a90cd627e853b20190076143826d03be111c19a837508123e84116801d0d7e3f8200ec22d0b4a3fdc270838b1a1e054400e80a489c3165c1c284e10fb60292270c151165d0dd6136833508fe077c223846d0b4a0a1c1ba8fab136e3f641078873107613849be43758d2e111c23685970baa0dd41c2838b06be1f9c3f588411096173c9be815727c10dd623681df0baa111c091837d08120b7c09185990ace090410b82e5047e0d1c15083748acf159c6a745d5888e165c1a5820f0482159e4398a57045a159a01bc0370c19159e0ef8f8f1efa26cc7c8451d8df200921f5c5f310990dd61f58024866b111c23f846d04da077c2d2828706ea0cd414389b719b217dc7744375888e) (ReplayFast.packedGroup 6 0x1ed436a88b08ebb112c32383c91f751b0e31b859f0d851d6e225875a8d871b1c36192a529a91d6e1e48fb6899f133c202918c8eb308bc9b444cf880a167c8b2915718ae45c411184bf1e6625ec1dd8345061224dc2be8189099d1d5e0aa8b968ea7087462540a191d6028409b43278b4a0c9a3a4c1d10e8517ee2fd92ce86970d2c967432783a216dc19384eb014a1d1e0f182d48e8753542b38d488e8315642014369811e22bc04a43319b8e12ac1b4855b0661178e23b85e28b1f15bc2c7473f82fe1cf61dd89368e6b112c1118d5714351ca61f98b268e4f24dc3e783508e4b17240ac81b503ed1c4e0a881588e23008c384c0ad095d03362d080cc8cc70ebc10642f782521e243c5927324a2210443a884b05ed18d623b839d28624e12299c44f045a15ec2998c490f16198c539408388f60944041927f2831061e0c3863528ba1d1a383c221089a4bc2297c707292e50121f8c52f07e11bf62d18b9c8ccb055426f45618482158404b869f192a199446c8c9e8017088c1268483276a140453f87b7001625da37dc1b7033d06ae2ce81d10356552237cd40529f204a2376c64129cd1bae32493928dd34d9411e46e78c92124a36fc6490dbd1b8e5759434840b06d410246e180aa0c3c29e46df8b5e49d22bcc6410af11b66223850b89c61aca1e7c3f30612326c34a8cd286b71c742f9915d06b633ac6a5435b8722112c1ad83cf0fce1fac928929519f510d629d915c879f180484e435b8b2a1fb44729295089610d41ad83cf0a290ed613f8557076a501a1e0c3f30a150efe1e083be8daf0db41c583790fee4a5436b8d4b22b51b5e8ab950b21391b262d986ef0cf6135c55c43118622085a35fd2871bd11aee0a0839112951ace250843e834f3f7c0d38fe087f70fec00f46ad87221a9a003c91d1d5e001a34dcde1028117062a985c108051a3e1fc90408d1713cc27c91708207040c048468582ae48422b3c5590acd1a062a79434853b128407c40b1816e02c414e92a8875b10043cc43819ea23dc40ab8f4286d312ac04b4087856a081a01ec3ad1326021c1d88021007a166420f838106d119e632484368cef03d4072466b8aea15dc232465f8f122104a1642e9836a0ba21c0c5c503021d9c1c043ad88ba0eb41b4463182060cdc05b40f981f2025a295c5250a5610fa302d34b290a3b522fbc3b103d10eae2c0858708ca0eac1b643bf877e09fa2ddc157009510162d78dca86c70fb41df8a3a83c32c349a941a783c2069c7ee85c91f72087427a9481089e3e520f0c3631fc6009420285bb1fba191c2ce85b505963f6c7dc821b08ee228412081e08bc723ec9c7893a8bab113ca3f93b6880b3f5c7e38223004a0d8c7f18697080a3bb420881670f121e2c420926b1096173c2e593b50cb20e2c1ce862d1f4e111c1b38fdb0de20fb41f782ab0b83125413f44059f8e10147d3850f0baa3f72202cfc706c63f8c0128f831f721014223822308434df438d886e880b07a444093b108420f041f78fdb0ada0fe469f8fdc86c700942f983631fae16ec7ee84f306463e521b1c5f30b2a20343fc83eb0f1e3f1c111841101fa3bb422393b11fb60a047c141a78b763f5c2d483631fc617cc202815107720e2c0d3844701fa08947ca4405836a04ca1b1c5a90b763f5c1b18f950ea608940a885e301fa10141dc45bb8c9217dc2d480271f2a111c2dd80fd0be617047f145f78c923f1c2e08fe30be617dc2238025004d17de9f080fc8bc717cc7f1802506c617244c58fd70bab3f1c11185d516823bb22eacf830baa3f6c0628fa70bb3093442145d58e361a9c437838b26fa00949c645c9836a4d2a2e0c5a50c8a17049638fe08b8316941b1898a8b77087411680550a7a0c3c7e344438c8a117c27e84428adb191413f834d093a11121b1c21d0b8216ec1ef856d02b222d41c581510daa0d8a2e0c6450b3a08ec58a82f10542187ca6045bb8c8a4b247ed80271f06111c1fc937d10d621bc928880d112a4f341eb44378b7a110421b844489cb16bca7e84e5070d15e62dd94c9093e10dc220456988f234da0fbc1f727e1159e3408d828a3f1134856450b97064b84285411988b2046201dc03b0f39142e0b085cc8307060c11e44e5876e09fa0b8c17102e608f214fc5e3053e121c1c344cf8d461f2c2688094895f0db4456836a8927077c250932901ca1d9a21cc47711290e3e2ec9472809f16642cb804f278e1a4a186c22501a90c2e8c88cf924690bfe2cc930c85430afc15042ed8b32360ca98821a85bb156437b42a185da067a069c1af01a5083e2cc89b3266a23720d5c59102bf166415f8578827b120c4d940ed8896225c9484025805e03b42cc859728923f240208fcf004a04f40af8fcd08f211dc7d28fd304de065c0a1868f05ca1b620afc1ab005e165c2cc944919da00940af41ab805e33b42cb8599289201047e78cf91f6d04f6012802f19da165c2cc944900823f3c09e8fcd2522057e40d9263070e0e2c359413d805e33b42cb8599289201047e7844b26f20e3a012c02f19da165c2cc944900823f3c225838f08da00949bc8fcc804b11b40178ced0b2e1664a2480411f9e112c1c7820f027a4a4440e881b2492498c41d84e503563bac7e9815f005e03b47e4856f1f8e124c2a5859f0b320a84120868502820544012827f0a4e4a82150c5990b2e)))) (q (q (ReplayFast.packedGroup 6 0x9f48bb84a1070e0e2c3c94661a326055c37386610f221e5441c8879092d1e0612087808f3f0074278475b80c603fc76e4487a2ba17cc4229251090e45643ad8777a2aa0e4461b90328eb709042f9875b0b3a09043bb475b8eb603d2243d15d0be609043bb92da80a30074243805122ae1dfe8c5918f07d61e3c612822d214d014621a80510efe17cc8c491930722055c3cf80a7814e45da3cfc055043a1be23bfc845109a49243c787bd0efe0d9412582038eea49140de82030f3b0884854477f8c9216740f2c75d03c901463bf80510f3717cc8c9917702ae029e02590ac80a31dfc05380510f0316547128b9707ce055c7e040a78efe4ca41f98781014e1dd47e0477f80aa1924373821d0b3a1dfc2f9919303e2441a3bfc75d0081121e00e8487231e17cc3bf91830a0340f41fc85008eff17cc2ca8e2507ce3efa280c0a71f7d121e21a877f0e3a17cc8c494ad0c9245dc111824b189205441a889370f960e2c2438501066e441c04a808f093a041a101c20302560ab43ccc1a1033d1dfe38e85f3295a19243bf91770f6a088c93984bf02523ce439ec1510e791e16954832129a91e06125805126520fcc0538fba8eff19248bb84690446441c25f84a112f63ce23bbc64922a21dce73a909c81db06f4076475b88da354239ac77523151b966eb919286cb21048b9836522dd198688393c5232513c6a5687430c920c5c9fd8726853f49140a0826d837a0544076d4d506a21b9434a866880a3092c12890fa803b09b412080ed003a45fc8be915322c2055c260875b22d90076076826d04820074028915b22d246440ab844b0d76461c3af873480a30074076826d053e13c48b3844b00a2457c3bf899122c5014622586470596086410e80511f7113c614f84f10482198235ec2410a5e4fa435e475f84821d6e32382cb04321c1e10e85dc89e3112c3c182410c8e0b2c9678219043a00941f38361161e1f9c0d0924927a2067a14fd14f22b2112c3bb91510c8e0b2c10c821d1f6e0146a7883e71a290076076826d048200748ad9169231a4644322815701ca17740a0821d0f2e262c3fc87ed04fa162c2499186803b03b41368241053e00748b2916700a2457c11193910f6a0ace674909e80a303940c5916300a240d40b4c3e70571007613680ed053e1d6c00e827d0e0e077c3c2401d84da03b414f875b0b3209041658219043a00741f381690bba462a0b4c5990596086410e826d01da09040c585dd0b320b2c10c821d048246141598c491e6a05442cc82cb04322c541a086dd09e233740b484fd0f7e28f423593068ebb0f9c38a94210fc91d6e07292cf0e0f1d743cc438387160e0a267c21d14850a7e8ab91590c8a0a7c13e8493079f45547db83a587ce077214fcfb720660f9c0c582b922a9062e16580e50c8a124c547831d03a60224556834c81db09b426780ed22a645848bf872702a21304152916c81db1dcc3ad818b0482167c967829f22be03b48b1429f8b3e0f3c23b875f0749062e2cf92cf053e1c9c184829b0776062c13c44cf899e19fe6e59164899f09b433f82411b960a948b882231892054439342a58c8e4b6a136c4cf04da461c8ad916922fe0a948c88707231a1df622585088e0f02748ba86450722167415dc2bb04461e3461242a58ee60a92284c71d07a6231a152cdcb231909b6267826d229e45848b182a522ce0e44383850922c91c1e8b1916122ce02748af82230da6427a152d14f1b96459404f915f01db11dc111850901da0e2c34a830884db09b415283e5013e1c1c8be84c522d91c1e3c084770efa092c6cf870721511df6a51917287cb454c8ac897f22a90a9613682a50efa45e423b809f22da092c4ca82230a861eec1f287048efb167c04f83cf08ee0e94125875f88964a2a1d2c477074a40da1e7d16f08961d7a152d15322aa11dc04f91510496519c2a192910716207443a83ce84db0a94136917d22a645ec0ab809d0ef909b6152826d013e1e143ccd183231645c40ab83910f27088c37c478581ca1e043c1815707220aec42a94048f071dec8b94781a30a13148b74287a30a25b48b7426da2ae45648aa8645050e43dc04e915104960af41368f2b08da0ca2152c2a51b9645ea3bdc24b08a90a9633f809f1b96460c8b88dcb0496088c62481510b3e18dc49b83510716121c1528fbf207a0f9c1fc8c5d28ae317c0d086b88cff372c8ab44cf899e19fc3bd915b22d245fc8c8809f0e6b45d40ab87348ef71dec8b3914f22c2027c8af877f8896088ca788d5710dd1dee3bd917d22a6055c04f877d898245b23bdc77b013e1df40ab84c108961884850477d8efa112c9b9477d932a45ca3bdd159013e1de68a88777880e427233fc4cf0cfe456c8b4918d2322191404f91750926441467290aa8cff133c33f477582ae2e5a33fc67f0eea459c8b286450b3a077c87c809d22be08bc9da87b710ea353c23680f48eeb19fc04f875d8eba092c1118a7f02ae462c07281df1f96440a3aed17322e203940ef90fb03e208b4850467fa29e455c8ac86450b3a077c33f90f6899f133c3ae917f0ee7112c1e48fc28edf0f9c7e1475d8eba454c8b0859f259e45b41258223132a12fc3db8f3110ea25ec1dd846d28520c223aec4cf0eba1d6a3b2c151126d1d763ae876188960f247dc475da5b6167c225875d0ebf092c1118995247e) (ReplayFast.packedGroup 6 0x23f2224c5f5083a0d3436543e18c7e0f8215dc391057510fe3af809e850f1e5c3c887f90fda49cc2c58286877f11fc31742a3a2a6098e8ac863f0b3a0b841e740f781e60072028c01d00470b84072401d804603dc8b2801d22d6038c2f98323213d0076011916901ee4594028801d04c60a8c8b14333aa16427a151d14f22ce11dc0ae864722be088c2ea909e84c7008c00e80f722ca453c1318f2d0a6e427a131c023003a45a407b916500a2459c8a781670d2e16940ae864722be088c208850f0f121e2c87c88411096501432c838b088e0aac19f8367070a0fbc2e040f7804645a40289167229e0074278916b0be60fac3de80f71e5a098c8af8223276a03f487c844703d222041ef83ef0e2a0efc271849d087d098e8b3916922d617cc324909f045a03f422385a5004d08be2d2877081ef459c8b583eb0f1e059c2bd909e80a3008c00e805122ca45a40329163017711dc481903480a3008c02880718a7645aa028c0510039008e00e822f004646548ad85f301ee45d403880bb232101c68ba85bf232a17cc11182a31e6e4ecc22390ab023e213473a828b0e9e01c426582628547055439540f7845e008c8ca85f322b6007407b919102ae1e8207bc5f30546463407b84f30be6055442688e50eae1e3c44682410252087410982ad11be1ada151d0ab045a0a8c79b83c32766111c426811f0f1e1a547308128854719243d240f79e6e4ecc2238940804708bc01180f7066613248c98157054510c68c4863523250fde1d886b887eb245c9cd893e8667008c07b822f003a11bc19983f50be613cc3b9878127650fd68c4839b88e242b2199c46f02aa14cc2f983eb11ca1d5c68e878f252a091412793a902520b640ec822d09e617cc6fd8df7214a0ccc6c8847712760fd41fb84310736112441e446f88de1bac79c85f309e61dce1918f0c8dd70ebc29985f311ca4a5435c453382aa0a8e29990ac804703dc117801d00460a8c3cd85ed908a2134924878f0f7a179c125814102ae4d4c85445e7a2e62d3c85042a381ee0074117802307721dfa02ac64904820154a57823f068e179c1518cdc80a73cd45a78f0c80471bac01183c300a5008e3b987830be6239442583eb0e421e3c2d080532766111c3d8824b028205442f687cb00451ec6850822d0af619640a8945a8f0745dc79c824b078642b43b28c688ee7000c029c0530be61dcc7978f0d049639d23b9c5f302aa0fac3ab878f04961e0a029d1771e72014c85646eb8ee617cc3d886eb23061654406884524a21684140903c8f631dcc23786eb1e6605541f5878f0af6429a3b9c6eb231d03de117915d01ee1dca3d5c38d20651ea68ae80f789e617cc191909c80ef539407b807727951e5623b8de88ee708bc8ae85f3003a455c1dc915104961dca1dcc64902b90a7e1128842845f00741dc822f053e1e548c847a1909a1e3c2bd90aa8f2b055c0ae86470d6a45d23c1c57b21410a7e00e83b9045e0a7c0ae86470f2a1e0c0ab84c10f511e5600e815d0c8e16941dc822f053e1dc43ca81570f4110662d28a3b070e10641c247959e6a1de48b94771a9ea0ec43b88384853f08bc1dc801d02ba1914323918b098a45c2117c3b9003a0a7c02885a1274245d41118a4f1e6e0f0c42193570f3e08ba14fc01d07720a7c3ca47a5909a1e3c0aa82350ead0a7e21685a125b64e843d2829f07864ecc22387ab04961304111815125e24fac388847721fd1eae3d287a9a2de1e9e23890a08d1324dc9e48308853f1a24797899504961edc924829e8d13055426081550f4a45bc23b86c3206e10e41fc87f10d1249cc0de879927511e9623783af0f4a3cbc3b284c08f4b05543d0c533098242823cac0510f2a3ccc1e185a1274245c412582231f963124880879f82a21c423cad3a122e21de611184be877300748ad83b909e21de48ab4793903a347a3bcd15902ba191c3bc44f18c8a05721dcd15b00a2455c9d0915104960ee48aa84772742454497c909c87734e848a883af0e1e49243b2941a80a31684072401d803a01448bf918122a645842f9879309e245f447292950f3e17cc0ab88e5252a1ae41c583b889e34604279917f0be6238c1f588e524e61c8494a87951e6213c43cfc75922f11e560aa87571a3a04a4a0d8241037a08748b68213055a50ac49c479380a245fc8b0801d230217cc8a9917b0f2645f40ab83eb172e1e3c120824b22da2e6c02a4793a2c245ec8bf91810be6369c8b6824b1cea428a3c2c89520711e06223893e840717cc101475988ee511239ac44d0a111b966a4926529a901463be80508d730acc1c344f192f60ace2369444851318dc2cf8155275204fc0d081bd0bae1ae46a4420388ee0a22028c01d00a2465426491688177055c426878f18aa42aa028c01d00a245ac8b280bb22ce17cc8a788e30406457c11182b28407192410140bb80a2459400e84f100a2459400e80bb229d080e3ae8fb8817745ac2f992db0c92457c3ac820322c6165440690351f720f9c05d46618342121e49b92d10bad080e99492a90ab650cc3c24051803a0144120820322ae463c2f987350be60fac1b2c721108a0a7e43a829e84070074243879f0482198410185f323261b948c48797072225ca101c6610482211442692490f1e1ef43c0820306c91e06324875d00821672330c2410f0217cc8c981570cc2)) (q (ReplayFast.packedGroup 6 0x240b181fd01ba0074004816314c604448b9416385964b9474481d1014a067c150817d02c507f65319174823f03748a9915502f6456400e915b02233ac4aa481510d79037606e811122f6455c08f918b062207f213ac27506610c46088801d01ba0c448b8867f22ad0c46321856f0b39047e07986c1231d044608f81110a764602088c11f003a03741bd8111086a0e9c32083110b390e9e07b86808223044400e437b84de037216dc221074d047e00e80dd023e544c8b69153292a0b6c34e9152823f09bc00e94952a2615e408f8681062318bc131c3911492342c1e888c8823f09bc13140dd803a05ec06e917b22ae462c08f82538a76463a08fc11f03f9057e323826b06224ada08fc11f0cfe45c208fc5fb259e0b2c1338e891f7e08740e883e704a602940af817d1e6503760bd83cf01ba45fc8c8811f230e0e448ca85f30b2a1fe461b9040823f00748ca85f322b6047c8ba8169874e0884855411f803a177c324837a81bb0f3c0bd801d0bea03748c0917d0be616543fc811f22f2179c87e863322da088c81c80fd07f222542238690823f17cc472926b02d245b49da90fd09424ca41f988ff0d2e088c2718563023d05a633c85df08da09046a840dd82f60f3c06e871d0be6464c8c48fc502d2410a06ec0dd003a05ec1e785f50d0e1c742f9917703a25524758815109d6088c31281290c5a197a343d17323261e7434385d922051a1e2f9932916460fcc1c584151f81037600e817b079e17d432486330d0e1d6c223859d0d261a542f9875d01b91a4e8c985f30d251a568838ab323111a4e3ae8fc08d0f192400e83cf0c6b177c1bdc59d04ce096c0e8954902be0dea2fad15322b245742f985950ff218d42f9884510ea21040e1d5491d6205440e143cf803a0f3c8ad85f522ea1914350859c879f05ec00e85f5079e45b433f9152879f17d4322859d019a0f3c317868107221a1c1118ccf0df11a1e81b83f91b120f9c0204681a2de19fe1118665aa9214162828eb0879f0f3c8ac40cd8bea074406646358eee4562317c6a122e517d6165898b25ca10de0e8814b05630ac40cf40cd8c8a167421b8499151e124ca308511155a2ffc1da834d04f61b6c06645e789061e122f2c53b2329175611185d887ef088c1d3c8e311ca49cc9358a5286b7090442142db8442428a038c07100390a1e3a287ba83cb0744aa483a70c4905ee00e8071003a002696d863702f60744361864f17fe00240cf40cd96061b42038d2db00a31d24758401d80a201c400e863f02ba0334028876122c10336028801d0c7e45940ae8051019a00748b081e501c909661c886a72069079617090351f7205a48b140cd80a2459c00e80cd0ec219fa066c25922c101460f280cd00a2007414385d505b60fdc1ad81570bca17cc8bb8b5918aa42b22f2c3f702ae238c939894d0b2a2034422925122de132e2d28281206d0fde8c985f309e60c8c85442db83ca175414380cd00a2007416d85e507ee17cc0ae91770b321dc45ac85e687ef0b6c42288e524924a5426583f729ea45dc2558bcd220d132e0ab84cb09be3c3447192730821179e2088f388bcb07942ea87a885b745648c99173044617cc471870511ca1cb412082db252a440c1fb8915041a3cd404c838b148d175602885010039162e92492510dde050409f8241037a19f45e3862a8a6745641adc35b22a9014e47192730f4a014a254c241013d0efe24f83bf093907960668051003a0a1c2549157231645c40ab8501231e17cc0f245018c7e0572265c8e324e6179a254c01d052e014224ec49f0c825324220845d08de50d223fc49f0a8253f41a694c888df153c55c43bf8c861b2476e438f813e262c1208752850f0074028864302b903361438051003a033412c838f0a760efc1118a4f1e720f0c34389368893068448843bf885a45dc34585f3064642821c7c287003a014412c87a8867b0fe481942bba88a42b2143c051003a096414380cd0dda463c8b885f311c62394939926b08d2440485385a10af619940a88f3305470f0c38842978c820572066c01d019a0142143c6ed22ad09662d092de839f0fcc2af405180a2073c2168259008e46042f98323214509663be81cf80a200740e7915322f6460432085f304b245f40ab828722da2e5c120824921fa39ac25184450d021a4a143c1cf003a01448a9825922fa055c8c085f3109a2e5c3c78241173622fa12cc26f22f50796471927318aa429a0e7c051003a073c0f284c9231d0796028801d0c82167407b843504b20a1c2f981e4850f45dc8c482bb2325096612c85f3050d09668c4919304b20efa143c64103c9073e0e7826f231e460c2f9850084df190496d41cf8b3e073c947864122e2455c8c785f304462394471926b24e611a419e9101105e3cca07bc49f0c8212a4a644051803a014413780f701e645f40ab82870d6a45b2137c77d00a10996255820d0bca19ec132838e81ef1df48a94051803a03dc028917b22ae462c15181fda3060e44353903c8287050c137829703f90a8e8c581570c7e16741519171199a088c8808a7f04821792151d18b050f027c16582410e0e4bfa028c0f7003a0a8c028917d087e45b427490a280a3007407b82a300a218fc07286ef0ad611b424784a307c20fcc224840d037a11bc21f828688df46148818d430482027c16d4287850e) (q (ReplayFast.packedGroup 6 0x506c12082811736085a1bdc5b523090d6e2da918884bb097410b434b8b66456a14fc5b30b6a461a14ec5b522f107be2da915483c316d48c1405580a6007402a827b025a16cc2db80bb22d104b62db916480ab04b400e816900a601540f0829d053e0d6c1bd85b302ae0d2c23b81ef04961e4c34d437b82ae211426f81ef0b6642aa1adc05302d2007402a812d03c20a7414f81570b6613048c6429fa2e216cc3d39174853b04b400e816900a601540f0815705020b342d984c1230d0a062da916e83c3165c8ab91510b6616dc2da915b229e45541f2847703de2074a2984470dad04b602a8169003a456414f91730b66464412581452151029e3cc812680ab0b3402a8053003a16dc8b29163206a16cc188916880ab0b340298169003a029c21f918b230a16cc8c884770596027c120903f087201543fb40a7859a014c0b4801d22ae45648aa85b3013e456c120847720660fe445b40558b364a54441405380a616cc00e4053803a0784029871d0be616dc8b5405383c217940f082590502014c0ab80550be6029a02ac169050217b4029c28104b207840b4801d0b360b340ab8053232a42ac2f9812d0af5014e14e85f307d6014c39080551bad0a7672b8e5b231205ec8564281859a45540f0915d0be6096400e8597053a454c423859510121fe41409032853b17cc14e42cd8b6a007212cc1e102d214ec8c941e182d200740f082cd067a09642d985b722c245a414b909f22be08842cd8597004e111c21042598b6e096413d433d803a16cc166801d02d2078419e85b502ae0d6c260834a86b7166c7228e4122ea45bc0bd90a0869713a4855433d9316087404e82410bba078217bc21d04821772166c01d02d20a7c00e816903c216cc8549191052e057c8b9429f8b6e459a0f0c29f0b66456414b91510b36456c125909d03c2505c211429f8b6e453a14ec33d0a290a5e2cd82cb13162c5415082f10c3e1b3213dc5b70b6a458a0bdc22d02ae1884a0b82f682d316ac00e415f84960516110884280e3383c59b401d803a057c0b4827b00e205ec0a381d1028a19fc81b917721f645bc8b885f30d1615a20bdc07104f605ec0b4853322ad01c60bd816902be01c400e858f03a255247588273045e0b541a081f505230b340cf427b80e20a5c0b441ab84460d620b4c1690356057c00e827b053e0dea13dc16902f6057c0388327003905a60bd81ab02be0074148829d069609ec8ca85f302d109ee0ff81d12a923ac45ff8151048209ec381831b0cea0fcc85290a9191e42221a5d15d22b643dc2f9824d086d05260ca8148853b00740af81ab02f60a4414e829f87ee17cc7588241053e42b216ec1d103ae2d4ca3581e305ba538214ec1ff22ba456c8aa9159206617cc1fc85950d2e02ac3fc823b213a3cac44a8e75044a0d2a148c17b035607fc038801d03ba0c5213bcccf092d07762a080c5272a0a720d5c15f00e210d40d5917722de17cc422884724a2202426541ab886a05ec0af8071003a0ee413b81ab0522461a0d5c27706f610c40d585f3220e462482191931d62120c1fc8697048235320d5c845108e49444048eb104ce06ac2cc835b050243fc0ee918288631c742f98f39231e464c0b3843084ef184c135814f029a09dc1b4851b032a006c3844437a2b6455487b91590906354221ac17b02be10d48a886c122ed10d600e807102be0ee4193c3271d610ee61dc8070879f14ec8bb4291a0824654882829123190e9e1358eb086f745748ad915520660e348ab43318906240a0afc0710a02057a15dc39d0d4d057e0af82bb00e2007433f833086b740f42f1903a86b30d6c758434f8ff22034140434b88da1582198c4f1056645bc8ba87a722e1057e0388501003a01c4032815f05660c560e885a50ee214420afc2bb003a19fc00e815f01ba01c403282bb22e20cc40e885a506290cc629b90a0857701c42808071003a456c198834f22aa0aec1ac8eb1206609041a5435986aa455c67580e4869f0d5467581d10ee20c565a981b10c76078c0cf86f1062a18221a5c3f90a850cc6038915b0b4203948ab903300ca4554188c47712050aee8a882b38c8e05720eec593069d073e34b81670b9d0376322849280e3007406e842d00e2073c0ee804723020acc8bc85db21fa11e43629038856707248c041dd839e01c406e801d056645e42ed90fd08f20772159c63f22a60d642b786a122d902060008080852311e436241cf8efa03720e4c5f3039101c606e8071039e45fc23b81dd920640e20e7c1cf03ba465427985f30d1e23fa0eec477120607742f9904283bb11dc2ca8a3f1046113415d41cf803a073c7e1800907ce07748c841cf88ee240c004897f207d047e16592e5086e3a2207ec2c30b2101c606e811f00e245e407e918929f624fa07ec01d0d02461c0af829121fd01c606e801d00e245fc07e81112301072647f87291bd104462f980d681fb03f433f916c81fb057c323834b059643f410c8267043a4d5c3b4815109c602940e4854881af157c2ca83f310460acca04407181ba044400e807101ae3ac427581cf0ce9035e8bb8eb12a9209040a8831080e301c406e8111003a035c8ca84f30ede3b9206bc5472326112c07e81d11f8a035c1f38611220d03f607e822d21590c4638190ac80e3044403841fd87ce23d20b1c55f0e525112088c01d01ba) (ReplayFast.packedGroup 6 0xc7491742a98e1e49240ff824b2836210c0ab8898846f128c73582370cf5043e00282a9069e08041fc864529fe23a4387871b12061a9c407876b0f1a11b425d838b088a138c1eb810f07be103c1b68a3b249247ec86683811fca3a840ab8dd711fa4a748fe83e9024e0c0c12281bf05a611ca1b6c39107ce3faa1a7c1b1000909c61fc827085ef120c12885348553001410f82a905ee0c7438d878d0e1e4924322834f02ae05041b685b908fe04521b6c57b000d0d3e869912b069e3fac21085f6869f0454907834b08da03d4964431d8b6a037217bc0050c8a04e44c582cb013e0a640efc1df05ee0c7419c880103190bde17088ca831b063466e41df83be315a154c21f000a06c49018157054706a49ab41b19316027c165870f249206c208ad4c9093e357c08a844084d3315c54780f509320ed210fc00504031914a5640c787f23b8a037c5b9158100a62da8ac0800b00a4063800505ee419c474870f24d6265483f85b30b16055c276907c800b01bc01483710e1e240c924846d09da16cc377867d0cf6090492281bd081a18ac20e80050806153446a40bd869e1652037c2f70052031c100806f246a482c27490ec80df23a493589950052031c17b870f24920804353838b120611b447487550e9a0ee49048dd7072209048fc80950b4a0db486880bd0132111c03742018d4e0e2c38783f9295a16642d58371126e0c2431b82a90d46507c26693d683b309a411e40c780520a8c1e980c70c7e53fc412870f0b66162c0ae815719f241ca063c8e90ed60ff438d87970f1a53fc41284f50f2a420c6f78157087e375c47e9357024e41ac121824703b2087c100890b11421f5c063847528810f4e27694ff104a13d43ca83d320d6397c223822319f2293c83a93b31e110f4e2cf94c6854700a438d80010e1e1eec3fd880f05ee0a8c48183f908721a9c27a822b08da0e2c1eb83df07a6111c1ab841306ce0e0433e824127210e061c091fa88271e34209836712da488a209ca3b23f90d9e2d283668703055c1cd42a380520bdc000880f0ff61c6c3dd83f908721a9c27a822b07160f5c1ef83d3088e0d5c27682a286b716841b342a38e1e167c1b391fd04464e442d5863726ae04eca0f422b89ea25d2054c5b502b900be0ab93f6805300bc01480a906b6066c0f585a50e361e343cb822b0b6a1dc4151941b246a10447b942a3827205541c0422b90aa482c90485b502ae50141c5841883d7066c060c5af0c6e01da054c5a50152480438d87bb03d611a49ab8a4f227605440ab8f69054648a2054c5a50c8e531c0609228805f00a401785a511d24a54054819b0952315c47492950e361eec72f84472762131c7cb8995044640245a08ef68153131c7cd402f80521694054802f033613d41ad84a90b6a1dc458e822b082641ac3528f0888271c6c6f4885508da50141c582aa845741a42609082805f02a427a802f20ca088c0f99018805f02a40178227887e41e2017c02f005102a601485a50e361eec054819b06b612a41138e5f088e4ec44ca822326ae293c0ab8f76844f23a494a84a90ed60ff438d88550f2e131c72f90d302ae23f49ab81c1037e089c11586510b9e172c20987012a3112a672f84471d050d6e2d28c56815323a494a80a905ee131c867822306b64d5a17bc71b0f2e191c165809f043206c6120821d248a24440de8798815323a494a871b0f76169457a802f1cbe111c9d984c7219e26541118a4f1ed900be2d294c6805302a40149215005e47e411193571086055c125921d09da487a017c647054a030490e4029815200a47f8802f0e361eec62b8d4b1fca26547fb4029815200a483784f5036241cc0ab84db202d06c61529063044607cc80b4029815206c417b88e9252a00a426390cd21ba11460ab86b48053000440784f50e1e1c6447492950ed6167c57a8e5f114211b4014802b0e6e1da486f402992f616bc519838901f20fcc073802907ad0bde4749295054a131c21f90dc836323a494a937e82a751d4398947a81830b2c04f82f7043102fe11681f28153030438d870b0f1a498c2b780a9017e3e747f4822109d23154488900301df054433040bf87ce23241c58001101e02fc2c983d6817f2cd438787190e361eec80d90d101aa3b049c893570e3a02fc09d83d5008902a606081ff0152022416580c30a910386254803281870b2c0d881cb033d03062b180c109ea15a2060c4f521c502a62ef88e9252a02a40608cf91f110306385874b09c61cec15680e1043a224494040a98c8e1aa4054802f259102a6474876b0e161d2c271873701921cec06182ad01de038410e8a4f12224d5c940806d034a054c22880c10151177e000880f09c615bc7ce83e711920f5c1c5859387e6501a2b7c8e9252a33e22b1c8e9252a158ca758569966a3fea2b1ccf921c5158612489b28a872c2c85b453780920e740b08533a8e21c2a280cb0b21a113c61258542854b16bc15244cb89c615c224ac337020d10de12481448127039c0494435827201341cd90f08863514c9c793f48843111c3c343f7888e4eca1f2c8c7282223821dcd20b22520944631439b8b66162a1bdc495015a040a1adc15721c90d2e12889b283df00740b4805300aa0d6c0f791570f560d2a1adc1ef231e16cc1cd919483df07bc1ad85f306f6055c4719273053e2114924859b172e))))) (q (q (q (ReplayFast.packedGroup 6 0x53da1e9d16b1f720f1e2f981fc866b16fc2028334877f16a430243b98a26116a16fc1ff05bd00262d8800883cb16c40f241438c86050a186c1ff0619013e2cf804e86af02242a4434f845a33a219dc575067503ce2d880f2862b11742e2426f8c8212f212cc5ad04dd07b620d848883bb17cc0f64005824600120bdc17b066a0d3c12c85bd03ba16f42bc831484b30cd40bd91f323a623a4935919f1d820ad412c434f8b6a0cd41a784a109260e241c3864107e60e2c1ab8381875a16d41c3954905ba006c0814357a3e647742f984151fbd0d3e19a817b06ae0ee4236849f1d620ef412c824107e60e041a743bd8b6a3ac42758674877303d4a6b83b92422452c8e485d524750ee6a0483f307010e6e120838f856a342466d43818be6163412c43578b6a0cd40bd91d3233e4484474926b276a03dc8f84335866a0d5c03bc4630b5e01da1abc3af0b4218f49ce84990bdd0cd61c084a10b5e0e241f9817b066a0e3c8eb91cd0be623fc1ab850a871f0e0425085af07120fcc19a825900ae47841c791a287030cd42d7838120ae09bc0bd833520aa4114111902520be09349da92b914fe1eec0d081510fda121a1c0c17b066a16bc1c091d7224a468c474926b276a03dc8fa4381866a0e0412c82b510ee442488d838f844603ba0a2c24d02890e062f9817b066a473412c84f90002203ca8e8fd686af111c46383df2a4d0cd62d781d11d6215e427594d484e30ad443b417b8c920d5c1bf825902f647742da8493093a1674138833482f747cc2f9864902f63f7a1bfc6490b7a15e431a437b8c9252b21abc5af1b4d0d3e8a589b321090cee29385eb00c50cd6890905d10ee47ca16fc22110c10b4e2da93ee813f001404f91c505a609968d4830d0071027e00282d32352027c6a585bf04ca44443dc82ad096d0b4e002809f18ae3f3c69a83e70a85027e002809f236646ec82683f91b120aa61f38fce813f001404f91a92376001473886a90552471482683f9049623a401c8d0b0e36240c93588790f2e11f493c941b02b6171c057c0af0cd10aa61aa80051a6a352a04fc355000a34d400291bb0a4247141549111000a027c82682410d4e0e2c1ce80330f3e3d0a154c0050906240c826428381360032121c3e129ad089e480939b0e29087e486939b1cbd083e27a8054838f4a140e342019a9647f20efc7cb06a103be00087ef122203bc9ab417b8002203c1f3951d2842231a094c47708f244da08ac4f50d31011623c8902802b06f44b29244800f0fe428480010d4e240c4078357085d001602a8007000a00541a7821f0e361c3c3dd80450736055c816846920d10016003834f000a005410f8645046e296408a8129210613a483541298e161d2c68080391bbe05ec8344115a02a00e480f40b98c8a16941b18443004e11742b6404d852e057200ac007000a00540268003017204541c7871b0f2e012c094414182aa15ea094d00f202a2f3480e41158c8a493425084ff0882040c0658d85066e4f7a05cc405009b4064025c155165d00560038005002a3c1477d804d1e06101458e8f0719ca3bf419d804b1e11013621f84051e0d011602281410e361eec2344045a04e40b4262902e802b001c00286450272011405c804d0252045406283b104fa050411d8a590bee117c22e80df0d3e0feca2e81df040203245488a8d153e2a7412582430029077e80e8ccd201d04a6832901920f2055c672902b009608dc83d404d8b4213ea022c007000a191405c804520de405c8318115044241d41258fcb248640a43da837f24e649f483940458172001c00286450252077c08a8a59008a01347e5814084033e2c6728f7e83bf419480c84e920f105068359069204e055c1964129800e00142029019166a3e1a05cc007000a04e410f8227013e262c14c82cb0c8a077a026d00f205a0cd481740458c8a493425084ff06f62a2a003c21f01720014322813900021c3c38d87fb24921e34003820107f20aa444a8c3708da11042238045009a10d40a08129073a090433e892684031a94154870f249208045e684e91e2a3c2c19d8f1a840319147b58f770363127c070c6c90881001e3879249043e02e4002800707f203840aa8ac3149e050410e82411cfe2262070c001101e0fe432287fb112a11b422284e307ae0f7c61b838b06e206c47af8a3b0779001e3879249043e0014100815501c2083c9e78241050638d432285b509261c3c92493cf168208b4003428383522d02107c71b0f1a15ec86940e182aa0382100c70f2492087c05c80050c8a08047ad8f5f0b6a055c072849302823c8412882e11ec1080610f80b9000a529421f8f6b18ae174410785b5077e0802107cf2502723ddc128820f04e30ab416f42018c8a127c253842b0881043e37785b30506103205cc10f000a0804169890308da0aa41b68270808b1c6c3c6870f0e3223a4935874d044231540398843040e02e409d804486db19142b542718e1e4924138838121e210dc8a442718c8a0b4c481846d088a13fc27e8441088e23a43a681030f7e15b41b6827109d20d8c86f436da1e20f1c80442d38e1e492432282a905a60db408a83b9179a13a48494115822a127c2dc94f4877323a4935846922790db6387924906da0e065e684e921310db691791490b6a1584181c46d09690b4e154823705a613a418e90e685a7) (ReplayFast.packedGroup 6 0x19140d8406b804600dc2da80dd000a01ac8859115005a00e2035c023006e001419e806b08da15841a591ac80fb101401b406b8b6a19da01bc26f006e16d4373807d0c92008c035807f20a2414c811904f0be609441818d5080ff01f4011806b00fe421c84185f302ae268c426407f806e16d4324815d00fa008c03580370b6a1b9c03f902920ee41cc12880a98be61dd203fc07d004601ac01b85b50dce192403f90310be61d747bf407f84a200041f5871b210a1e5c6eb407d806e01f432480a880fb01f403f853b239501fe03e80370b6a1b9c011807f0a76445a03ec0370b6a1b9c0358023018a01f48a4914d02ae147203ec64900a601f4120821704360874156935710ee055c91d40c5806e16d4373806b0c92008c964807f018a17cc8a5913902ae1a5c06c94a51e5212d454781e70932524c7da87ed076a0bb41f3850d1a8a0d745a18d33073e0e8414940c58b2a203442288410b6a1b9c02980c5226a44e40ab940525d6336a062c64909c21d740ab8fb080ff094403ec5b50c92014c18189b280d70dec01bc5b501ee00dc035802300fe12841d680b100fa46bc1ac91a480fb0314591838b02ae01f42f992130df208b4430407d96460e2c471807d107250148fe40c5a4220d648fd407f80fe14ec8d7407f80fe055c38e85f3225e0cb4909407f8a764842035c037004601ac25083ad01622c8c1c5807f0e3a17cc8dc8fd507ce232203fc2230e3a17cc03f84e90bba092c87a407f807248ea035c02300d6073438e85f3210a3334829406b80d61c742f9914d222e13148a5406b84923f2c3dc871b0e1e0b4443d875100fe1c7473e925f0be60a340ed81c1044647248e586971a9e19a4240806a806f096401b8077a65228cc250859f0c6e155c29585d72a4e181c17a89490d6500de011863700ee03140bd910b225e17cc12d8f21077600dc344425b909a1c843c78288839b40bc81190310496088c2f9870482f70314011817b049607342f99117044612fc624873d1e5107361b2884c81db0544076924482f718dc03b9115125e03bc89b40c5818a008c38e85f324261c6c3cb887b04a24e941369418818b008c38d8797049239f49228151037a24dc1a894d51a920edc3518401066e1bda058c4a1018a150408180b1092a02da0bbce75201d00de2bf8577091a1392011c17b004619242de848b04b6099c33c848d0dce15e40bb8353259e0c541bf803706820b0473786dd06ae13f4134831c806f19242de848b04b6099c33c848d047a08fc55d863b039a14f41ff855702960cec6a2803686ff4d04374435382f60dfc011431daa0a0c7214ac23d039a16420bdc26f004605ec2da818a82f7008c0bd85b50dcd05ee13785b5004619240bd82950e3905ee01186492892008ca52864902ee05ec000859d06a60fac830435380a6192438e80410be60f9c8fa9125118e03a434b84471dba018c24c94930a0e35145a1431d8bd23b1c2468556819b0f9c24d402380460c7406682e129290336011831d019a16f4138431581ca0cfc07a831506a50e0e12689b2819b0c7401185bd02ee033218ec0230b7a03dc18e43598be601f21a7c50529e50c7601180a106390cd61f3947a8143169c0da81d101423ac218ec02302f60c7438d887b10aa16f438e85f30386484a18ec71d0be60d6411182252179038632080e0807b16e47154023807a008c32085b928910c1e2da9448807b00f401185b504e31914a24403d866a00f4011407d8b2a1fb4591932907160fcc1af86d911fd00f60bb803d0b6a169c00083eb23c21dc4392403d8e3600f42da887b10aa0f4c2d380010fde0fac0da8fe307ce0d741c5813316460544892824d092d00f60bb853b23e5008e138803d0b72008a01ec07d04e2191401e80a9233100f60bb827100fa0c74322803d0152473201ec34f23be088c5a08f5507624d5c0a885b5280e00f42a0830708790d3e322871b0f7621bc1118ec127224ed432b82ad0daa1b341a7824111b24aa21a7c0a9223501f6138807d232e4684322871b0f7616d42499109049a4d4c857407d870601f4385834f217d01f61c1827102ee0fa423684a10e361c2c3dd834f00fa4e421f4c6450e1611042238e0a870709c40bb831da33e474c8f881770446176418e9120852b17cc0ae91e084e309bc0bd8271052a47d48d091d50706088c8ef8b41018a3d521c1c5f30706468214ac27102f60a5438e85f3234647848eb80c51eae0f761118b40852b05ec13881770e3a12842f991a323ae16d415583ad2a56088c34b8b411eae0a541da8fe30a5608ec1f38c808707165440687ed09420fa42cd924d0882138c22383dd28960fcc1c143e989420e1c994838b07e60d7c36c83dc84e30fa413883d287d314ec892427184e20cd21e9c53b23e90cd629d91d684e3093429d8455234505de19a8177066a168c2d780e507a609c436f833484e309c403291cc87a709c419a85a30b5e35748eb85f303fa3f5a138c33502ee0cd42d185af01ca09c41e98001101e16bc1f48b2326520ebc1f9916119b647821f4c06522350f4e138833500021fbc40785af036a0f4c1f491251fc62c8c1f392fa87d307741ef85d684e30fa403291e120ae09c48b043e984b223a49358001101e1c3c19a85af07a60fa48308f8307fb0f9c0ee43e987d209c48fa43e9849a502c68d83e1855a)) (q (ReplayFast.packedGroup 6 0x33c40d883b1fda4df47f5406b803e013c01b85b5158201ac2f98e2b23fd01ae01b91fd003e013c0c391fb09ea008c40b821d00ce5202027c037004647e40118fe907ce008c2804037809e1c5c00f8037009e01ac2dc8e2b09ea01bc2f98ff9102e08740f990e080df007c01b804f00de01ae03584f503623fdc40b821d03e6437a035c4f5030e008c8ee91df102e087410d404f803e008c01b804f0b72357c25283b50b0238ac40b821d00d60314840406b8046205c10e85b91c56061c035871d0be6045c124914726c2062c106406b804647bc07182b5010e1eec3b6880d26ee336c9a2911e809f007c011804f006e205c0c3808b00d6092c80283e7161643b2035c21d00463f741f3802300d621bc3f682af06c1022e40b821d0b4e490c3db884110ea08142da802323d647b40f3815880d7061c01191eb23da5034862404f806e007c01191db004641c40d8921f0b7238ac05a92210be6072201bc01f0b4e05d200fc023009e022c00f8517006e01ac014c02900022094a7590d680d7008c8e884c9241900de027801f011615bc011920d0be603347f4401f8116013c00f856f004607b40d9919d209a471c9d78037222201ac06c91c483db1b04011900707ce2c2c877401f809e022c38b8023003e03c629d9080803f008c0d581b3238e0ad400f82750ae1007e01191c7238a03c400f91108117008c02780b5011607b412d91ff005317cc014425b83da096c8dc91990be609b48db85b90fc64fba136c2b50be649e43de82d284b707b412d806f0be64784136922512f60eeca568671061109b627490e084b707b412d85f3244e47841258de9006611b40ab897b2449096e01481ed8046488483891f923b617cc035921f039300dc89980d98ca6371a01bc249006d022e011804f016a096c04580d9039247fa06cc5bd03da41dc75885f3056a090406c93ee83db09d42de800127de17cc89c8eb103a203a412082730b2232b40db866c8117013c12d85bd011609bc8ff408b8b7a008c05a801f04ee09b483a8d9520ed007e2de873f1d6207440f684eb0c4a51741c0808b003d07b61de81ed070109de89c826f8be62b02136c0e9056e489c557803684b7008c0e6c53b244103c61268036809f073412d8d4b1abe1bbc27a80f1009d03f616480fc84b7073431f85b925b607346af802304b6470c04f919d04ea352c25284b7076a0ab436d84cb11a9096e0e68d5f004600146a584a50dde12dc1da82ad0db62354271825b20b6237488f84ab009d096e2dc8b0301fb074407e41db87ce00920e6c1cd0776076c5198688839b076c0e6856f04b6469400285b504a2473212dc5b504b646dc8da82512332101c859425b89ea008c002825b23ba477c111821b855e52020e6c1db004607348e1809f233a16f456981d7052a008c04f821b233909a615488f2839b076c0e680050046096c7ee8b352189096e2da825195a6075c14a821b83a20b0c37d41f791820d820e6c023039a46cc0d591f883b7008c0ed897b0b5e0eec2be84d10611076e0ed856f03b616d401181f72352482490580050002474442b887d038507de01181f722220014111834f223d07de01181f7238a41348e1824d01d2027c29a919d08da17a41c582a9119107de2da8023000a175433f91ec83b7008c0ed91f9234a449c8fe91fb20c6001423d80e9239a2abc29a41db83ee086c88681ab03b5086e10d91b7236a412423d8538843716d400282230436143c33f91de843719948ee41f78b6a008c8d9921f243a44cc0e693b5049a1edc420887504ed079e0a8849683b7446c002910c839b476c00291b2838f449447790ca80f3352403c8c9a80fb089403e41c187ce4a4ca8e417787ce0ea207acddb24f103663de8208818b0ad4636407f83221b8c76e407d844642ba035c5f300d501de40681dc80d70ad4936403781d20ad427c8cac804716d401b80f50b6a00dc01186412891008e2da8037004604e42d380e5018a008c035807d0b6a00dc2d380e500fe128415594fd00ee0eb40c5407fa04e40bc818824b0be605da03ec03700fa16d407a407d838200dc03f802300d600dc03e80d920d507060358023006e1c742f9807d20d901fe32286fd00fd06c612581178b4e081207bc135117204da035c06b0c8a0c1c01b406b8b6a00dc03580f58c925122058c11706bd01ae13780f50b6a01ac01b802301ee1284a7e8b2300ee0eb4058818b820613740ac801b079903de09c912f01ee031489340f78be6211c40490fb03ba0f9c7d440f58b6a01ac011803701ee169c38e85f301ea12841d680b101ba489a0bdc039283608742ae40f78b6a1c742f980f516460e2c46483e70b4e0814125900c81eb17cc2d3914d01bb092c102406b84de008c01b806b00fa04e406291fd01b3259406c40c5836a169c2da85c90ee201940fb853080fb169c03e406b84de00dc0358023018a0004407871b01ba484c1fe8fec81bb1e5c06cc713283103161e7806b804600dc035856108da03d403ecfcb043a139a035c023006e16d42d38fcb043a1c6c3cb806b232a0f1c7e1406b9a06506201bc0370b6a008c0358139080a01fc0c5406b806e16d406e8023000a01ac81180e5208e01f4170905080fb00146ea8dd124be00e473e87b903b60bf4168828d038d01ae01b85b5004604e403e807f031601f401b806b00ff) (q (ReplayFast.packedGroup 6 0x4540d891a723ee01547f38b35219d07060db8104836300d408a81b105b648020d8c035022a469c7f3916f017e433a08ac035022a06c483181c1001241a20e0c01f1e06411c0b3802320ce112ca5a81e520d506c6004801f004606c48fc829124123d740758fe88363007c0f2808b003e16f49ca81d10a2206c42de85e904ee22ca0d8c46d1d25045600f81b08077136401d404188f60e0a01ac1ab03820b4c8d890b50b6e07448aa811523760aac0208f4101fa3ac47e6819f048203241f381a1006a1ce4935935280831f8c3f78573066a010208ad155022a42d2169c1c105a646ec16dc64505ab16dc0ae42d3838242d40d4854522a907060e0802305220a4c168c8c31cbd02fe27a80be83cb18fc37781d129e607943a342cd80462c243278aed05fe517a160c08123550ade0ae86250ace189a155c5b701c90aa605a91f8853f1364093429d87ce236a01dc127007604aa14ad4d127dd0a4e2db801c852302d48d4428d87de0d9a096c12d003904861ce8120851316042c38464823f16f408f42878002222a08ac11523610a060d4803884ef13740484273813623c425984b884df1a5c54f426d92064cd447f425b8aee154c2ad80f884a70e2c22381e8845f1fec40787ef0ac9086e2d88dca80c7018ca3b8190841713d43ca40db8946036a0fdc5a5292907e602488490e1d07de27b864c830311740c041ed904a10c20f3c9912175070e1ce81c283c303a417b41c387820dda06cc39d1211013e06c8065009d05860008825101e0ebc9ce93ab08da0fcc0e1404f82c2001438e85f3009e48ec27490f4809f17cc3bc800503fe013c2628f7882c7521c279844727ca0f6a0b0c0d900ca058c0f0816107ba47c20b0c5bd01b207fc027802302c20c9a0f0c16301b207fc0278f550b7a07842f981611ef507860b181ff009e3d542de82db1e35058e06c806503ce07840b180b503da08845a091f30be605be27985b502dd07d62f9906083db00040f381e107d6432a0f3c1e101b2008c19341e183c202d4110844f0e36210c212886f08c107860f080d900ca088c0b18b41218d078606c80650b7a03640ff804f02c1070e21983d9088e0f7c1ad416381b207fc02780230386058c2f98f5700ca0c9a0b1c1c3016a07fc02781630442137c3828151048207e47ab81c989e60c8a0b1c0b503fe013c2ca88231e22058c78e41c381b2070c06c80b503fe013c1b881c903c203047a941e1889e0884a4084f500d50726110834e838707fc0278f1103fe070602781b18b7a01940b0c5a50b3a0744a798b5303ea078c363819e81b303b406c800502c2489c2f981ff009e3d940aa84df21bd058606c877901b207fc02780050a763d9a06cc16101b105be35f88fe82c3088c1d9859f089205d20a9c24d11ed036606c80ed8efa02d206cc0d903560f748ee40d983fe013c0d580b51e9a1cd478840cd82ce0e8c98b947b002217340b792b30ec502d6076802301b203340a991c5016a198c8888249061a210a05ac02301b2054c8e281ff009e3d0c07691c3005205848e393af0b2a2e5c40682492222371c1f98cdb0169054e01181ff009e03647a180ed019a019412591c3005205849d78b9681db0334032802301b246740ff804f01da008c8ce81d129e63ac416a81fb04e60d040a940ed8046036438d887b10aa16f48e281c32385033601180d901ba008c06c80cd03161c6c3cb887b09da008c06c91c5049603b4a0d418b805203769d7871c81b30374352813903fe013c01186c101b105d631b86af0bad037606e806501990376011817501ba00140c3c53b246d05d606e800500461c7427485f321dd054e0fa840d0521037606e815300460f748f5415383fe013c2de81d129e63ac45a9824103ea067c1568287041103ae1f3815281bb07fc027802303563d42066c1ff019903667a880051ee90336011801f019a0dc403580d9233a3d447ee905b07ce008c3f18153119e1c7446487ef23d606842f9838b0b5e47bc1c3830909da4e6424340d98046007c0d58f431f9e0f9c01187e3101e1fbc0ee947b238e00248e140cd8046476c8d985bd0cfd007e06c80cd0b521dc4027801f06e20a0206cc01f009e033406c916d030e048c027801f06e245cc7dd83e7122e45dc1408cf125be205c8ba821d089607da06cc02322e1022e140801c80df01bc027801f22be05d40918cf0809f013c066808b003e16a43b8837101ba0a7a066c01f059902d6011837103c20072045c04f003e01bc2d4877106e209ea037c371003e01ae13d801c809f013c035801f00de021e38e85090be6147a037c023003e094a027c06b010e01bc00f877d00460dc40f0804f25be0c7c102408780de001400f81ee80d701bc00f8371010e048c6758159040a0904124824b21fa45fc035820c810f0a7400e406f819a022c03780870b72008c00f916525be45ac05a8fb8810f022c066801f22d23ee41f380d9010e459a06cc18702d1021e011916506e2245c8b5827b00aa008c8b28817043a03ac04340cd8116007c8b040c5889a24fa05ac5f3013f13cc1f381c127d2082a045c5bd003e01bc0ba801c810f21bca78406f803e013a035c01b1229013e2cb85a7003900de10e85c8803f007c2da822e8053027c00291c2803f007c01b804f09ea01ac40b85b500de38ac014406f843a061c27a844b19f2) (ReplayFast.packedGroup 6 0x250c7e440f3806a002403b9047010a23b440480f3235e02dc8a840f385b64692042c00900ee46a401a800900ee411c14983f909ea4abc8d685db018e442a03bc08501e6002403b803503a23e0414983e702960c04827839106ba1fa440481dd02fe414a0a5c0f3001201dc1f3803511b63bfa042c00900ee021482640f3801201dc8248085209a01dc00482db0e3607b48294085801201dc01a8293121613d48118795149501de1498085006a00240bc864101e601dc3f1880f0296041412c80b7239105e60bc81d101e61b947584179852603cc03b803500121c6c3f187bb101e052c0f28fd5074a47220a5c0b72371021601a800901e6052c8e383f90109052e0a587170525052e00480f300ee00d48d980fd8aa246e2079c0f3043601dc0798035001203f432287e30ff6203c3f7810507f215940bf8f44820b1fbc3fd858281fb00d4004817f01f903ce0798035001201dc08291b30fc61fec2cf863707f216dc3538b37071653147a140f381e6001c01a40f3806a002403b810500021fec21c80f3236d04160a58077006a002414987e3104a04142db91b31a0a0944886414b806a01dc00480fd020b001c04091c281fb46d415d8f3e80ef01dc20b822e80ef00240e8807701fa16dc0a58eb102a21694a6b82b70c5a07f48e491cb285a1c6c42a4077801203f40d580351d6253cc14981b3048205e403b85db07f20e3c8e392af239501de0d985a51d6209040e88275020a06dc0cf82ad05d632b4104860f01d21eec1ef8077222d09d60e885b71d6209040d98b09063619d41f9838f238e031c88b40fd845e00d42db85a501ca352c1b1837103a203f475882511612067c18d864f0cea17f4201866b110108be117827505aa16940d594d70b6e014416e4275845e06ac2d282d529ae16dc0e880510a2108be16d81aa83f7472c1519114835700240d5822f1e863f3c01a83f9001216dc0fc8ac3037a470c0fd82d4845f00d41fc80090b6e157c7ea8f4903f22b0c8e482d5037a07ee3a1814e835700d41fc800906e206ac7a18fcf03f22b0c0de91c30c3a3524a6a83ed0e8106ae01a870f24a210e400481fb052606ac85d41fd8e3607b63dd81e59d620a4c1209346835708942a240859d620e6c149406187f234fa004c00900c206ac836808520c617cc2ca880d052617cc27c951d1f0900262db800929e6074407e81510383067c0d0829e81c317cc81840618356002401a81e500c20384149417f8b6e0394a7981d11d62094407e8179059a07040cf40e18002203c38d878d0b6e53cc0e8815103d901860048061010a06ac01a916d03ca16dc0008903101e11b405b91ff01c247f42418251224d01860d58035010a0024149800100c20004407871b0f1a16dca7981d102a205fc0f6c1270342067c07e826303f901863fd91f900c213d406382a883cb52b40bf94dd03ca19cc1a84085810a06ac2d281ed20ce16dc072822e83db00d400481ab010a0a4c38e890b0be6409c83685b704a104f600081ec810b06ac0048035010a16dc2d282ab29ae3ac4a7981d102a20adc316841700a61c6c0008855101e07f4a168274810b0a4c00485b702ba16940d58035010a04f490681ad8be602f209eceb1048216dc12881fb225204f49054085a9e60544758824103a216dc38d870f26ae1e343a88127010a06840cf80fd0c96176c0d642a98bb6449a0f6c7fb03d90a8e23c868c84db0fe41364295a95a421213ac0b7242507f605b921080130a4c0048035035607f49fc906311920f9c7c241fd835600d40fe906705b608be29d906c83fb13d44858795204e176c8354061a3f210e48fe4009806a06ac00480610002203c1fc80b703fa09d411791fe84eb0fe456180010fde203c3fd8565043647ea0fecf591ec60aac31183e71ddd018600481ab006a0004407806107f202dc56185b702ba19140289210839f0e740e740618002203c05b82db1ec500260d580350012000441287ef00c207f48fc83930a523fa20fec001104a228423b847903fa176c68b8e5e83fb33e48fe40619eba33e47ac4009835600d4000880f00c207f41fc80b715864834004920883fb00d40d58001101e07f42ed81fb09ea193405b912e83fb00043fd88250872131c86a4061901e1fec7ae8439016e242c7b08f6300c23c820d8c3d11a1504961fc8001101e397c27a844707ae2cb435340b787f2336a034c37122923c9c0928ac280b7053c1b4851b016e15dc269832e806b01a402d80352382455427c91a7056a42d439d8fcc82eb0ecc0ba40eb87de09da034c05b004601a48d48035022246ba034c01f00d217cc05a85bd1d62090414a829280d300d402d90531faa42f47a480490e361c3c3dd872f016a53cc758815104820a4c006924300d2397a02dc05b29e6054415140d7a81a180c728405b80b606ac01a906d0be6008c06b906680b7016c0d882e1004606ac2f985bd1fd201940fe82a8811720943f78b2480b706c4170801f004606ac7ae9209006a3fa402480eb23f20c9c9ca94f3064a022c13a868b00b62514074912885c304440d8c1ab006a06c403291ff1fde008c90682d387ce112c46341b1806a06ac908801f1ec63fbc86b804902ce008c90688e903622d04387929507161cbc2f4800d08da4d7213bc557069107960bf872729b906c60248532822b08949384035806a)))) (q (q (ReplayFast.packedGroup 6 0x16cc31f8ab90dea15fc2668503159101de01a8077004e00248ce80290b42531c8d48af5238a0c3401c4085806a11dc0428438811700d48d68fd30596015427a8e89043a07cc85d40858fee4a54450805480ef00d40928054807f0f0c3b2401188da0904385872d11da4b14024800d06e60044007813b0132024c01f400d84821c2c396804903f2130c09d80e72952003201ac027006a0fe403b800701f901de8d993af04d100d601a83f90abe00248d1812503dd01a638d879700d20fcc64d8d490cde06f49ff835080d31c3c31b85b31a160e2ca0f8309037a19bca6a4035804e4ebc0d98974804f009c00480770c8a00d40428023233646fc0348645009902162d9815c80ef008c01391c10be6008c004802725ea466a034c281234d009e01a80690c8a169448186a708da0e2c01393c306d611741f6834c80d300d42d294d700d2002438e80510be6472c02b90bc80d300d400485a529ae01a4322815d0be20a5c8d58053232e46b47e481e10a6e442c05c8f3c80d316941fc80690be646bc32480010d4e240c407838b08da0dac22283df00e3138c1eb40698b4a02f202bc225007100d601180352362008c7e683e7161642d201ac03500ae0fe4084836c80af00d432286a900ae01a48db94ad236a00248cc824b1cda1c6c353890301ea00e4019887b0b8e11f40ad80ae80d3015c01a83f90c8a52b43f1808111c2203c23693c309c64f041eb4057806a19140048057233246dc8d2809d05960fe40298241295a030c8da835709fe13f434b81e11a9a44342368edd020650dc2354057806a002432294ad07f2015c1608015813a262c12082990029016e7d289432225005611f80150541015e8cf89431f8d01462f991a2806b1c7401a85f3237100d638e85f31faa0f9c58590bc805717cc1364009801200ac038814700b500ae0158009006a03cc02b80512099015e03480f3006a00ac00480712376047c1de9157238e0fcc02b407181e601da034c0f3006a00ac004806900a246ca034c02b01e600d4004806900a20e9c888406981e60024028802b01e600d48e2848322ae24244d98393072209047a194dd238500d60048147001200d4015806920a240cc038902308f6207c8294071874e0022034c02b001201a4038915b074e445401a81f7239501c68df80350222472a034c42d00e200ac00480690b6e0e9c88b808b221a17cc04f8fa480d300ac03881b30ed1016e015805b00e2018e29d905280b700ac004808500b646ec8e28035275e0e9c88881b3090634da02dc02b010a016c8df800907f200d41d381fa80b701a42db800900c616849678417010a00ac02d932121ee207c88b40698b6e002403185a1259e0214015807502d612c414981b3064a03a49ca8b4a80c701a4004802b010a018c01a85b7011609ac171814d029e065415383688117443c1c6911680c700240538071010a01d4258802b02d616dc004829303660c940748b4b02020cdc19c826700c501de0048051806a0142031c1d5029100ae0048147001200ac03880518b6e18cc324802303a2018c07f80511db9018e0118191051e018a028c7670a46141c2a78674805700ac028807101e10146015800900ee022c0048147001200ac03b80a500a202ac1fc81392472163409640ab8be6051c91c40a580a200241658293121e1c6c0de878d00f616240cf407780a200ac03b807107f200241d3914700ae0a4a03bc33100a300ac004805100ee051c915407780e200ac02880770011022e0a383a7228901de0a392390be604e41de83f30b1a01aa028c02b00a201c4059405180e200ac000885710fa1c742de865d0be60744a798eb10dca05441208497246d00ae02880090056022c052807100ee02ac0a380c5203d01de1018076814b022c4858292808b1c743b483d5021500ae004814701160114015800900e20e9c8a685f304560a4a045c05111d24a5409c8cf900d500ae1888051001204e401a83a700d602dc015853b228100ae1d3803503a216dc32e8355014a51842758bff02a2099c0f1823d057e067c0d081270f1e00ac04540b789ea1da2055c147210d01de1d3903080a3002403b8051015641c40a380b7074e44ca05bc331243d02ae02880ab00e214ec83b40ab81e601dc02880ab008e0a4c0008795101e02dc91340ab80120b2c95b8129120501460288069814e0022028c06900ee002409c8035025a03c41d38035028e0b5402880e11e46451c8a183f90be602aa070c0010ff6203c1fc80b71a3248e2034c00900d2029e75894f303a2099c0be82bf0df501a6004814700ee00241d3829301c201a4485902e80d30e9c01a81d10e361e3403485f11d6253cc1088151014d01a600088250ff6052c0349385296648ea070c3a7006a0c4438e890b01c1052e2a88f7a80d311e403440f3828e0022042c0090b1e0194038832680ef01c403b8085016714ec91640858012051c03b80710012021490c921b01660e9c89840b388f6207c8bc408580120e9c2e980850be616941134085a4661da48a040778b6e01c4004814703a253cc758815104ce13ac31280b3057e070202dc26b00b501c60048035a5ca074416594f3056201ea004c00900ee03cc8238035010a46bc0a591ab0be60fe40e8830100e23cf20a5d1af0be60fe428a4085806a002403b904701e602141fc821b2356) (q (ReplayFast.packedGroup 6 0x26438e81170be6092c870803d21bd00ae02d805900460264015801f1e2e169c0da80231f3a436c1f389b502ea43aa031c0590056008c04c813921a2018c02fc1b50b4e007c01180a50b9201fc29840598b4e016402f809900560214031c42d00ce397c850405f80be02640158077219d017e02c806300560264049842d05f2026401581b50b9202341b18159022e0efca42815100be0904124819f0472044c0de82f1095e04fc304838b26461e4431683691072173484b4059813200ac05590cf21c60814a6b80588157018c0558085013200ac7cb90cd07ce06d43d190150572434a055c085013200ac86880af04e2435c2f98099005602f480a40638b4e02ac04c80b31f360004412880f00c60b4c86c40638056433c03190e71a9643a42f98162816702cc04280990056024e38e85f321ae02bc7158092815702ac04c802b016e433c8718f1521b2535c87382bd21ca13ec29d90e8816f02ac059c099005602147cb8f13053a4332055c1b5269600aca42823905e204e4a07853129164fc2042c1b50109026602d80b70156026405940b78056016c04c80ab1fca1cd47f440b38056019c4a891f91cbe45b2016ce5f108600046368e5d048e21c4016865a80ef172410e8076815f16a40da85c9077e52140cf823905e218543044099813202ae112807782b2054403b40998056016c01180991fce25448fb4099836a00ac04c80ab0b4e13ec4a881b50b4e00ac74e8ea122da08048fd94ff0e1e12143fd8f59290604cc09b906302a2087411c8c37112a00cc06883e3059e0e641ca847d048a093c0df84570fc102ae3228fe5161600041ef81050bae3faa04cc02b013214ec4a891fe813314ec7f7405b805606d40ac83bf02a2016a03fd3f1068e503c07b402b8056191c2d382cb00fe06d447592e302660a6c08e408984620972043c5a70156191c9b28099058e1bcc04492e30d9a4c2c18b85030cd615341b785f90c5101fe1199252808f1654411821f1142436423b90de805701e40158047010e02bc7df90a700fe463a043c56f010d02be05780a78e3a17cc05340798b4e06d405581370466026416281d311d5011e03c8047018202dc0da85a70b9202cc29840c18272030405bc8e9252a1c742f984c721c1011e03c81b50b4e00ac09c80470b9214c406080b3a90a08cc0a88057058a016e1cb88ea808f011c02d90a280f300ac05b80c5018e011c7f9907121b6488405987370be60ab489988ff032e01e2063c1b50b4e172431b8ece818b04e40e680c18b4e1c9205bc5a7036a04e48bd85c90a623b3c08d863727e102ce7f9917b0e76436a057cf9d02ee43ba055c23128f9029e4a89006814b16a41d784af277e0c2203cc3f3193601e419085550aee03e204cc5a70149020e0418954805700ac2d486e1046208cc04c82cb014d026601585a90dc208c41198649036a5124767811b0c2a08f416288ea8057008c04c802b1f7a45e44a890a480ff0f9c2f98118805702bc04c80ab0166192403f8391232600ac81f40b38c924604015903880ff01fc23683790fe2498c98a85291f2102660578023013202cc01180b712a205dc87440b78a764002059c53b2435026604c80afa6ca0b2c4c58231014f04744754099814e02ac03f846d016602bc04c83e707f20ea46c490f28167116426483c9100e402a053c07f08da240c05340af9f3e03ec7d140ab8c92168ca0940a7899241da052c23d0b0a0bca04fc8e9121201ce3a6846d01923b740c8844709c601cc267873a8133408407d901c812704f486a408b81b639ac0419434810b056409b8151043a01da041c5770a9611ba03bc70f11d24924935807681030c3c10c407187ce00041f2880f00e101de09f83e1040d01ae377863f021e18ac26684030aa62ae2031c70f249205ea02bc585030501462d2953a809f35242ac94d4807316d419f8277294253ba01ac023075500b616b83b8804f048c027401580124672003c009000e4114013904d002a411c01a8007004e413401686450046412ca56904f0102412200ac007004e41340168009002a411201ac5a529ae404402b9050805b001c0314027800e00d4003802d2096009c2d28d4b20a211c4808402d800e00b401ac77d209100b6003802700124114808844f0336169482880c118ae413c2119046804f001c8299011001b113c49f40078012009c003800d233a46ec2da8291005a191c96d8028805b003401380dc801b001c004800d005a42bc2278035232e08945a2914e806b0b2c03584f51d123f1c10e81f2805b002400680072336468c028816e801b001c00691550a7e42d2006c00d006a009c1688054801b1c741aa8035004e0024042801f00022094032819b0b4a0eac00680550e46111c03b803927da00b4a7780eb06dd01de22790ba801b0004412871b0f2e3cf48d58fc9216201dc8d6805b279e4edc04183d508da0034885408598ae015429f8d4080ef24b479e405ba9fe209469d40358a7642f42278e5f03dd001e0138009006a001c8ce80290b56016c8e2859f259e099202dd19d09da00a2003c05b001201dc003919880b7021403b80350126022c10780c709da1bbc2d983f90132050c02d910c81330fe48d291ab0896263a049c3f9012601dc00384f1236d024e1fc803506e2009c10792ad08da352c01280930b7e033c5a640938dde) (ReplayFast.packedGroup 6 0x1a2016c5f30056438485e90f50b4a535c16f845121de293c01690f307ee3c7201ac02b0ef6001a017c02b016a17cc014808103fe007c3be86a51ecd00a62da8065010200a41d88035005e04e4015818f008e43cc78e90f5204201747d1952b00921a5c4a7404780ca020401483b1165e00d60ab81551ef100be2d2928f00520ec4032802f1ef21a94908402f88a2435c0258f62805316940158035005208343b8928f01020194017804705be11446298f78808f435c7b18b3b242100a601183710052014490640358102019401185a5006a011c91c923721de08b431081f1088e451c14683870b820e12023c02b0002209400e93e7114100be84d804b1e5100a605a8098801b16ac2d98029001a011c03b802f010e13a40af8005016500be006802b000e00bc0068029008e16cc2d5800500560004412806309ea1e54059d23b0aa2420a031c0630eb2464a017c00d0052011c01785b30b36165c049800525ea04f42f9921280ef00a40238077001a00ac003800508ee080c74990ac80ef16cc006802b2176001426490f4808f16d403b90a5005e003403b85b5005216cc2cb802b216a001487483550be6011a03bc00d0b6a16cc2d5859b010e0014059922f2466055c2f9884d09be1e3c03b92048167057c00285b50b561c740468157000a166c2f98085240d02362f99230810f0204006407b889e02da006c5b70b6601ec014800d010e0234481800108ee20941078d3b219102362db85b3011a417a058c10b07aa1932054c055017e404a046c029010e11dc006807b041e37a2043c029001a16dc2da919b1fb6458c05f90c280f700a401785b50b6e165c03d83f523d101ee01485b30b6e01ec8fa855120bd01ee014802f0b6e165c23b807b1206418203dc5f30bc5018623b89031e01003600681ff011900362db85b30b6a00bc01485ab00c2003403d91cf0b92056406193f080f7018401780290b6e16ac2d9807b010e3d54788844f2a16206c41d803726f9021e2d985b7073a021c23b93f50fee4a544508332810f432429f916880f7431c2278e5f22cd0036006807b2192432c8638f1108ee17cc090407b889e24fc23891f4801b47a400690c280c300a42da85b700c2430c03d91e900f2072203dc5b70b6a018403d91ce80c316dc38e8079005216cc03d91d522be018482a407b810e00ba03cc5f300f2475a014c5b7005202a48e880290b6e00bc03d80150b5600041f591ef0b92030c0ac8231010e064a054c1ff005201ec00a808d815e00ba03dc5b7005216d48f1905b1fba165c01781ad23de4594353838b03d2431422383e3043a088403d91d0805300ac2d985ab005248d48e290ed000a48e42f980a9011a482a054c02b09d24712014c5ab005202c40028187000a092c2dd80a921dd02c6015818a805300ac00380050b5600a40c3859b012502362cd808c805300ac014853b241902662f9922c8113001400340818056001a017c5b50b6616ac2db859b0b2e00bc01582af0132020486290c3218e264486440818b2e166c2db85ab0b6616d4017809900560abc04091e323da47ac34b83910c021f9c3f592511082212c11485cf26fa447c0a8821d044a04c48e881bb037202240ec82168103165c2cd85b70b5616cc2da802f013200ac15780b11fb6029401591e523ce020410e80d704f502062cd85970102085a058c02b0b6616ac2db80b11fbe47c423b944c816300ac2d985b70b36165c47c87eb252a514c058854723e902c601588f90fd64a54a298fe110961fbc3a780b30056087411291d5010239fa04cc02b055e477c86091d923b6477434b950b08ee207440d88fb24a221d441d93851a9e199c9be81150caa3d34120821d239a1aaca3e821523c204dc09a82c705cd00be2da85b30b56026401780c12362485490b80bd21b100be04c802f0e6a11642da85ab018a470c8dd8391016200a49d740c588b216d42d985ab018a400c3c3918a818b08b422c8621126248aa017c5b50b6616ac2cd80c521d642dc87690e302ae1a5c1c885cf0df2215c10e80d50e4200bc10b40c58b6a16cc2d5844b018a42d40f390b8818b16ac00280c50a8e43ca062c44b0b6a16cc2cd8157018a439c49886bb043a088c120821721a903160ab8005089616d4297839121d20a1c85240c1813216ac2d9859b018242cc86e90df000a055c87084c1219a17cc04640c1813216ac06091b3243a055c59740c18b66030423891b6818316cc2d580bd08e2488a05ec22d000a113c0ab86210af6136c913878b24e6212c47186b10cb502de116947f2a1502662da85b30b5616dc04c919b22c647648f291e721863f6c11680d6813316dc15785ab0b6602ac7ec8099233102ae05590c5218e25fc86440ab81560e441af87ef0fd61d3c42580b7281a02cc7f040b7845a453c94f80148167503472891688157459c8f58fdf233e47c4a85822d11763942052d1cf22c647648f291e721863f6c11280d680df02cc884911d0156029489081ff00de0f7478f40b3815644740ff805e8157446c88e8023223e3e9c1f390f909ea3b92052c023223e05842f981eb224902668b087872181024e0ab8084811b238c9398076810b00cc341935680ff52b47bc407782ae08d43ba40678c6e16ac1a282850959018e0b4919080b7293c204803280b318ec0c9402b80c6016c015877d00b2))) (q (ReplayFast.packedGroup 6 0x183c0d080070c2e005a031ca3b09aa169400b80030836096c13f852d0c0e018c1be80cb0c62041a031c41b002e000c31b83ca80c3169c0288e0703760d0a02bd16322d202ec8b24051a682075c11e826100a1014e3d6808e80a316dc0eb81710299013e10e83751b7d00fe00692ce805317cc8f7401f8be647a200dc3930362236a00bc01f0be6006c02780211ec63be400b801d000e00a43248f75017e3c72014c01f0be6006c02780211ec6005c003809300fd007e2f9801e804b16cc12c86410115007e0288017003a001c00d8021004a007c7f7906d240e015c906802923fe2cd486b40298b4a435ca6b822d007e1a149ab401d80a6003400e4025802e001c00d802500520184803908121de0fe44a887871a16094c910406180a2005c003801b0c9252b40308093201501860148017000e01440318649295a006c030809321e5018e324801b01260a52014c017000e006c01280510052026432494ad01260232014c02300524884053802321dd00960288017000e006c031802500ca4004014877d1ff10196216800d09ea1c6c42a80cf09ea37a42368e5f017e019401490e880cb486c4bd8387244a0e2c0ab85cf0ca24d5a031cf8d017e4082012c051002e13d4003801b07f24abc02b80252a76403202bc4f507f253fc3538e5f101e0e2c22383d703d20f9c05f90e080a3014400d85f31fc6015c031800d23de038c06791e10b4a54ec3b891f50f2a47a2031c01b00a23f8c8b59061004647a49b5806191d201cc4814057802e001c00d80510be63f8c8b59061003e475c8f486a70e361c2c1c5878d0e964dac11080c918aa311c036401780a2006c01581b50b4e205ca42821d00ae23ac0de811d04660bbc767936b0c3618642f9804f003e014400d90611fc647a48eb916b07f203241f1890f1086240c56e844f08a6005a02bc02b009e205c10e805100360ab46368078809f014400d804e80a3006c0508008809f17cc7ab401b809e006c0da85a72909013e028801b00ae013c0da85a711d604cc0e5811d03261b74a45404f805606d42d388eb026e352c0e9811d04661b7400f8279116a4cb430a86390c3209c436793df025e149421d809704ae013c8e7905922c6479c550911c80af006c16180190596015c11c80d280af006c02882c3003206bc16582c9055a00ac7a585a7102e015c31d8d4b043a3d4c9968f55040e1b543da883b0cad014600d805100bb05cc0ac4051803601369a080190087074447540198586006200dc0890036010c02a804d003e002402885a51a960174030919b2186479c7ed814500de02e405f91e280c3006c0048043009a007c02a805100ba16946a58061034e01f4031806523da02fc8d040658012001c05f8e8d1d2247ac38d905b0d2e1e343dd886f12061a9c0958c552a42081c9c886570cb212ec23e8395034a059417d85190fc1018e02a80090b4a352c0d390af218a0494054406180360024021804d003e0154028805d0b4a352c32280b9088603942f081a700fa037c03090c90bb24232030c00900fa08ec0648a9f00c2467c34b91a080c309f40648a8d05161bfc2ff8b59148a04ac62a810d060a06940d1871f02da1ebc2e181c5153a1854541405d8b4a352c8cb91d3239e42fc8ea8fd70192017422185e10476037c116826e80bb01ec8e840518036010c026801f00a201743228009000e018c82b91d9239a43048ef890300c2210c0a2846d04820ca488d4063800e1914031807d014a019482e90130da6417a032c3f904c601c47ef4063a3a6473c356905480c3001c03e889904c6473202ec6450b6608dc121836d01060cac2478403083e0fea028c051009a007c377863f001a4b1c035819d157e13ba028c009009a015400f80a5055e02ac72f91da809f240c82a905b28ca4092026c2cb25c6191c10c82990012030c0c682cb01860d5ca1b864725c6086414c823f147a06dc15086dd2982187c30c815d0c1a2a2c09740438012006c7a9804300120154323804d001a3d440ae92cf09ea3d340ed8ee4809b191c0048f3b0046013c0268f4c8087002479d8f4b0012006c7a9893300863d34076804f84c63d3a021cf011ea616946a58f55004e3d3c4818c6d26ae1764488802d108611b41568b331e3e068412093c3033e061404b401b8012006c2d580891e76167c2768dcb259e3d547a88f4b004e01847a7401b89da00fc02185ab1b9613b4033859f259e00240278051015a006c34440518122025418c8727031209e200dc01b03bd013e00380050b56372c23382af0476001c00285ab1b96010c0338257190e06a44818a58808f19140c0844080870a9400f403fa7660f0c18484d70d1100be0158088804300ac0448020805b11dca314021805a00840174035809e1bdca6a40218056001c111802b000e17cc1319357149e03bca7f870f1086054409d8f790ff61fbc38c94ed0716421401083f9008500be017802d0be600ac8e090e9044213a4077808c805b00bc2f9802b005a470490d90e9044213a45279357011a00fc7b7402d8be600ac01a802d0e1649cc02391b9044213a462a8a4f122248940a88f670342167c49b948b0bae0f141f840478e1649cc2f9802b008e472c11084e918aa293c91d81511ef60f0c49b40478056001c2d9802b09d200742f985a529ae011c91b81252109011e2d9815d0b4a) (q (ReplayFast.packedGroup 6 0x44009800d001e002c002800300de446c159911880030054008800f0026001400091db0b4a066c01f91ed23a2176401b80b48003004400280071cbe458400a80071cbe003c002819b00022094a119168800f003c0098005000e005c2d2803f11cd005e0098005055d001e00b80150022003c002871b0f1a006401e819b09da001c20891dc803307fc00a8027000e017c008800520ae477c0209160802b00440078013001600140018017223a478c8ec85a51a9600fc8f391cf02a6430a008c01300160014008877d23c500461aa8011000e169c0da81750026001400b877d23d610a47ee4011802e004c00280150b3e1df48f5871b0e1a0e8c3c68010802b003c00980051a9600fc013877d23a1003e002801b002e17cc0fa8fe30092432c002801b002a001c00b85f300064494385872d01360a0c007815102ce0e2c49b8060802b006c00b85f300060014892870b0e5a23a43a681b5002a4784205936a802b001400d85f31fc606d42d3800b003e005c1aa842902ea0182009c00b0be600140118013003647a2009c0230016001400b8645003652b48f2801323362d043a2821d0f1a262c8e78e3b2185004e01180050016006c32294ad23ca000c88e8017036a3f6c21488e90e1647643a6872d0816430a005c01900150026004805d0099002e00d85f3000a000c005842d002644948f0800d008a51942d291f5251e475a009c00b000a000c00980b12235004e2d2842d000a000c01f8d4b00264464016912280270014022946523a9002e2f980050006005c005912523c247bc2d294d723ea120c009837b23ae09340e340138be6000c00291250b4a535c8fa8483002e0364030400b802e0014001800b223e446c32285a502ba52b487c908d1f4e352c890871b22460e7442a81cf013e02bc884400b802e001400591db0c8a52b48ee8001073a2b0c3fd83f30452090c8ef400b800a005c2d280131a9600fc8f691d10016176401b80148027169400b800501ca004c0578d4b09f61c6c3c6801d090603648cf800b23a50076002801723aa468420891f0802700142d28017013a262c120821d11d209cc3aa909f2026352c63190c8800b01940098081000a169400b8155000617cc010909b21ae54ec19690f48027004c01085f3002e02040aa8005065a00cc5278241043a007491388bf23fd007604080210be6001403290d70102005c00986170342055438d8797027e06f40cf8a4f05b21c3c397800110ae1fbc3c680cd043a00cc1208825065a001402d88bf058a00d418540138be6020400280652136000e00b80030056001c0258003004217cc00e802f004a008c00990d68007006c00e8023000617cc01491e900324782014c01b003a1914a568003002e008c00087ef0052476482b82bb23b900a600d8017003a008c00c91e5066a3f6a00ec01b000600740178029218a476c4a88fdc8053006c00182af0036000c72f850922c10076006801b000600a42f9801d21961cd48f0401d800617cc015801d1cbe13d438d8de90f2e11b401890bd089a46e2018c01702aa185c019813f034209040de8097033e4e0c70e40298036005c014802b275e17cc02590ee803700249a08eb10086095440b40198036005a008c85512dd000e01d83ef07da000c023803907be1694008803100a2006402790c500124d0475885c904aa010a00cd0c30b6e4e540e8800915f223ac9a0801880a3427c02a80510586010a027c4f511da082c40483d707f2013c6a590c8809f525480f4031809e00c401d83ef07da000c02385a500a200fc0dd83bf008500c6008803b07de0fb4001804700720f7c2d28d4b0062015a027c01100760fbc1f68003008e0f7c02a80090063005c47492950062131c7ee403191d24a543858733019200c402484c720b5011e2b68491008d0046017800380b2005c015801d00c601ac0aa80390b4a000c012953b11d2293c019929501aa21840d4825f2966004452c400380b2005c015806300d6055401d800300720fbc30b803300d20684120833703a6067c18980532a51004e015806b00ea0dec03385f3002e43a487a8013073a013a034c5a5002e00ac03581550e361e5c09f81bd006a019c527821d00d229640d4853704bd01ae2f990bc80d3005c00087fb0e361e5c38588390c2e05540d08033027e016c0428241037a00341098035014618243168067038650b487340678be643ca031c01700c60162032c01700c700ac38d878d0282001a02cc05900760f7c031936b00ca17cc8b54065802e03243858733006201240fa40638be63f8a030c5f323e5016600485a500a206ec09b82e5008500e601d83ef0b4a00e201dc5a506de016401d82e880b317cc01d8063003a00248d1803b00c6111c9b587871fc500ee0328059001a169496780611476135401d40618bae066430e403b947601840d08017000600ec00340618b4a005c001860b0c1e18e436d8277079501662d28017000601840da949102b252142eb805880cb1174221856d0b4a18e430581a100ca048c00b864502ba16ac0018297007501960da800680c700ac0448063001a16945e4845d0046018c00b80030b5618e41e58a3a80c728ec2d2859d00c6109c14486451791018e51d84d50b4a167400b800300c60f2c03286452a4d0196987852d107d018e031802b0b4a008c1c4866b0bd6) (ReplayFast.packedGroup 0 0x1c7400780090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38928 : (runProg 6 (evenMask 217) (s38928,get4 s38928 0) p38928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h58 h69 h74 h85 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u122 := (R u58 Z2946 58)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s38928 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z3658,(R Z7008 u70 70),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z1255,Z4988,Z7698,Z1255⟩,⟨(R u119 Z2020 119),Z5453,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u118 Z2778 118),(R Z6182 u74 74),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3860,(R Z7157 u71 71),(R (R Z534 u3 3) u9 9)⟩,⟨Z1412,Z5101,Z1412,Z1412⟩,⟨Z2208,Z5622,Z2208,Z2208⟩,⟨Z3038,Z6406,Z3038,Z3038⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4617,(R Z7300 u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1576 32),Z5209,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2342 u101 101),Z5747,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6735 u71 71),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1027,Z4859,(R Z7452 u77 77),Z1027⟩,⟨(R Z1812 u97 97),Z5347,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2478 112),Z6002,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3464,(R (R Z6887 u70 70) u71 71),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3703,(R (R Z7052 u71 71) u74 74),(R (R Z190 u66 66) u67 67)⟩,⟨Z1315,Z5013,Z7753,Z1315⟩,⟨(R u112 Z2067 112),Z5475,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2833 119),(R Z6234 u77 77),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z581,Z3881,(R (R Z7191 u74 74) u77 77),Z581⟩,⟨(R u96 Z1450 96),Z5125,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2230,Z5652,Z2230,Z2230⟩,⟨(R Z3100 u122 122),Z6495,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4744,Z7326,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1608 96),Z5252,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),Z5796,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,Z6768,Z3328,Z3328⟩⟩,⟨⟨Z1095,Z4909,Z7499,Z1095⟩,⟨Z1832,Z5374,Z1832,Z1832⟩,⟨(R u113 Z2551 113),(R Z6049 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,(R (R Z6915 u70 70) u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3764,(R (R Z7080 u71 71) u77 77),(R (R Z322 u3 3) u5 5)⟩,⟨Z1360,Z5058,Z1360,Z1360⟩,⟨(R (R Z2133 u73 73) u97 97),Z5514,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2933 113),(R Z6305 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4121,(R Z7217 u74 74),(R (R Z639 u5 5) u9 9)⟩,⟨Z1499,Z5144,Z1499,Z1499⟩,⟨(R u48 Z2253 48),Z5682,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3137,Z6544,Z3137,Z3137⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4773,Z7369,(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1649 96),Z5280,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z5852,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3393,Z6797,Z3393,Z3393⟩⟩,⟨⟨Z1165,Z4942,Z7538,Z1165⟩,⟨Z1859,Z5407,Z1859,Z1859⟩,⟨Z2645,(R Z6094 u70 70),Z2645,Z2645⟩,⟨Z3572,(R (R Z6940 u70 70) u77 77),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3829,(R Z7106 u71 71),(R Z404 u71 71)⟩,⟨Z1394,Z5076,Z1394,Z1394⟩,⟨(R Z2183 u122 122),Z5591,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3006,Z6351,Z3006,Z3006⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4245,(R Z7256 u74 74),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1534 32),Z5173,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2292,Z5718,Z2292,Z2292⟩,⟨(R u118 Z3204 118),Z6652,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z999,Z4810,(R Z7413 u77 77),Z999⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5318,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R Z5954 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,Z6837,Z3436,Z3436⟩⟩,⟨⟨(R u32 Z1212 32),Z4966,Z7596,(R u32 Z1212 32)⟩,⟨(R u37 Z1925 37),Z5433,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2672,(R Z6128 u71 71),Z2672,Z2672⟩,⟨Z3619,(R Z6969 u70 70),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3665,(R Z7025 u70 70),Z160⟩,⟨(R (R Z1280 u9 9) u57 57),Z4993,Z7712,(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2035 48),Z5459,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6194 u74 74),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z545,Z3866,(R (R Z7173 u74 74) u77 77),Z545⟩,⟨(R u32 Z1419 32),Z5107,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2212,Z5633,Z2212,Z2212⟩,⟨Z3046,Z6412,Z3046,Z3046⟩⟩,⟨⟨(R Z775 u71 71),Z4685,Z7307,(R Z775 u71 71)⟩,⟨(R u32 Z1580 32),Z5217,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2346 u77 77) u101 101),Z5751,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6746 u71 71),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1035,Z4868,(R Z7460 u77 77),Z1035⟩,⟨(R (R Z1817 u67 67) u97 97),Z5353,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2482 112),Z6008,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3489,(R (R Z6894 u70 70) u71 71),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z262,Z3716,(R Z7058 u71 71),Z262⟩,⟨Z1324,Z5020,Z7776,Z1324⟩,⟨(R u112 Z2074 112),Z5481,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6250,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z590,Z3885,(R (R Z7196 u74 74) u77 77),Z590⟩,⟨(R u96 Z1457 96),Z5129,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2234,Z5657,Z2234,Z2234⟩,⟨Z3105,Z6510,Z3105,Z3105⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4752,Z7346,(R (R Z907 u2 2) u50 50)⟩,⟨(R u32 Z1632 32),Z5259,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2378 112),Z5802,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,Z6778,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z4914,Z7515,(R (R Z1117 u21 21) u54 54)⟩,⟨Z1844,Z5381,Z1844,Z1844⟩,⟨(R u113 Z2558 113),(R Z6058 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3536,(R Z6921 u70 70),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z354,Z3771,(R Z7085 u71 71),Z354⟩,⟨Z1374,Z5062,Z1374,Z1374⟩,⟨(R u58 Z2142 58),Z5537,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u113 Z2939 113),(R Z6310 u77 77),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z676,Z4169,(R Z7225 u74 74),Z676⟩,⟨(R u85 Z1507 85),Z5152,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2260 48),Z5693,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3147,Z6561,Z3147,Z3147⟩⟩,⟨⟨(R Z984 u81 81),Z4786,Z7386,(R Z984 u81 81)⟩,⟨(R u96 Z1653 96),Z5297,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z5865,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3399,Z6805,Z3399,Z3399⟩⟩,⟨⟨(R u85 Z1175 85),Z4946,Z7556,(R u85 Z1175 85)⟩,⟨Z1866,Z5414,Z1866,Z1866⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6102 u71 71) u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3579,(R Z6948 u70 70),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z475,Z3842,(R Z7122 u71 71),Z475⟩,⟨Z1398,Z5081,Z1398,Z1398⟩,⟨(R (R Z2187 u74 74) u122 122),Z5601,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6359,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z735,Z4349,(R Z7264 u74 74),Z735⟩,⟨(R u96 Z1548 96),Z5183,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u37 Z2303 37),Z5727,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3234,(R Z6715 u70 70),Z3234,Z3234⟩⟩,⟨⟨Z1010,Z4828,(R Z7421 u77 77),Z1010⟩,⟨(R (R Z1760 u66 66) u97 97),Z5326,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2464 48),(R Z5964 u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3445,Z6849,Z3445,Z3445⟩⟩,⟨⟨(R u32 Z1219 32),Z4970,Z7604,(R u32 Z1219 32)⟩,⟨(R u37 Z1933 37),Z5437,(R u37 Z1933 37),(R u37 Z1933 37)⟩,⟨Z2676,(R Z6146 u71 71),Z2676,Z2676⟩,⟨Z3635,(R Z6985 u70 70),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3672,(R (R Z7039 u71 71) u74 74),(R (R Z164 u2 2) u3 3)⟩,⟨Z1293,Z5001,Z7722,Z1293⟩,⟨(R u48 Z2045 48),Z5465,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2818 119),(R Z6206 u74 74),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3873,(R Z7178 u74 74),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1426 32),Z5117,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,Z5637,Z2219,Z2219⟩,⟨Z3050,Z6423,Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4701,Z7313,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5236,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),Z5781,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3320,(R Z6751 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z1039,Z4882,(R Z7477 u77 77),Z1039⟩,⟨Z1821,Z5360,Z1821,Z1821⟩,⟨(R u112 Z2487 112),(R (R Z6032 u70 70) u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3498,(R (R (R Z6902 u70 70) u74 74) u77 77),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3741,(R Z7067 u71 71),(R (R Z269 u2 2) u5 5)⟩,⟨Z1335,Z5029,Z7786,Z1335⟩,⟨(R (R Z2105 u9 9) u33 33),Z5494,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6266,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R Z613 u74 74),Z3981,(R Z7204 u74 74),(R Z613 u74 74)⟩,⟨Z1478,Z5135,Z1478,Z1478⟩,⟨Z2239,Z5665,Z2239,Z2239⟩,⟨Z3113,Z6532,Z3113,Z3113⟩⟩,⟨⟨(R Z931 u81 81),Z4757,Z7353,(R Z931 u81 81)⟩,⟨(R u32 Z1640 32),Z5263,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2389 112),Z5813,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3359,(R Z6783 u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z4921,Z7522,(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1848,Z5385,Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R Z6066 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3542,(R Z6926 u70 70),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z365,Z3794,(R Z7093 u71 71),Z365⟩,⟨Z1380,Z5067,Z1380,Z1380⟩,⟨Z2151,Z5561,Z2151,Z2151⟩,⟨(R u58 Z2962 58),(R Z6326 u77 77),(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨Z680,Z4197,(R Z7241 u74 74),Z680⟩,⟨(R u32 Z1520 32),Z5160,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z5701,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3156 u117 117),Z6574,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z989,Z4799,(R Z7400 u77 77),Z989⟩,⟨(R u96 Z1657 96),Z5305,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),Z5870,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3424,Z6811,Z3424,Z3424⟩⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z4954,Z7581,(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u37 Z1874 37),Z5418,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2659,(R Z6113 u71 71),Z2659,Z2659⟩,⟨Z3595,(R Z6953 u70 70),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z3849,(R Z7130 u71 71),(R (R Z483 u2 2) u9 9)⟩,⟨Z1403,Z5090,Z1403,Z1403⟩,⟨Z2197,Z5608,Z2197,Z2197⟩,⟨Z3028,Z6373,Z3028,Z3028⟩⟩,⟨⟨Z739,Z4493,(R Z7281 u74 74),Z739⟩,⟨(R u96 Z1558 96),Z5189,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u37 Z2310 37),Z5733,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R u119 Z3251 119),(R Z6721 u70 70),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z1016,Z4840,(R Z7437 u77 77),Z1016⟩,⟨Z1765,Z5333,Z1765,Z1765⟩,⟨(R u48 Z2469 48),Z5977,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3452,Z6863,Z3452,Z3452⟩⟩,⟨⟨(R u96 Z1235 96),Z4979,Z7621,(R u96 Z1235 96)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5442,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2680,(R Z6166 u71 71),Z2680,Z2680⟩,⟨Z3642,(R Z6992 u70 70),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3686,(R (R Z7044 u71 71) u74 74),Z186⟩,⟨(R (R Z1305 u73 73) u81 81),Z5006,Z7739,(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2058 112),Z5469,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2822 119),(R Z6212 u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z565,Z3877,(R Z7186 u74 74),Z565⟩,⟨(R u96 Z1440 96),Z5121,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,Z5646,Z2226,Z2226⟩,⟨(R u58 Z3055 58),Z6442,(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4734,Z7321,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5247,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),Z5786,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3324,(R Z6758 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4905,Z7491,(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1826,Z5370,Z1826,Z1826⟩,⟨(R u113 Z2508 113),(R (R Z6042 u70 70) u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,(R (R Z6907 u70 70) u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z309,Z3760,(R (R Z7072 u71 71) u77 77),Z309⟩,⟨(R (R Z1356 u74 74) u122 122),Z5042,Z7832,(R (R Z1356 u74 74) u122 122)⟩,⟨Z2110,Z5508,Z2110,Z2110⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6288,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z621,Z4029,(R Z7209 u74 74),Z621⟩,⟨(R Z1488 u21 21),Z5139,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2243 48),Z5673,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3131 u57 57),Z6536,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z936,Z4763,Z7361,Z936⟩,⟨(R u96 Z1645 96),Z5267,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),Z5831,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3376,(R Z6792 u77 77),Z3376,Z3376⟩⟩,⟨⟨(R u118 Z1134 118),Z4937,Z7530,(R u118 Z1134 118)⟩,⟨Z1853,Z5397,Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R Z6077 u70 70),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3559,(R (R Z6933 u70 70) u77 77),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z379,Z3823,(R Z7098 u71 71),Z379⟩,⟨Z1386,Z5071,Z1386,Z1386⟩,⟨(R u58 Z2156 58),Z5587,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),(R Z6346 u77 77),(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨Z695,Z4221,(R Z7248 u74 74),Z695⟩,⟨(R u32 Z1530 32),Z5167,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),Z5712,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3182 u54 54),Z6630,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z995,Z4805,(R Z7405 u77 77),Z995⟩,⟨(R (R Z1733 u33 33) u50 50),Z5312,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R Z5879 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3430,Z6829,Z3430,Z3430⟩⟩,⟨⟨(R u32 Z1203 32),Z4959,Z7588,(R u32 Z1203 32)⟩,⟨(R u37 (R (R Z1894 u5 5) u33 33) 37),Z5424,(R u37 (R (R Z1894 u5 5) u33 33) 37),(R u37 (R (R Z1894 u5 5) u33 33) 37)⟩,⟨Z2668,(R Z6118 u71 71),Z2668,Z2668⟩,⟨Z3615,(R Z6961 u70 70),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z519,Z3855,(R Z7139 u71 71),Z519⟩,⟨Z1408,Z5095,Z1408,Z1408⟩,⟨Z2204,Z5614,Z2204,Z2204⟩,⟨Z3032,Z6380,Z3032,Z3032⟩⟩,⟨⟨Z746,Z4549,(R Z7294 u77 77),Z746⟩,⟨Z1570,Z5197,Z1570,Z1570⟩,⟨(R u37 Z2315 37),Z5743,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3264,(R Z6730 u70 70),Z3264,Z3264⟩⟩,⟨⟨Z1021,Z4851,(R Z7444 u77 77),Z1021⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5343,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z5990,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3458,Z6873,Z3458,Z3458⟩⟩,⟨⟨(R u96 Z1244 96),Z4983,Z7690,(R u96 Z1244 96)⟩,⟨(R u37 Z1990 37),Z5447,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u118 Z2774 118),(R (R Z6174 u74 74) u77 77),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3649,(R Z7000 u70 70),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3660,(R Z7016 u70 70),Z141⟩,⟨(R Z1275 u9 9),Z4989,Z7699,(R Z1275 u9 9)⟩,⟨(R (R Z2025 u71 71) u101 101),Z5454,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R u118 Z2779 118),(R Z6190 u74 74),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3861,(R Z7161 u71 71),(R (R Z536 u3 3) u9 9)⟩,⟨Z1413,Z5102,Z1413,Z1413⟩,⟨Z2209,Z5624,Z2209,Z2209⟩,⟨Z3041,Z6408,Z3041,Z3041⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4629,(R Z7301 u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1577 32),Z5210,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z5748,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6737 u71 71),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1028,Z4860,(R Z7454 u77 77),Z1028⟩,⟨(R (R Z1813 u67 67) u97 97),Z5349,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2479 112),Z6004,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3465,(R (R Z6888 u70 70) u71 71),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3704,(R Z7054 u71 71),(R (R Z191 u66 66) u67 67)⟩,⟨(R u58 Z1316 58),Z5014,Z7757,(R u58 Z1316 58)⟩,⟨(R u112 Z2070 112),Z5476,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6238,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z586,Z3882,(R (R Z7192 u74 74) u77 77),Z586⟩,⟨(R u96 Z1451 96),Z5126,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2231,Z5653,Z2231,Z2231⟩,⟨(R Z3101 u122 122),Z6498,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z883,Z4746,Z7330,Z883⟩,⟨(R u32 Z1627 32),Z5253,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2375 112),Z5797,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3331,Z6772,Z3331,Z3331⟩⟩,⟨⟨Z1107,Z4910,Z7500,Z1107⟩,⟨Z1834,Z5375,Z1834,Z1834⟩,⟨(R u113 Z2552 113),(R Z6050 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,(R (R Z6916 u70 70) u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3765,(R (R Z7081 u71 71) u77 77),(R (R Z323 u3 3) u5 5)⟩,⟨Z1362,Z5059,Z1362,Z1362⟩,⟨(R (R Z2134 u73 73) u97 97),Z5516,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2934 113),(R Z6306 u77 77),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4129,(R Z7218 u74 74),(R (R Z640 u5 5) u9 9)⟩,⟨(R u85 Z1501 85),Z5145,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2254 48),Z5684,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3138,Z6545,Z3138,Z3138⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4775,Z7377,(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1650 96),Z5282,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z5859,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3394,Z6799,Z3394,Z3394⟩⟩,⟨⟨(R Z1169 u21 21),Z4943,Z7546,(R Z1169 u21 21)⟩,⟨Z1860,Z5410,Z1860,Z1860⟩,⟨Z2646,(R Z6096 u70 70),Z2646,Z2646⟩,⟨Z3574,(R (R Z6944 u70 70) u77 77),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3830,(R Z7118 u71 71),(R Z405 u70 70)⟩,⟨Z1395,Z5077,Z1395,Z1395⟩,⟨(R Z2184 u74 74),Z5592,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3009,Z6352,Z3009,Z3009⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4249,(R Z7258 u74 74),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1535 32),Z5177,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,Z5719,Z2295,Z2295⟩,⟨(R Z3207 u122 122),Z6672,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z1002,Z4816,(R Z7414 u77 77),Z1002⟩,⟨Z1749,Z5319,Z1749,Z1749⟩,⟨(R u48 Z2459 48),(R Z5956 u70 70),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3437,Z6838,Z3437,Z3437⟩⟩,⟨⟨(R u32 Z1215 32),Z4967,Z7598,(R u32 Z1215 32)⟩,⟨(R u37 Z1928 37),Z5434,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨Z2673,(R Z6130 u71 71),Z2673,Z2673⟩,⟨Z3620,(R Z6970 u70 70),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3666,(R Z7026 u70 70),Z161⟩,⟨Z1281,Z4995,Z7716,Z1281⟩,⟨(R u48 Z2038 48),Z5460,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6196 u74 74),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z548,Z3868,(R Z7174 u74 74),Z548⟩,⟨(R u32 Z1420 32),Z5110,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2214,Z5634,Z2214,Z2214⟩,⟨Z3047,Z6414,Z3047,Z3047⟩⟩,⟨⟨Z777,Z4689,Z7309,Z777⟩,⟨(R u32 Z1581 32),Z5224,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5760,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3317,(R Z6748 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z1036,Z4869,(R Z7468 u77 77),Z1036⟩,⟨Z1818,Z5354,Z1818,Z1818⟩,⟨(R u112 Z2483 112),Z6022,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3493,(R (R Z6895 u70 70) u71 71),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z263,Z3719,(R Z7059 u71 71),Z263⟩,⟨(R u58 Z1325 58),Z5021,Z7780,(R u58 Z1325 58)⟩,⟨(R u112 Z2076 112),Z5483,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6252,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z591,Z3886,(R (R Z7200 u74 74) u77 77),Z591⟩,⟨(R u96 Z1458 96),Z5131,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2235,Z5658,Z2235,Z2235⟩,⟨Z3107,Z6525,Z3107,Z3107⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4754,Z7347,(R (R Z908 u2 2) u50 50)⟩,⟨(R u32 Z1633 32),Z5260,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),Z5806,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,(R Z6779 u77 77),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4915,Z7516,(R (R Z1119 u21 21) u54 54)⟩,⟨Z1845,Z5382,Z1845,Z1845⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6062 u70 70),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3538,(R Z6922 u70 70),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z356,Z3773,(R Z7086 u71 71),Z356⟩,⟨Z1375,Z5063,Z1375,Z1375⟩,⟨(R u58 Z2144 58),Z5540,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R Z2942 u122 122),(R Z6314 u77 77),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨Z677,Z4173,(R Z7226 u74 74),Z677⟩,⟨(R u85 Z1510 85),Z5156,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2261 48),Z5697,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3152 u117 117),Z6564,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4791,Z7387,(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1654 96),Z5298,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z5866,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3412,Z6807,Z3412,Z3412⟩⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z4951,Z7566,(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1869,Z5415,Z1869,Z1869⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6104 u71 71) u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3589,(R Z6949 u70 70),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z478,Z3843,(R Z7126 u71 71),Z478⟩,⟨Z1400,Z5082,Z1400,Z1400⟩,⟨(R (R Z2188 u74 74) u122 122),Z5602,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6360,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z736,Z4389,(R Z7272 u74 74),Z736⟩,⟨(R u96 Z1549 96),Z5184,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u37 Z2304 37),Z5728,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨(R Z3235 u55 55),(R Z6717 u70 70),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1012,Z4831,(R Z7422 u77 77),Z1012⟩,⟨(R (R Z1761 u66 66) u97 97),Z5330,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2465 48),Z5966,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3446,Z6850,Z3446,Z3446⟩⟩,⟨⟨(R u32 Z1221 32),Z4971,Z7612,(R u32 Z1221 32)⟩,⟨(R Z1950 u54 54),Z5438,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2677,(R Z6148 u71 71),Z2677,Z2677⟩,⟨Z3637,(R Z6986 u70 70),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3675,(R (R Z7040 u71 71) u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5003,Z7732,(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2047 48),Z5466,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2819 119),(R Z6207 u74 74),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R Z561 u73 73),Z3874,(R Z7179 u74 74),(R Z561 u73 73)⟩,⟨(R u32 Z1430 32),Z5118,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,Z5638,Z2223,Z2223⟩,⟨Z3051,Z6425,Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4705,Z7314,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5240,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),Z5782,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3321,(R Z6753 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z1040,Z4900,(R Z7478 u77 77),Z1040⟩,⟨Z1822,Z5363,Z1822,Z1822⟩,⟨(R u49 Z2501 49),(R (R Z6034 u70 70) u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3500,(R (R Z6903 u70 70) u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3756,(R (R Z7068 u71 71) u77 77),(R (R Z270 u2 2) u5 5)⟩,⟨Z1338,Z5035,Z7796,Z1338⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5498,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2865 u55 55),Z6270,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z614 u74 74),Z3993,(R Z7205 u74 74),(R Z614 u74 74)⟩,⟨Z1482,Z5136,Z1482,Z1482⟩,⟨Z2240,Z5666,Z2240,Z2240⟩,⟨Z3115,Z6533,Z3115,Z3115⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4758,Z7355,(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1642 32),Z5264,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z5815,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3372,(R Z6786 u77 77),Z3372,Z3372⟩⟩,⟨⟨(R u85 Z1126 85),Z4924,Z7524,(R u85 Z1126 85)⟩,⟨Z1850,Z5389,Z1850,Z1850⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6067 u70 70),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3543,(R Z6930 u70 70),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z374,Z3797,(R Z7094 u71 71),Z374⟩,⟨Z1381,Z5068,Z1381,Z1381⟩,⟨(R u58 Z2152 58),Z5565,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u58 Z2965 58),(R Z6328 u77 77),(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨Z690,Z4205,(R Z7242 u74 74),Z690⟩,⟨(R u32 Z1521 32),Z5162,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),Z5706,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3157 u117 117),Z6578,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z991,Z4800,(R Z7401 u77 77),Z991⟩,⟨(R u96 Z1658 96),Z5306,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),Z5871,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3425,Z6812,Z3425,Z3425⟩⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z4956,Z7582,(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u37 Z1879 37),Z5421,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2664,(R Z6114 u71 71),Z2664,Z2664⟩,⟨Z3596,(R Z6957 u70 70),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z3850,(R Z7131 u71 71),(R (R Z484 u2 2) u9 9)⟩,⟨Z1404,Z5091,Z1404,Z1404⟩,⟨Z2199,Z5609,Z2199,Z2199⟩,⟨Z3029,Z6374,Z3029,Z3029⟩⟩,⟨⟨Z740,Z4501,(R Z7282 u74 74),Z740⟩,⟨(R u96 Z1559 96),Z5190,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u37 Z2312 37),Z5737,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u119 Z3252 119),(R Z6724 u70 70),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z1017,Z4844,(R Z7438 u77 77),Z1017⟩,⟨Z1770,Z5334,Z1770,Z1770⟩,⟨(R u48 Z2471 48),Z5978,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3454,Z6867,Z3454,Z3454⟩⟩,⟨⟨(R u96 Z1236 96),Z4980,Z7622,(R u96 Z1236 96)⟩,⟨Z1977,Z5443,Z1977,Z1977⟩,⟨(R u49 (R u37 Z2698 37) 49),(R Z6170 u74 74),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,⟨Z3644,(R Z6994 u70 70),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3697,(R (R Z7046 u71 71) u74 74),Z187⟩,⟨(R (R Z1306 u73 73) u81 81),Z5007,Z7740,(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),Z5470,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2823 119),(R Z6226 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z567,Z3878,(R Z7187 u74 74),Z567⟩,⟨(R u96 Z1444 96),Z5122,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,Z5649,Z2227,Z2227⟩,⟨Z3077,Z6448,Z3077,Z3077⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4738,Z7322,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5249,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),Z5787,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3325,(R Z6762 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4906,Z7492,(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1827,Z5371,Z1827,Z1827⟩,⟨(R u113 Z2512 113),(R Z6045 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3508,(R (R Z6908 u70 70) u74 74),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z310,Z3761,(R (R Z7073 u71 71) u77 77),Z310⟩,⟨(R (R Z1357 u74 74) u122 122),Z5053,Z7842,(R (R Z1357 u74 74) u122 122)⟩,⟨Z2115,Z5511,Z2115,Z2115⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6290,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z622,Z4049,(R Z7213 u74 74),Z622⟩,⟨Z1489,Z5140,Z1489,Z1489⟩,⟨(R u48 Z2247 48),Z5674,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3132,Z6541,Z3132,Z3132⟩⟩,⟨⟨Z941,Z4767,Z7363,Z941⟩,⟨(R u96 Z1646 96),Z5272,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),Z5834,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3384,Z6793,Z3384,Z3384⟩⟩,⟨⟨(R u118 Z1139 118),Z4938,Z7532,(R u118 Z1139 118)⟩,⟨Z1854,Z5398,Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R Z6078 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3560,(R (R Z6935 u70 70) u77 77),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3826,(R Z7100 u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1388,Z5072,Z1388,Z1388⟩,⟨Z2158,Z5588,Z2158,Z2158⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),(R Z6347 u77 77),(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨Z697,Z4229,(R Z7250 u74 74),Z697⟩,⟨(R u32 Z1531 32),Z5169,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),Z5713,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u118 Z3192 118),Z6646,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z996,Z4807,(R Z7409 u77 77),Z996⟩,⟨(R (R Z1734 u2 2) u33 33),Z5314,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2436 112),(R Z5895 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3432,Z6830,Z3432,Z3432⟩⟩,⟨⟨(R u32 Z1206 32),Z4960,Z7590,(R u32 Z1206 32)⟩,⟨(R u37 (R (R Z1896 u5 5) u33 33) 37),Z5430,(R u37 (R (R Z1896 u5 5) u33 33) 37),(R u37 (R (R Z1896 u5 5) u33 33) 37)⟩,⟨Z2669,(R Z6119 u71 71),Z2669,Z2669⟩,⟨Z3616,(R Z6962 u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z522,Z3856,(R Z7143 u71 71),Z522⟩,⟨Z1409,Z5096,Z1409,Z1409⟩,⟨Z2205,Z5616,Z2205,Z2205⟩,⟨Z3034,Z6393,Z3034,Z3034⟩⟩,⟨⟨Z747,Z4569,(R Z7296 u77 77),Z747⟩,⟨(R u32 Z1573 32),Z5199,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2318,Z5744,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6731 u71 71) u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1022,Z4854,(R Z7446 u77 77),Z1022⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5344,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z5992,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3460,Z6883,Z3460,Z3460⟩⟩,⟨⟨(R u96 Z1245 96),Z4984,Z7691,(R u96 Z1245 96)⟩,⟨(R u37 Z1992 37),Z5448,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u118 Z2775 118),(R (R Z6175 u74 74) u77 77),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3651,(R Z7002 u70 70),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3661,(R Z7020 u70 70),Z158⟩,⟨(R (R Z1278 u9 9) u57 57),Z4990,Z7703,(R (R Z1278 u9 9) u57 57)⟩,⟨Z2030,Z5455,Z2030,Z2030⟩,⟨(R u118 Z2780 118),(R Z6192 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3862,(R Z7162 u71 71),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5104,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2210,Z5625,Z2210,Z2210⟩,⟨Z3044,Z6409,Z3044,Z3044⟩⟩,⟨⟨(R Z773 u77 77),Z4673,(R Z7305 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1578 32),Z5211,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2344 u77 77),Z5749,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6739 u71 71),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1029,Z4861,(R Z7455 u77 77),Z1029⟩,⟨(R (R Z1814 u67 67) u97 97),Z5351,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2480 112),Z6005,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3467,(R (R Z6890 u70 70) u71 71),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3706,(R Z7055 u71 71),(R Z193 u66 66)⟩,⟨(R u58 Z1317 58),Z5015,Z7758,(R u58 Z1317 58)⟩,⟨(R u112 Z2071 112),Z5478,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6240,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z587,Z3883,(R (R Z7193 u74 74) u77 77),Z587⟩,⟨(R u96 Z1452 96),Z5127,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2232,Z5654,Z2232,Z2232⟩,⟨Z3103,Z6506,Z3103,Z3103⟩⟩,⟨⟨Z894,Z4750,Z7331,Z894⟩,⟨(R u32 Z1628 32),Z5255,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),Z5799,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,Z6773,Z3333,Z3333⟩⟩,⟨⟨Z1112,Z4911,Z7512,Z1112⟩,⟨Z1840,Z5376,Z1840,Z1840⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6051 u70 70),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3533,(R Z6918 u70 70),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3767,(R Z7082 u71 71),(R (R Z326 u3 3) u5 5)⟩,⟨Z1369,Z5060,Z1369,Z1369⟩,⟨(R (R Z2135 u73 73) u97 97),Z5520,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2936 113),(R Z6307 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4145,(R Z7220 u74 74),(R (R Z643 u5 5) u9 9)⟩,⟨(R u85 Z1503 85),Z5146,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2255 48),Z5687,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3141,Z6546,Z3141,Z3141⟩⟩,⟨⟨Z967,Z4779,Z7381,Z967⟩,⟨(R u96 Z1651 96),Z5287,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),Z5862,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3395,Z6800,Z3395,Z3395⟩⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z4944,Z7550,(R (R Z1170 u21 21) u55 55)⟩,⟨Z1863,Z5411,Z1863,Z1863⟩,⟨Z2647,(R Z6098 u70 70),Z2647,Z2647⟩,⟨Z3575,(R (R Z6945 u70 70) u77 77),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z471,Z3831,(R Z7119 u71 71),Z471⟩,⟨Z1396,Z5078,Z1396,Z1396⟩,⟨(R (R Z2185 u74 74) u122 122),Z5597,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3018,Z6357,Z3018,Z3018⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4293,(R Z7259 u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1546 96),Z5178,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u37 Z2300 37),Z5720,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3211,Z6712,Z3211,Z3211⟩⟩,⟨⟨Z1004,Z4817,(R Z7416 u77 77),Z1004⟩,⟨Z1750,Z5320,Z1750,Z1750⟩,⟨(R u48 Z2461 48),(R Z5958 u71 71),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3439,Z6846,Z3439,Z3439⟩⟩,⟨⟨(R u32 Z1216 32),Z4968,Z7599,(R u32 Z1216 32)⟩,⟨(R u37 Z1929 37),Z5435,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2674,(R Z6134 u71 71),Z2674,Z2674⟩,⟨Z3632,(R Z6982 u70 70),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3668,(R Z7036 u70 70),(R (R Z162 u2 2) u3 3)⟩,⟨Z1284,Z4996,Z7717,Z1284⟩,⟨(R u48 Z2039 48),Z5463,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6198 u74 74),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z557,Z3870,(R Z7175 u74 74),Z557⟩,⟨(R u32 Z1424 32),Z5115,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,Z5635,Z2217,Z2217⟩,⟨Z3048,Z6421,Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4693,Z7310,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5230,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2348,Z5768,Z2348,Z2348⟩,⟨Z3318,(R (R Z6749 u74 74) u77 77),Z3318,Z3318⟩⟩,⟨⟨Z1037,Z4873,(R Z7472 u77 77),Z1037⟩,⟨Z1819,Z5356,Z1819,Z1819⟩,⟨(R u112 Z2484 112),Z6026,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3495,(R (R Z6900 u70 70) u71 71),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z267,Z3733,(R Z7062 u71 71),Z267⟩,⟨(R u58 Z1327 58),Z5022,Z7781,(R u58 Z1327 58)⟩,⟨Z2083,Z5488,Z2083,Z2083⟩,⟨Z2840,Z6254,Z2840,Z2840⟩⟩,⟨⟨Z600,Z3973,(R (R Z7201 u74 74) u77 77),Z600⟩,⟨Z1466,Z5133,Z1466,Z1466⟩,⟨Z2236,Z5662,Z2236,Z2236⟩,⟨Z3108,Z6526,Z3108,Z3108⟩⟩,⟨⟨Z920,Z4755,Z7351,Z920⟩,⟨(R u32 Z1636 32),Z5261,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),Z5809,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3351,(R Z6780 u77 77),Z3351,Z3351⟩⟩,⟨⟨(R Z1121 u54 54),Z4916,Z7520,(R Z1121 u54 54)⟩,⟨Z1846,Z5383,Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R Z6063 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3539,(R Z6923 u70 70),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z357,Z3774,(R Z7088 u71 71),Z357⟩,⟨Z1376,Z5064,Z1376,Z1376⟩,⟨Z2145,Z5541,Z2145,Z2145⟩,⟨(R u58 Z2958 58),(R Z6322 u77 77),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨Z678,Z4177,(R Z7238 u74 74),Z678⟩,⟨(R Z1515 u77 77),Z5158,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2269 112),Z5699,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3153 u117 117),Z6566,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4794,Z7397,(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1655 96),Z5303,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z5867,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3417,Z6808,Z3417,Z3417⟩⟩,⟨⟨(R u119 Z1181 119),Z4952,Z7578,(R u119 Z1181 119)⟩,⟨Z1870,Z5416,Z1870,Z1870⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6106 u71 71),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3591,(R Z6950 u70 70),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z3847,(R Z7127 u71 71),(R (R Z480 u2 2) u9 9)⟩,⟨Z1401,Z5083,Z1401,Z1401⟩,⟨Z2189,Z5603,Z2189,Z2189⟩,⟨(R (R Z3025 u51 51) u57 57),Z6361,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z737,Z4401,(R Z7276 u74 74),Z737⟩,⟨(R u96 Z1556 96),Z5185,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2306 37),Z5729,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R Z3236 u55 55),(R Z6718 u70 70),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1014,Z4833,(R Z7434 u77 77),Z1014⟩,⟨(R (R Z1762 u66 66) u97 97),Z5331,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2466 48),(R Z5970 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3447,Z6854,Z3447,Z3447⟩⟩,⟨⟨(R u96 Z1229 96),Z4972,Z7616,(R u96 Z1229 96)⟩,⟨(R u118 Z1962 118),Z5439,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2678,(R Z6162 u71 71),Z2678,Z2678⟩,⟨Z3639,(R Z6990 u70 70),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3677,(R (R Z7042 u71 71) u74 74),Z184⟩,⟨(R Z1302 u81 81),Z5004,Z7734,(R Z1302 u81 81)⟩,⟨(R u48 Z2048 48),Z5467,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2820 119),(R Z6208 u74 74),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3875,(R Z7181 u74 74),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5119,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2224,Z5640,Z2224,Z2224⟩,⟨Z3052,Z6426,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4725,Z7318,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5241,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),Z5784,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3322,(R Z6755 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z1041,Z4903,(R Z7488 u77 77),Z1041⟩,⟨Z1824,Z5368,Z1824,Z1824⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6036 u70 70) u74 74),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3503,(R (R Z6904 u70 70) u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3758,(R (R Z7069 u71 71) u77 77),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1354 u74 74),Z5036,Z7821,(R Z1354 u74 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5502,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2866 u54 54),Z6272,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z616,Z4005,(R Z7206 u74 74),Z616⟩,⟨Z1485,Z5137,Z1485,Z1485⟩,⟨Z2241,Z5667,Z2241,Z2241⟩,⟨Z3121,Z6534,Z3121,Z3121⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4760,Z7356,(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z5265,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,Z5816,Z2401,Z2401⟩,⟨Z3373,(R Z6787 u77 77),Z3373,Z3373⟩⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z4926,Z7525,(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1851,Z5391,Z1851,Z1851⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z6074 u70 70),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3553,(R Z6931 u70 70),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z377,Z3799,(R Z7096 u71 71),Z377⟩,⟨Z1382,Z5069,Z1382,Z1382⟩,⟨(R u58 Z2153 58),Z5577,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),(R Z6342 u77 77),(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨Z692,Z4209,(R Z7246 u74 74),Z692⟩,⟨(R u32 Z1522 32),Z5164,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),Z5707,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,Z6580,Z3158,Z3158⟩⟩,⟨⟨Z992,Z4802,(R Z7402 u77 77),Z992⟩,⟨Z1712,Z5309,Z1712,Z1712⟩,⟨(R u112 Z2433 112),Z5872,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3427,Z6816,Z3427,Z3427⟩⟩,⟨⟨(R u119 Z1192 119),Z4957,Z7586,(R u119 Z1192 119)⟩,⟨(R u37 Z1885 37),Z5422,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2665,(R Z6115 u71 71),Z2665,Z2665⟩,⟨Z3613,(R Z6958 u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z512,Z3852,(R Z7135 u71 71),Z512⟩,⟨Z1406,Z5092,Z1406,Z1406⟩,⟨Z2200,Z5610,Z2200,Z2200⟩,⟨Z3030,Z6376,Z3030,Z3030⟩⟩,⟨⟨Z741,Z4529,(R Z7292 u74 74),Z741⟩,⟨(R u96 Z1560 96),Z5192,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u37 Z2313 37),Z5738,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R u119 Z3254 119),(R Z6725 u70 70),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z1018,Z4846,(R Z7442 u77 77),Z1018⟩,⟨(R (R Z1787 u3 3) u33 33),Z5340,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2472 112),Z5980,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3455,Z6868,Z3455,Z3455⟩⟩,⟨⟨(R u96 Z1238 96),Z4981,Z7632,(R u96 Z1238 96)⟩,⟨(R u37 Z1978 37),Z5444,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u118 Z2771 118),(R Z6172 u74 74),(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3645,(R Z6995 u70 70),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3699,(R (R Z7047 u71 71) u74 74),(R (R Z188 u66 66) u67 67)⟩,⟨Z1307,Z5011,Z7748,Z1307⟩,⟨(R u112 Z2064 112),Z5472,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2830 119),(R Z6228 u74 74),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z579,Z3879,(R (R Z7188 u74 74) u77 77),Z579⟩,⟨(R u96 Z1445 96),Z5123,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,Z5650,Z2228,Z2228⟩,⟨Z3086,Z6493,Z3086,Z3086⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4740,Z7323,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1606 96),Z5250,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),Z5788,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,(R Z6763 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4907,Z7494,(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1828,Z5372,Z1828,Z1828⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6046 u70 70),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3510,(R (R Z6910 u70 70) u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z320,Z3762,(R (R Z7075 u71 71) u77 77),Z320⟩,⟨(R (R Z1358 u74 74) u122 122),Z5056,(R (R Z1358 u74 74) u122 122),(R (R Z1358 u74 74) u122 122)⟩,⟨(R Z2130 u97 97),Z5512,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u119 Z2872 119),(R Z6294 u77 77),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z628,Z4053,(R Z7214 u74 74),Z628⟩,⟨(R Z1490 u21 21),Z5141,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2248 48),Z5675,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3134,Z6542,Z3134,Z3134⟩⟩,⟨⟨(R Z958 u51 51),Z4769,Z7364,(R Z958 u51 51)⟩,⟨(R u96 Z1647 96),Z5277,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z5836,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3385,Z6795,Z3385,Z3385⟩⟩,⟨⟨Z1148,Z4939,Z7533,Z1148⟩,⟨Z1856,Z5402,Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z6079 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3561,(R (R Z6937 u70 70) u77 77),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3827,(R Z7101 u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1389,Z5073,Z1389,Z1389⟩,⟨Z2164,Z5589,Z2164,Z2164⟩,⟨Z2999,Z6349,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z4233,(R Z7251 u74 74),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1532 32),Z5171,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z5715,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3193 118),Z6648,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z997,Z4808,(R Z7410 u77 77),Z997⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5315,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z5930,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3433,Z6832,Z3433,Z3433⟩⟩,⟨⟨(R u32 Z1209 32),Z4961,Z7591,(R u32 Z1209 32)⟩,⟨(R u37 (R (R Z1897 u5 5) u33 33) 37),Z5431,(R u37 (R (R Z1897 u5 5) u33 33) 37),(R u37 (R (R Z1897 u5 5) u33 33) 37)⟩,⟨Z2670,(R Z6126 u71 71),Z2670,Z2670⟩,⟨Z3617,(R Z6964 u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z531,Z3857,(R Z7152 u71 71),Z531⟩,⟨Z1410,Z5097,Z1410,Z1410⟩,⟨Z2206,Z5618,Z2206,Z2206⟩,⟨Z3035,Z6396,Z3035,Z3035⟩⟩,⟨⟨Z748,Z4577,(R Z7297 u77 77),Z748⟩,⟨(R u32 Z1574 32),Z5202,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,Z5745,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6732 u71 71),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1023,Z4857,(R Z7447 u77 77),Z1023⟩,⟨Z1796,Z5345,Z1796,Z1796⟩,⟨(R u112 Z2476 112),Z5994,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3462,(R (R (R Z6884 u70 70) u71 71) u74 74),Z3462,Z3462⟩⟩,⟨⟨(R u96 Z1247 96),Z4985,Z7695,(R u96 Z1247 96)⟩,⟨(R Z2002 u55 55),Z5449,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 Z2776 118),(R Z6178 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3654,(R Z7003 u70 70),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3663,(R Z7021 u70 70),Z159⟩,⟨(R (R Z1279 u9 9) u57 57),Z4991,Z7704,(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2032 48),Z5458,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6193 u74 74),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z544,Z3863,(R Z7172 u71 71),Z544⟩,⟨(R u32 Z1418 32),Z5106,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2211,Z5632,Z2211,Z2211⟩,⟨Z3045,Z6410,Z3045,Z3045⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4681,(R Z7306 u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u32 Z1579 32),Z5213,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z5750,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6742 u71 71),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1031,Z4867,(R Z7459 u77 77),Z1031⟩,⟨(R (R Z1815 u67 67) u97 97),Z5352,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2481 112),Z6006,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3488,(R (R Z6892 u70 70) u71 71),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z261,Z3708,(R Z7057 u71 71),Z261⟩,⟨(R u58 Z1322 58),Z5016,Z7768,(R u58 Z1322 58)⟩,⟨(R u112 Z2073 112),Z5480,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6242,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z588,Z3884,(R (R Z7195 u74 74) u77 77),Z588⟩,⟨(R u96 Z1456 96),Z5128,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2233,Z5656,Z2233,Z2233⟩,⟨(R Z3104 u122 122),Z6508,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4751,Z7343,(R (R Z906 u2 2) u50 50)⟩,⟨(R u32 Z1629 32),Z5258,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),Z5801,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,Z6777,Z3335,Z3335⟩⟩,⟨⟨(R Z1116 u21 21),Z4912,Z7513,(R Z1116 u21 21)⟩,⟨Z1843,Z5377,Z1843,Z1843⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6052 u70 70),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3534,(R Z6919 u70 70),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z353,Z3769,(R Z7084 u71 71),Z353⟩,⟨Z1371,Z5061,Z1371,Z1371⟩,⟨Z2136,Z5534,Z2136,Z2136⟩,⟨(R u113 Z2937 113),(R Z6308 u77 77),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4157,(R Z7221 u74 74),(R (R Z644 u5 5) u9 9)⟩,⟨Z1505,Z5147,Z1505,Z1505⟩,⟨(R u48 Z2259 48),Z5692,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3144,Z6548,Z3144,Z3144⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4783,Z7382,(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1652 96),Z5293,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z5864,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3397,Z6804,Z3397,Z3397⟩⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z4945,Z7551,(R (R Z1172 u21 21) u55 55)⟩,⟨Z1865,Z5413,Z1865,Z1865⟩,⟨Z2648,(R Z6100 u70 70),Z2648,Z2648⟩,⟨Z3577,(R Z6946 u70 70),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z472,Z3832,(R Z7121 u71 71),Z472⟩,⟨Z1397,Z5079,Z1397,Z1397⟩,⟨(R (R Z2186 u74 74) u122 122),Z5598,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6358,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z724,Z4337,(R Z7263 u74 74),Z724⟩,⟨(R u96 Z1547 96),Z5182,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2302,Z5724,Z2302,Z2302⟩,⟨Z3223,(R (R Z6714 u70 70) u74 74),Z3223,Z3223⟩⟩,⟨⟨Z1005,Z4821,(R Z7417 u77 77),Z1005⟩,⟨(R Z1759 u97 97),Z5321,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2462 48),(R Z5962 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3443,Z6847,Z3443,Z3443⟩⟩,⟨⟨(R u32 Z1218 32),Z4969,Z7603,(R u32 Z1218 32)⟩,⟨(R u37 Z1931 37),Z5436,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2675,(R Z6142 u71 71),Z2675,Z2675⟩,⟨Z3633,(R Z6983 u70 70),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3670,(R (R Z7037 u71 71) u74 74),(R (R Z163 u2 2) u3 3)⟩,⟨Z1287,Z4997,Z7721,Z1287⟩,⟨(R u48 Z2041 48),Z5464,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6205 u74 74),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3871,(R Z7177 u74 74),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1425 32),Z5116,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,Z5636,Z2218,Z2218⟩,⟨Z3049,Z6422,Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4697,Z7311,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5235,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),Z5780,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3319,(R Z6750 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z1038,Z4878,(R Z7473 u77 77),Z1038⟩,⟨Z1820,Z5357,Z1820,Z1820⟩,⟨(R u112 Z2485 112),(R (R Z6030 u70 70) u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3496,(R (R Z6901 u70 70) u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3739,(R Z7066 u71 71),(R (R Z268 u2 2) u5 5)⟩,⟨Z1328,Z5028,Z7785,Z1328⟩,⟨Z2084,Z5493,Z2084,Z2084⟩,⟨(R (R Z2861 u54 54) u55 55),Z6258,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨(R Z612 u74 74),Z3977,(R Z7202 u74 74),(R Z612 u74 74)⟩,⟨Z1476,Z5134,Z1476,Z1476⟩,⟨Z2238,Z5663,Z2238,Z2238⟩,⟨Z3109,Z6528,Z3109,Z3109⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4756,Z7352,(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1638 32),Z5262,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2388 112),Z5810,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,(R Z6782 u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u85 Z1122 85),Z4920,Z7521,(R u85 Z1122 85)⟩,⟨Z1847,Z5384,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R Z6065 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3540,(R Z6925 u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z359,Z3793,(R Z7089 u71 71),Z359⟩,⟨Z1378,Z5065,Z1378,Z1378⟩,⟨(R u58 Z2146 58),Z5554,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u58 Z2959 58),(R Z6324 u77 77),(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨Z679,Z4185,(R Z7239 u74 74),Z679⟩,⟨Z1519,Z5159,Z1519,Z1519⟩,⟨(R u112 Z2273 112),Z5700,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3155 u117 117),Z6568,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4796,(R Z7398 u77 77),(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1656 96),Z5304,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),Z5869,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3420,Z6809,Z3420,Z3420⟩⟩,⟨⟨(R u85 Z1185 85),Z4953,Z7579,(R u85 Z1185 85)⟩,⟨(R u37 Z1873 37),Z5417,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6110 u71 71) u77 77),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3594,(R Z6952 u70 70),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z3848,(R Z7128 u71 71),(R (R Z481 u2 2) u9 9)⟩,⟨Z1402,Z5089,Z1402,Z1402⟩,⟨Z2192,Z5607,Z2192,Z2192⟩,⟨Z3026,Z6364,Z3026,Z3026⟩⟩,⟨⟨Z738,Z4449,(R Z7277 u74 74),Z738⟩,⟨(R u96 Z1557 96),Z5186,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u37 Z2309 37),Z5732,(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨(R u119 Z3248 119),(R Z6720 u70 70),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z1015,Z4838,(R Z7435 u77 77),Z1015⟩,⟨(R (R Z1763 u66 66) u97 97),Z5332,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2468 48),Z5974,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3451,Z6855,Z3451,Z3451⟩⟩,⟨⟨(R u96 Z1232 96),Z4978,Z7617,(R u96 Z1232 96)⟩,⟨(R u118 Z1967 118),Z5440,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2679,(R Z6163 u71 71),Z2679,Z2679⟩,⟨Z3641,(R Z6991 u70 70),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3680,(R (R Z7043 u71 71) u74 74),Z185⟩,⟨(R (R Z1304 u73 73) u81 81),Z5005,Z7735,(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z5468,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2821 119),(R Z6210 u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3876,(R Z7182 u74 74),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z5120,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2225,Z5642,Z2225,Z2225⟩,⟨(R u58 Z3054 58),Z6428,(R u58 Z3054 58),(R u58 Z3054 58)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4733,Z7319,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5242,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),Z5785,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3323,(R Z6757 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u85 Z1070 85),Z4904,Z7490,(R u85 Z1070 85)⟩,⟨Z1825,Z5369,Z1825,Z1825⟩,⟨(R u113 Z2506 113),(R Z6038 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,(R (R Z6906 u70 70) u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z308,Z3759,(R (R Z7071 u71 71) u77 77),Z308⟩,⟨(R Z1355 u122 122),Z5041,Z7822,(R Z1355 u122 122)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5505,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R u118 Z2867 118) 119),Z6286,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨(R Z617 u74 74),Z4017,(R Z7208 u74 74),(R Z617 u74 74)⟩,⟨(R Z1487 u21 21),Z5138,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2242,Z5671,Z2242,Z2242⟩,⟨(R Z3130 u57 57),Z6535,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4761,Z7360,(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1644 96),Z5266,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),Z5830,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3375,(R Z6791 u77 77),Z3375,Z3375⟩⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z4932,Z7529,(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1852,Z5396,Z1852,Z1852⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6076 u70 70),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3555,(R (R Z6932 u70 70) u77 77),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z378,Z3800,(R Z7097 u71 71),Z378⟩,⟨Z1383,Z5070,Z1383,Z1383⟩,⟨(R u58 Z2155 58),Z5583,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),(R Z6345 u77 77),(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩⟩,⟨⟨Z694,Z4217,(R Z7247 u74 74),Z694⟩,⟨(R u32 Z1523 32),Z5165,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),Z5711,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u58 Z3164 58),Z6594,(R u58 Z3164 58),(R u58 Z3164 58)⟩⟩,⟨⟨Z993,Z4803,(R Z7404 u77 77),Z993⟩,⟨Z1723,Z5311,Z1723,Z1723⟩,⟨(R u112 Z2434 112),Z5875,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3428,Z6817,Z3428,Z3428⟩⟩,⟨⟨Z1201,Z4958,Z7587,Z1201⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z5423,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z2667,(R Z6116 u71 71),Z2667,Z2667⟩,⟨Z3614,(R Z6960 u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z518,Z3854,(R Z7136 u71 71),Z518⟩,⟨Z1407,Z5093,Z1407,Z1407⟩,⟨Z2203,Z5611,Z2203,Z2203⟩,⟨Z3031,Z6378,Z3031,Z3031⟩⟩,⟨⟨Z742,Z4533,(R Z7293 u77 77),Z742⟩,⟨(R u96 Z1561 96),Z5196,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2314,Z5742,Z2314,Z2314⟩,⟨Z3260,(R Z6729 u70 70),Z3260,Z3260⟩⟩,⟨⟨Z1019,Z4848,(R Z7443 u77 77),Z1019⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5342,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z5986,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3456,Z6872,Z3456,Z3456⟩⟩,⟨⟨(R u96 Z1241 96),Z4982,Z7688,(R u96 Z1241 96)⟩,⟨(R u37 Z1988 37),Z5445,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u118 Z2773 118),(R (R Z6173 u74 74) u77 77),(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3647,(R Z6999 u70 70),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3701,(R (R Z7051 u71 71) u74 74),(R (R Z189 u66 66) u67 67)⟩,⟨Z1312,Z5012,Z7752,Z1312⟩,⟨(R u112 Z2065 112),Z5474,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2831 119),(R Z6230 u74 74),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z580,Z3880,(R (R Z7189 u74 74) u77 77),Z580⟩,⟨(R u96 Z1446 96),Z5124,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,Z5651,Z2229,Z2229⟩,⟨(R Z3099 u122 122),Z6494,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4741,Z7325,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1607 96),Z5251,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),Z5791,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3327,Z6766,Z3327,Z3327⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4908,Z7495,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1830,Z5373,Z1830,Z1830⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6048 u70 70),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3515,(R (R Z6911 u70 70) u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3763,(R (R Z7076 u71 71) u77 77),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1359 u74 74) u122 122),Z5057,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5513,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),(R Z6298 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z634,Z4101,(R Z7216 u74 74),Z634⟩,⟨(R u85 Z1497 85),Z5143,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2249 48),Z5679,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3135,Z6543,Z3135,Z3135⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4772,Z7368,(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1648 96),Z5278,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z5849,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3392,Z6796,Z3392,Z3392⟩⟩,⟨⟨Z1154,Z4940,Z7537,Z1154⟩,⟨Z1857,Z5403,Z1857,Z1857⟩,⟨Z2628,(R Z6080 u70 70),Z2628,Z2628⟩,⟨Z3564,(R (R Z6939 u70 70) u77 77),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3828,(R Z7105 u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1390,Z5075,Z1390,Z1390⟩,⟨Z2167,Z5590,Z2167,Z2167⟩,⟨Z3005,Z6350,Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z4241,(R Z7255 u74 74),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1533 32),Z5172,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),Z5716,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3194,Z6650,Z3194,Z3194⟩⟩,⟨⟨Z998,Z4809,(R Z7412 u77 77),Z998⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5317,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z5951,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3434,Z6833,Z3434,Z3434⟩⟩,⟨⟨(R u32 Z1210 32),Z4965,Z7595,(R u32 Z1210 32)⟩,⟨Z1924,Z5432,Z1924,Z1924⟩,⟨Z2671,(R Z6127 u71 71),Z2671,Z2671⟩,⟨Z3618,(R Z6965 u70 70),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z3859,(R Z7156 u71 71),(R (R Z533 u3 3) u9 9)⟩,⟨Z1411,Z5100,Z1411,Z1411⟩,⟨Z2207,Z5619,Z2207,Z2207⟩,⟨Z3037,Z6400,Z3037,Z3037⟩⟩,⟨⟨Z749,Z4601,(R Z7298 u77 77),Z749⟩,⟨(R u32 Z1575 32),Z5203,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2333,Z5746,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6734 u71 71),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1025,Z4858,(R Z7451 u77 77),Z1025⟩,⟨Z1797,Z5346,Z1797,Z1797⟩,⟨(R u112 Z2477 112),Z5996,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3463,(R (R Z6885 u70 70) u71 71),Z3463,Z3463⟩⟩,⟨⟨Z1254,Z4986,Z7696,Z1254⟩,⟨(R u119 Z2009 119),Z5451,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u118 Z2777 118),(R Z6180 u74 74),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3656,(R Z7007 u70 70),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38928 ok38928)
