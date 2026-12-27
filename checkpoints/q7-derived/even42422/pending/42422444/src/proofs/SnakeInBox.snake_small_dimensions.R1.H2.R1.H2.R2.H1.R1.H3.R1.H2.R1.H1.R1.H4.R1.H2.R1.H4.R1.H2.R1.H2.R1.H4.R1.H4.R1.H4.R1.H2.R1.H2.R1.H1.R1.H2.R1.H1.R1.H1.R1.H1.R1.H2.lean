import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32827 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 3440961) (lf 9076897078030818508882) (lf 1597579)) (node (lf 3154436111) (lf 9371900838335818137628) (lf 3154436111) (lf 3154436111)) (node (lf 114912858300615) (lf 8855419057754612645974) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941613) (lf 7453376393276635529224) (lf 1941613) (lf 1941613))) (node (node (lf 927837191354310794) (lf 3309935) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416622745) (lf 8043618178033072422952) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771093) (lf 1157554856002420748) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724918087124272185396) (lf 909805195020812302) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 50031738740763) (lf 963877534318641198) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 9371864819434403758126) (lf 1564857) (lf 1564857)) (node (lf 138003542139091) (lf 945844442769276954) (lf 138003542139091) (lf 138003542139091)) (node (lf 67627683373115) (lf 16375513110) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 12081004712) (lf 9371864802941729341456) (lf 12081004712) (lf 12081004712)) (node (lf 128107668906181) (lf 9298276008120105762874) (lf 128107668906181) (lf 128107668906181)) (node (lf 1827025) (lf 1157540566243360838) (lf 1827025) (lf 1827025)) (node (lf 3514795) (lf 13288128554) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652559497) (lf 3424585) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288670225) (lf 8855211861385427648542) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 88520082333708) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 6125012663782550487052) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 221205) (lf 3449251) (lf 221205) (lf 221205)) (node (lf 1126004373065261210) (lf 9372062974519473537064) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65426781003799) (lf 909815644944941070) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511255) (lf 8707745986390446866446) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51129237069845) (lf 981894683016511560) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630403) (lf 9371765743541136310324) (lf 1630403) (lf 1630403)) (node (lf 8389369947) (lf 1157554857747251238) (lf 8389369947) (lf 8389369947)) (node (lf 68727732019293) (lf 10335109146) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1384489) (lf 7600770210677578252312) (lf 1384489) (lf 1384489)) (node (lf 129207314784459) (lf 9371909869724328706120) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925315) (lf 1157554860700041298) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 1099005860212703274) (lf 3408145) (lf 3408145)))) (node (node (node (lf 95117487743115) (lf 3391829) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363716799950966136852) (lf 8043618172535514284062) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1728595) (lf 882794046778015752) (lf 1728595) (lf 1728595)) (node (lf 13503584177088205996110) (lf 127552744914956) (lf 13503584177088205996110) (lf 13503584177088205996110))) (node (node (lf 116558702772373) (lf 3383707) (lf 116558702772373) (lf 116558702772373)) (node (lf 12685058221) (lf 9298077842039919706156) (lf 12685058221) (lf 12685058221)) (node (lf 1108007568553951430) (lf 1157536164841340948) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139654554370230) (lf 9002758786880050085908) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 8117414157133615890572) (lf 1144031966183538774) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1468229558850879559) (lf 9371864823832450269238) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 14832738461) (lf 141303753916458) (lf 14832738461) (lf 14832738461)) (node (lf 9445872510601273245884) (lf 8560181047596826542106) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15637815465) (lf 9371873814539030609944) (lf 15637815465) (lf 15637815465)) (node (lf 59929625469003) (lf 8855401037858544992332) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528037642313) (lf 76974940848136) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 129755660517446) (lf 3522845) (lf 3522845)))) (node (node (node (lf 43432789811215) (lf 3228003) (lf 43432789811215) (lf 43432789811215)) (node (lf 135252279746726) (lf 9371900839435329765406) (lf 135252279746726) (lf 135252279746726)) (node (lf 64327135158293) (lf 1157503178955145228) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445818463007429755056) (lf 909805195020648462) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84628054252200188107194376) (lf 900827138327379996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325103) (lf 9150404811357684154414) (lf 12819325103) (lf 12819325103)) (node (lf 16711885013) (lf 141303082745878) (lf 16711885013) (lf 16711885013)) (node (lf 136905641238745) (lf 882790193923571734) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 122608365592719) (lf 8043492064049366286352) (lf 122608365592719) (lf 122608365592719)) (node (lf 57729259986953) (lf 9298077849736501100602) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038159) (lf 17249026170) (lf 14967038159) (lf 14967038159)) (node (lf 1056895) (lf 137450094542886) (lf 1056895) (lf 1056895))) (node (node (lf 90673421238059478307651596) (lf 9297933718055750565916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 9371909873022863589454) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664621220008) (lf 909801896485928968) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3260715) (lf 134155988795496) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 855780697969049742) (lf 9150566931048665137180) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 113813078204559) (lf 9372062999808240975958) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722466349) (lf 9224281838754483224584) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072140) (lf 3457393) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622809) (lf 7600959370658021179432) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834406084) (lf 1157506477624295438) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641074869) (lf 107761669537806) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073885339) (lf 1135014320695902262) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548473) (lf 9298086850338686091310) (lf 1548473) (lf 1548473)) (node (lf 138003676356819) (lf 1157559254988521498) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204713140459) (lf 909834881834975254) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1368103) (lf 9371900831738748370960) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 7896125307828606435400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810641) (lf 1157554859894734918) (lf 1810641) (lf 1810641)) (node (lf 3211529) (lf 15838576682) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10403045515) (lf 3162443) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 6862972508620426952734) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 141300800765985) (lf 5436416017) (lf 5436416017)) (node (lf 1135037413930401964) (lf 91268860657676) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 679963) (lf 3219847) (lf 679963) (lf 679963)) (node (lf 4094124077) (lf 9297942734051098345516) (lf 4094124077) (lf 4094124077)) (node (lf 103367511432038389123694614) (lf 1157552657113350158) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975031351) (lf 8707773007988211138574) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663781805736280084) (lf 954875284275494988) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734412161093) (lf 7822338320538517733428) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 1157562554328760358) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658419772) (lf 1125984577425588250) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10920724719606218145800) (lf 7527046284777389129752) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 120410416439435) (lf 9371927884122838220872) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047274567) (lf 1157554862176436328) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 1126035154961088554) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112711552835723) (lf 3359063) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443220149) (lf 7600959365160463040542) (lf 16443220149) (lf 16443220149)) (node (lf 6107619411) (lf 1157536164036034568) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 137448349712396) (lf 1974385) (lf 1974385))) (node (node (lf 2080579607) (lf 878287698908119056) (lf 2080579607) (lf 2080579607)) (node (lf 16980091053) (lf 9371900847131911159852) (lf 16980091053) (lf 16980091053)) (node (lf 5973401625) (lf 1157559254585868308) (lf 5973401625) (lf 5973401625)) (node (lf 66528440295481) (lf 107762072190996) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 52228882915351) (lf 1144050657881211000) (lf 52228882915351) (lf 52228882915351)) (node (lf 963883583378350274) (lf 9371900852629469298742) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523604059) (lf 13288874054) (lf 8523604059) (lf 8523604059)) (node (lf 8523833407) (lf 882796790993469478) (lf 8523833407) (lf 8523833407))) (node (node (lf 8560118009301034123400) (lf 9372026936926361485336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939109294114947084) (lf 9298140910026889052236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282196226605860044872) (lf 7453124191697502322696) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227943) (lf 115462277578826) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1216014783430770703) (lf 3178857) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825655833) (lf 9298140884738121613342) (lf 3825655833) (lf 3825655833)) (node (lf 102762089264516544363790356) (lf 1157516373094875148) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8255365235) (lf 7305604285601620901902) (lf 8255365235) (lf 8255365235))) (node (node (lf 972878685320454292) (lf 878294296917508126) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819292319) (lf 8043618181331607306286) (lf 12819292319) (lf 12819292319)) (node (lf 16711884953) (lf 747686059164614682) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302006923448) (lf 945847186716147734) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8191210140627843104910) (lf 9371720687753653223440) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135164195684672269221896) (lf 9298086856935755857978) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14966972575) (lf 1157533969039278148) (lf 14966972575) (lf 14966972575)) (node (lf 2105599) (lf 7453376409769309945894) (lf 2105599) (lf 2105599))) (node (node (lf 130304007577741) (lf 9371765730346996776988) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 9150666037728258162766) (lf 1695823) (lf 1695823)) (node (lf 7315742795) (lf 107761266884616) (lf 7315742795) (lf 7315742795)) (node (lf 3457325) (lf 135255768875116) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1188989886728962057) (lf 3293509) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 855780697969049742) (lf 9372026939125384740892) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8191291231262545068174) (lf 9372026973210245202010) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749316948012) (lf 7305550241306580729868) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 97316511015053) (lf 3178869) (lf 97316511015053) (lf 97316511015053)) (node (lf 67624193450011) (lf 8855364989270316662824) (lf 67624193450011) (lf 67624193450011)) (node (lf 9003002017000365523092) (lf 747686058359308302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982617780) (lf 127552879132686) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 837756402579759242) (lf 927848738104918074) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1515697) (lf 8855419035764380090414) (lf 1515697) (lf 1515697)) (node (lf 138003407855819) (lf 141298384584742) (lf 138003407855819) (lf 138003407855819)) (node (lf 1144052860663447770) (lf 1062960569982205974) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1324114369164148775) (lf 9372080975723843518480) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 50033081294923) (lf 9371864833728054919240) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105561) (lf 1157540566511796298) (lf 2105561) (lf 2105561)) (node (lf 3244301) (lf 1126007667169984554) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 8855220868584682405918) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 141303753916449) (lf 16174948559) (lf 16174948559)) (node (lf 7584145487) (lf 8560036924712169029644) (lf 7584145487) (lf 7584145487))) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107765) (lf 7527109346167288709164) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068499) (lf 1157560353694859278) (lf 135804653068499) (lf 135804653068499)) (node (lf 113039213249465437307715638) (lf 693635708220522516) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 103914386186389) (lf 1144026468625399884) (lf 103914386186389) (lf 103914386186389)) (node (lf 178126521466949) (lf 9371909858729212428340) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832853205) (lf 141300398063658) (lf 14832853205) (lf 14832853205)) (node (lf 139105067245805) (lf 115459056353306) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12416524455) (lf 7600878297068635340824) (lf 12416524455) (lf 12416524455)) (node (lf 8043708269824413548682) (lf 9298276015816687157320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 843815) (lf 1157559260491448428) (lf 843815) (lf 843815)) (node (lf 3473689) (lf 127556503011396) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112711552966797) (lf 3408225) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 8855355976573503766558) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410953392339) (lf 1062938031873163272) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695729) (lf 8560235083095773691916) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832447000599) (lf 954870333050617872) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 9371927868729675431980) (lf 4228341791) (lf 4228341791)) (node (lf 8120901705) (lf 270358) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950943288) (lf 127553281785876) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 34636696838159) (lf 7526956208386795044880) (lf 34636696838159) (lf 34636696838159)) (node (lf 1646665) (lf 9372062982216054931510) (lf 1646665) (lf 1646665)) (node (lf 6376054815) (lf 14094180434) (lf 6376054815) (lf 6376054815)) (node (lf 140204578889951) (lf 107763280150566) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1342130966965354539) (lf 6715326497336932417564) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114912724082829) (lf 9372026965513663807564) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803273) (lf 909801896485765128) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408169) (lf 135253487173706) (lf 3408169) (lf 3408169)))) (node (node (node (lf 96217938911371) (lf 3342697) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825541145) (lf 9372026940224896368670) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771155) (lf 17248124940) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867123) (lf 7231871352502177021966) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2080612379) (lf 878297596123529256) (lf 2080612379) (lf 2080612379)) (node (lf 17114325151) (lf 8855337970971087274030) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905947) (lf 10805788698) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827377979483) (lf 115454224187414) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270365) (lf 9371729694952907980816) (lf 270365) (lf 270365)) (node (lf 119310502125765) (lf 8855401027962940342330) (lf 119310502125765) (lf 119310502125765)) (node (lf 761945) (lf 1157540566109143108) (lf 761945) (lf 761945)) (node (lf 3187075) (lf 7748542329347709157414) (lf 3187075) (lf 3187075))) (node (node (lf 130304812884109) (lf 9371846795140289593372) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232104534087) (lf 9372081009808703979598) (lf 52232104534087) (lf 52232104534087)) (node (lf 876587) (lf 127552476479496) (lf 876587) (lf 876587)) (node (lf 3359031) (lf 137455463252086) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 92369178460297) (lf 3227975) (lf 92369178460297) (lf 92369178460297)) (node (lf 7583703087) (lf 6862963501421172195358) (lf 7583703087) (lf 7583703087)) (node (lf 999912930287337614) (lf 9298276037806919712880) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 130307900154029) (lf 9002650696090946486284) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674638256168252850316) (lf 3277175) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001528610971) (lf 9150566937645734903848) (lf 138001528610971) (lf 138001528610971)) (node (lf 48934106587159) (lf 882794047180668942) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 137448483930126) (lf 2023543) (lf 2023543))) (node (node (lf 981886983952621706) (lf 1135014320964337722) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105521) (lf 9298239972726016966702) (lf 2105521) (lf 2105521)) (node (lf 9224371956933029675210) (lf 1157533967026012198) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1135045110511911098) (lf 7305658335394219212826) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 100067236446375) (lf 8043483061248158040088) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486246157188972619) (lf 9371900862525073948744) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 9445732885817342951584) (lf 1107996569813041226) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211535) (lf 1098989367538040874) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42334217805837) (lf 3490125) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686353) (lf 8043600158137004769310) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 88519813021704) (lf 14027432081) (lf 14027432081)) (node (lf 7583948847) (lf 107761535320076) (lf 7583948847) (lf 7583948847))) (node (node (lf 117108525703317) (lf 3473789) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107381) (lf 9371846803936382615596) (lf 12685107381) (lf 12685107381)) (node (lf 999917878962176198) (lf 141297176625172) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139654621749462) (lf 84672327663636) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 6936696433977169445004) (lf 1117009268907638868) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 116561655931074) (lf 9372062981116543303732) (lf 116561655931074) (lf 116561655931074)) (node (lf 14832804045) (lf 141301337702442) (lf 14832804045) (lf 14832804045)) (node (lf 139104664527037) (lf 135250265948186) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101716168335497) (lf 9371846792941266337816) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 9298086866831360507980) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1157562559563251828) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 137452107808836) (lf 3391773) (lf 3391773)))) (node (node (node (lf 918828892453707914) (lf 3514795) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802505322663) (lf 8855364983772758523934) (lf 135802505322663) (lf 135802505322663)) (node (lf 119861130453186) (lf 1157560353292206088) (lf 119861130453186) (lf 119861130453186)) (node (lf 1153054011597586640) (lf 747675606019391502) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1253401) (lf 954870333587488792) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 9372062976718496792620) (lf 4228243487) (lf 4228243487)) (node (lf 14564384969) (lf 141300398063638) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554793) (lf 137448886583316) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86441664369572614550798350) (lf 9371648630159615164432) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 40136939708425) (lf 9298059835337991585850) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967070935) (lf 16375881844) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099733975230) (lf 127554489745446) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 59927477723179) (lf 9371657643955939688476) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306155323589) (lf 8043744299713359953998) (lf 130306155323589) (lf 130306155323589)) (node (lf 136355549880520) (lf 7748380183268449107976) (lf 136355549880520) (lf 136355549880520)) (node (lf 3522857) (lf 134154512400466) (lf 3522857) (lf 3522857)))) (node (node (node (lf 783713206245908618) (lf 3342701) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639145) (lf 7600842277067709333544) (lf 12416639145) (lf 12416639145)) (node (lf 134704470319301) (lf 1157536164304470028) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528305913909) (lf 9002758783581515202574) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107144219) (lf 954870334929666092) (lf 6107144219) (lf 6107144219)) (node (lf 401441) (lf 8043699246124900122670) (lf 401441) (lf 401441)) (node (lf 50033349713947) (lf 1157532866709061658) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727731871803) (lf 13556596758) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319069) (lf 9297996761853464100880) (lf 1319069) (lf 1319069)) (node (lf 128107668906183) (lf 9371927876426256826426) (lf 128107668906183) (lf 128107668906183)) (node (lf 729121) (lf 1157559257807093828) (lf 729121) (lf 729121)) (node (lf 3350935) (lf 9076743931454231822374) (lf 3350935) (lf 3350935))) (node (node (lf 25841409253391) (lf 9298077833243826683932) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232104534031) (lf 9372026969911710318676) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846266603) (lf 137448081276936) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 8560199086184591867974) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1589386) (lf 3473729) (lf 9224471030620763357266) (lf 1589386)) (node (lf 4228243471) (lf 8855401011470265925660) (lf 4228243471) (lf 4228243471)) (node (lf 114912858300559) (lf 9150666042126304673878) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930667) (lf 7748524298456525225992) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1187857) (lf 3342703) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 9297996775047603634216) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206597) (lf 1157559254048997388) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936101522781667380) (lf 1062927584633110542) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6107389979) (lf 1135014320159031342) (lf 6107389979) (lf 6107389979)) (node (lf 1564849) (lf 8043708253324154880046) (lf 1564849) (lf 1564849)) (node (lf 121510733439131) (lf 1157540563290570778) (lf 121510733439131) (lf 121510733439131)) (node (lf 114248139091603013227069530) (lf 16509747222) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 1409192) (lf 8855364976076177129488) (lf 1409192) (lf 1409192)) (node (lf 119310502109321) (lf 9372062984415078187066) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105567) (lf 1044943976006484038) (lf 2105567) (lf 2105567)) (node (lf 3547567) (lf 13556596778) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 3457353) (lf 9597722763) (lf 9597722763)) (node (lf 7583703081) (lf 9297933719155262193694) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 17247322145) (lf 7583965261) (lf 7583965261)) (node (lf 1135039063399416012) (lf 84671790792716) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 679957) (lf 3473785) (lf 679957) (lf 679957)) (node (lf 137451571470490) (lf 9372080988917983051816) (lf 137451571470490) (lf 137451571470490)) (node (lf 65427317907479) (lf 1157536164438687758) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827109511223) (lf 7748524301755060109326) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 33537051025421) (lf 1080973874818842696) (lf 33537051025421) (lf 33537051025421)) (node (lf 1663171) (lf 8043618184630142189620) (lf 1663171) (lf 1663171)) (node (lf 6241869853) (lf 1098969576328445985) (lf 6241869853) (lf 6241869853)) (node (lf 68727732019261) (lf 1044919782924959770) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31338833174537) (lf 8043492068447412797464) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410282221707) (lf 8855419050058031251528) (lf 120410282221707) (lf 120410282221707)) (node (lf 1917122) (lf 1157559258746617938) (lf 1917122) (lf 1917122)) (node (lf 3440913) (lf 1108015258624950314) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112709673787531) (lf 3424597) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416622741) (lf 8855274911780210950174) (lf 12416622741) (lf 12416622741)) (node (lf 50033618231379) (lf 1157532865501102088) (lf 50033618231379) (lf 50033618231379)) (node (lf 13503584177088205996078) (lf 129751768203276) (lf 13503584177088205996078) (lf 13503584177088205996078))) (node (node (lf 116560313385109) (lf 3506559) (lf 116560313385109) (lf 116560313385109)) (node (lf 12685058205) (lf 9371864818334892130348) (lf 12685058205) (lf 12685058205)) (node (lf 5973401685) (lf 1157540562887917588) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393833) (lf 9224119715764967358484) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 1135039060579942512) (lf 1302559) (lf 1302559)) (node (lf 1468229559387750471) (lf 7896134305132256542774) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1826911) (lf 141304022384682) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 8560235090792355086362) (lf 2089087) (lf 2089087))) (node (node (lf 12416524425) (lf 9371900836136794882072) (lf 12416524425) (lf 12416524425)) (node (lf 59928551710733) (lf 9298122895628379537484) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642281) (lf 639585916695986184) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 134153707094086) (lf 3359007) (lf 3359007)))) (node (node (node (lf 43433863553039) (lf 3260771) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974287311014) (lf 8043744273325080887326) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327672045637) (lf 1157506477490077708) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986913395) (lf 945833992576483342) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094446217) (lf 954870333855924252) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325087) (lf 9371765740242601426990) (lf 12819325087) (lf 12819325087)) (node (lf 14564368537) (lf 141303619682326) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812360920) (lf 1125984577425457174) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 855771900802187406) (lf 9371657637358869921808) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 48933166948361) (lf 9371864826031473524794) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114587351) (lf 891820483057057825) (lf 17114587351) (lf 17114587351)) (node (lf 1056893) (lf 7305793449980110340134) (lf 1056893) (lf 1056893))) (node (node (lf 11068532865974057410572) (lf 9371720694350722990108) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8117504253868195217548) (lf 8855419053356566134862) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 1098953083654062088) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 135255500439656) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 40134926016521) (lf 3178821) (lf 40134926016521) (lf 40134926016521)) (node (lf 104465417232550) (lf 9298140883638609985564) (lf 104465417232550) (lf 104465417232550)) (node (lf 122609439694991) (lf 9372081014206750490710) (lf 122609439694991) (lf 122609439694991)) (node (lf 68726792233005) (lf 6124958620587021942796) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849072136) (lf 3482023) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 8043681228427855724584) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 141296773808142) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664330421) (lf 108861181181966) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407194820747) (lf 1144021519950659638) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548465) (lf 9371873826633658515502) (lf 1548465) (lf 1548465)) (node (lf 122610245066907) (lf 1157560354500165658) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067163867) (lf 945863679390810134) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 30239724216359) (lf 9298239956233342550032) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769480) (lf 8855355999663247949896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2105565) (lf 1157559257941311558) (lf 2105565) (lf 2105565)) (node (lf 3293449) (lf 16375513130) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13624270987) (lf 3195211) (lf 13624270987) (lf 13624270987)) (node (lf 11879702673) (lf 7379481342685233922078) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 141302814277665) (lf 7583965201) (lf 7583965201)) (node (lf 1135039063399170220) (lf 7231871351402665394188) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1220629) (lf 3244411) (lf 1220629) (lf 1220629)) (node (lf 4094124061) (lf 9371729710346070769708) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748167) (lf 1062938032275816462) (lf 119311441748167) (lf 119311441748167)) (node (lf 113039213253971786519593046) (lf 8560235084195285319694) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 85837127663781805736280076) (lf 963882483530252364) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463857270853) (lf 9371864822732938641460) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369933) (lf 344097) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658288700) (lf 107762474844186) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 89464347826477860678582280) (lf 9371720692151699734552) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129206509461643) (lf 9150666034429723279432) (lf 129206509461643) (lf 129206509461643)) (node (lf 7047274535) (lf 1157559260223012968) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 108864805060676) (lf 3375385) (lf 3375385)))) (node (node (node (lf 95118293082253) (lf 3539287) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443154581) (lf 8043681222930297585694) (lf 16443154581) (lf 16443154581)) (node (lf 7718232147) (lf 1157540562082611208) (lf 7718232147) (lf 7718232147)) (node (lf 7584194665) (lf 7748515293456293724172) (lf 7584194665) (lf 7584194665))) (node (node (lf 3691192343) (lf 878288798419763216) (lf 3691192343) (lf 3691192343)) (node (lf 1564735) (lf 9371909854331165917228) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 1157560354097512468) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077785) (lf 108861583835156) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 34636696870927) (lf 1144052856904466556) (lf 34636696870927) (lf 34636696870927)) (node (lf 113263121064130) (lf 9150548930943806783542) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087583) (lf 17248600134) (lf 6376087583) (lf 6376087583)) (node (lf 8523800671) (lf 891803990382428198) (lf 8523800671) (lf 8523800671))) (node (node (lf 32438747504683) (lf 9372062965723380514840) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114897932) (lf 9371927886321861476428) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282196226605860044840) (lf 81372987424776) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3260711) (lf 127556905664586) (lf 3260711) (lf 3260711)))) (node (node (node (lf 87420906365067) (lf 3211625) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639543) (lf 9371927861033094037534) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400632852) (lf 88520081621004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896979) (lf 8559982882616152113166) (lf 7986896979) (lf 7986896979))) (node (node (lf 972878685320454280) (lf 927848736225869854) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325175) (lf 9297996778346138517550) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 1157516374034399258) (lf 1794139) (lf 1794139)) (node (lf 9445854496202495295672) (lf 1107976775717404694) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 999903581619609742) (lf 7379481334988652527632) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 99135754527527676485877768) (lf 9371873833230728282170) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114587295) (lf 1157536168062566468) (lf 17114587295) (lf 17114587295)) (node (lf 2105597) (lf 7748524314949199642662) (lf 2105597) (lf 2105597))) (node (node (lf 12684992653) (lf 8043618171436002656284) (lf 12684992653) (lf 12684992653)) (node (lf 44535523139655) (lf 9298239990318203011150) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742763) (lf 108860778528776) (lf 7315742763) (lf 7315742763)) (node (lf 3506477) (lf 137454792163436) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 110511187435657) (lf 3342661) (lf 110511187435657) (lf 110511187435657)) (node (lf 104465350049934) (lf 9372062967922403770396) (lf 104465350049934) (lf 104465350049934)) (node (lf 936862535504150670) (lf 9298276025712291807322) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13429788191944845393964) (lf 7748272099076415275020) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 114908697059469) (lf 3277173) (lf 114908697059469) (lf 114908697059469)) (node (lf 67623924883483) (lf 9150512894450206359592) (lf 67623924883483) (lf 67623924883483)) (node (lf 9003002018649834291348) (lf 1157516373229092878) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136355885252788) (lf 129751902421006) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 981871590655615114) (lf 954870335869190202) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1515681) (lf 9298140893534214635566) (lf 1515681) (lf 1515681)) (node (lf 120410684874907) (lf 11141390374) (lf 120410684874907) (lf 120410684874907)) (node (lf 1144052860663447738) (lf 1098989367538040854) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1324114369164197927) (lf 5829873772398985314328) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12175328519692063703115) (lf 8855365006862502707272) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1777825) (lf 1157552661139882058) (lf 1777825) (lf 1777825)) (node (lf 3293453) (lf 1126008766681628714) (lf 3293453) (lf 3293453)))) (node (node (node (lf 24740957921293) (lf 3342667) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686381) (lf 8043591150937750011934) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 1157502079175065608) (lf 14027448465) (lf 14027448465)) (node (lf 7584145455) (lf 9395585036) (lf 7584145455) (lf 7584145455))) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 8043618180232095678508) (lf 4094009373) (lf 4094009373)) (node (lf 135804116164807) (lf 1157562552718147598) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672215) (lf 747678904554274836) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 121506572230805) (lf 963883583041880142) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111747322053) (lf 8855419039062914973748) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853197) (lf 108860308766762) (lf 14832853197) (lf 14832853197)) (node (lf 139105067245789) (lf 127553684439066) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11342766217) (lf 9297978751853001097240) (lf 11342766217) (lf 11342766217)) (node (lf 8634004080183119200394) (lf 9372062992111659581512) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986798663) (lf 1157560360003092588) (lf 7986798663) (lf 7986798663)) (node (lf 3490073) (lf 129755526299716) (lf 3490073) (lf 3490073)))) (node (node (node (lf 774704907479523466) (lf 3440993) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11437512784544570728470) (lf 9298077834343338311710) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 981902380739748034) (lf 1157554855733985288) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 111225898279994892218925104) (lf 5682263785514463297550) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3691241495) (lf 963877532305375248) (lf 3691241495) (lf 3691241495)) (node (lf 8523341883) (lf 9150666019036560490540) (lf 8523341883) (lf 8523341883)) (node (lf 5973286937) (lf 1318934) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950812216) (lf 129752305074196) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882882575) (lf 7600743184681767469072) (lf 52228882882575) (lf 52228882882575)) (node (lf 44535120453701) (lf 9372080996614564446262) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523604047) (lf 17248698450) (lf 8523604047) (lf 8523604047)) (node (lf 140204578889919) (lf 108862791794726) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1342130966965370923) (lf 6862900449926877265948) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 121509793849541) (lf 9298276018015710412876) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803241) (lf 84671522357256) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424553) (lf 137452510462026) (lf 3424553) (lf 3424553)))) (node (node (node (lf 113810124955787) (lf 3178861) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120639529) (lf 9372062969021915398174) (lf 8120639529) (lf 8120639529)) (node (lf 121510330785989) (lf 882794047046451212) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329415253) (lf 7305658328797149446158) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 32437673631771) (lf 900827139132686376) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 9150485876150976970798) (lf 516153) (lf 516153)) (node (lf 67626341195851) (lf 17248239642) (lf 67626341195851) (lf 67626341195851)) (node (lf 69827377979451) (lf 129749620178966) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270361) (lf 9371756716550672252944) (lf 270361) (lf 270361)) (node (lf 128106595147973) (lf 8855419042361449857082) (lf 128106595147973) (lf 128106595147973)) (node (lf 761937) (lf 1044942876494856260) (lf 761937) (lf 761937)) (node (lf 3219847) (lf 9224281855247157641254) (lf 3219847) (lf 3219847))) (node (node (lf 1062952877965025420) (lf 7822338307344378200092) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5302214727) (lf 9371909876321398472788) (lf 5302214727) (lf 5302214727)) (node (lf 8255266891) (lf 129751499767816) (lf 8255266891) (lf 8255266891)) (node (lf 3522871) (lf 7748524331441874059332) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 109961364504713) (lf 3260743) (lf 109961364504713) (lf 109961364504713)) (node (lf 3288703017) (lf 7527046288075924013086) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 9372063014101892137072) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091597) (lf 81373255860236) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7674638256168252850312) (lf 3375481) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 104466222637210) (lf 9298140890235679752232) (lf 104466222637210) (lf 104466222637210)) (node (lf 52232641470487) (lf 1157532865903755278) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827109511283) (lf 7305793436785970806798) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1286173) (lf 927851487487967304) (lf 1286173) (lf 1286173)) (node (lf 2105505) (lf 9372026949020989390894) (lf 2105505) (lf 2105505)) (node (lf 8191345281055680184474) (lf 909818394999078950) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1144052309766652090) (lf 7453232287984164061210) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 11678318759) (lf 9371648634557661675544) (lf 11678318759) (lf 11678318759)) (node (lf 120410416455883) (lf 8043744296414825070664) (lf 120410416455883) (lf 120410416455883)) (node (lf 942183) (lf 1157560357721391178) (lf 942183) (lf 942183)) (node (lf 3244303) (lf 1107996566926999594) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1207006483456327693) (lf 3227987) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1482805) (lf 9297978755151535980574) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 1157509775756574728) (lf 16174948553) (lf 16174948553)) (node (lf 8523669583) (lf 108861046964236) (lf 8523669583) (lf 8523669583))) (node (node (lf 117110136316053) (lf 3506557) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107373) (lf 7600977387255553949740) (lf 12685107373) (lf 12685107373)) (node (lf 1108007568621101266) (lf 10805739540) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139654621749430) (lf 91269397528596) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 8117288054694580748428) (lf 1135023667417153620) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 116561924366530) (lf 9372080995515052818484) (lf 116561924366530) (lf 116561924366530)) (node (lf 16980353237) (lf 141302814277674) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131196) (lf 137449289236506) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 128105521160359) (lf 7822338305145354944536) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162635) (lf 9371873843126332932172) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642343) (lf 1126035157578367094) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440925) (lf 111063962566726) (lf 3440925) (lf 3440925)))) (node (node (node (lf 918828892453732493) (lf 3539297) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 104465954168998) (lf 9298086841542593069086) (lf 104465954168998) (lf 104465954168998)) (node (lf 1744981) (lf 1125988426656464904) (lf 1744981) (lf 1744981)) (node (lf 1153054011597586608) (lf 78068144324622) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 13745439023113) (lf 963877532842246168) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341871) (lf 9372080991117006307372) (lf 8523341871) (lf 8523341871)) (node (lf 16711885015) (lf 141300532297750) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554777) (lf 9076689878363098628116) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86441664369572614550765582) (lf 6346391609265000529936) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729796874311) (lf 9371846811632964010042) (lf 57729796874311) (lf 57729796874311)) (node (lf 14967070927) (lf 17248977012) (lf 14967070927) (lf 14967070927)) (node (lf 1153061709118423230) (lf 129753513033766) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 59926403964941) (lf 8043537106642709839900) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 8855401038958056620110) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355549880488) (lf 9127149576) (lf 136355549880488) (lf 136355549880488)) (node (lf 3162411) (lf 135254024044626) (lf 3162411) (lf 3162411)))) (node (node (node (lf 927828394321764490) (lf 3211631) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416639129) (lf 8855220874082240544808) (lf 12416639129) (lf 12416639129)) (node (lf 117112149942421) (lf 945844441829752844) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 9529802766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738724379) (lf 900827139535339566) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056817) (lf 8855355985369596788782) (lf 1056817) (lf 1056817)) (node (lf 67626072694811) (lf 1157533966220705818) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243696219) (lf 14093533206) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1319065) (lf 7600959357463881646096) (lf 1319065) (lf 1319065)) (node (lf 128106595147913) (lf 9150666026733141884986) (lf 128106595147913) (lf 128106595147913)) (node (lf 106390194915959185433296928) (lf 1157560357318737988) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3416479) (lf 9224317884044176670758) (lf 3416479) (lf 3416479))) (node (node (lf 3154468903) (lf 9371864809538799108124) (lf 3154468903) (lf 3154468903)) (node (lf 5302214671) (lf 9298276022413756923988) (lf 5302214671) (lf 5302214671)) (node (lf 15906726091) (lf 7305793433487435923464) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 8560235114981610897478) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1122313) (lf 3506497) (lf 9224480037820018114642) (lf 1122313)) (node (lf 97318524477583) (lf 9371909845535072895004) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 9298239994716249522262) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930637) (lf 8560199052099731406856) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9346855575561) (lf 3408241) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416524441) (lf 9371783751342576058408) (lf 12416524441) (lf 12416524441)) (node (lf 121510330671253) (lf 1157560353560641548) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028053) (lf 1107963581577904142) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102814874558603) (lf 900827140072210486) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564833) (lf 8855364992568851546158) (lf 1564833) (lf 1564833)) (node (lf 138003542139035) (lf 1157552657918656538) (lf 138003542139035) (lf 138003542139035)) (node (lf 114248065300118170422165562) (lf 16778215446) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1474728) (lf 9298086833846011674640) (lf 1474728) (lf 1474728)) (node (lf 128106595131529) (lf 9372080998813587701818) (lf 128106595131529) (lf 128106595131529)) (node (lf 1826977) (lf 1157552660871446598) (lf 1826977) (lf 1826977)) (node (lf 3383707) (lf 14093533226) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10403029131) (lf 3490121) (lf 10403029131) (lf 10403029131)) (node (lf 7583703057) (lf 9371720695450234617886) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 141300398063649) (lf 5436448785) (lf 5436448785)) (node (lf 1135039063399415980) (lf 7305604284502109274124) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 221207) (lf 3506553) (lf 221207) (lf 221207)) (node (lf 137451705688218) (lf 7600842279266732589100) (lf 137451705688218) (lf 137451705688218)) (node (lf 65426780905495) (lf 1157540562485264398) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440148023) (lf 8560181040999756775438) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 51129237069837) (lf 1135017070347386952) (lf 51129237069837) (lf 51129237069837)) (node (lf 1728707) (lf 7527172400960118521908) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 1157559255793827878) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366077) (lf 1098962979258712090) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57727112241161) (lf 9297870665461944008728) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206375243915) (lf 9150566955237920948296) (lf 129206375243915) (lf 129206375243915)) (node (lf 860263) (lf 1157560358258262098) (lf 860263) (lf 860263)) (node (lf 3457297) (lf 1126029657402867754) (lf 3457297) (lf 3457297)))) (node (node (node (lf 95118293049483) (lf 3490133) (lf 95118293049483) (lf 95118293049483)) (node (lf 16443187381) (lf 9297996769550045495326) (lf 16443187381) (lf 16443187381)) (node (lf 6107603027) (lf 891801246032773128) (lf 6107603027) (lf 6107603027)) (node (lf 13503521123394619293742) (lf 134149814779916) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 116560313417877) (lf 3539327) (lf 116560313417877) (lf 116560313417877)) (node (lf 16980091061) (lf 8855364991469339918380) (lf 16980091061) (lf 16980091061)) (node (lf 5973401673) (lf 1157552657516003348) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393817) (lf 9932455956) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 17044242358287) (lf 1144046259834699888) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468229559387799623) (lf 9150512902146787754038) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 6376087639) (lf 13154656324) (lf 6376087639) (lf 6376087639)) (node (lf 8523833463) (lf 9224317877447106904090) (lf 8523833463) (lf 8523833463))) (node (node (lf 15637881001) (lf 8855419023669752184856) (lf 15637881001) (lf 15637881001)) (node (lf 59928551661581) (lf 8855419052257054507084) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 78074452492296) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522847) (lf 135253218738246) (lf 3522847) (lf 3522847)))) (node (node (node (lf 43433863667727) (lf 3309923) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252682399910) (lf 8855419026968287068190) (lf 135252682399910) (lf 135252682399910)) (node (lf 51132995510293) (lf 141296639590412) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255348851) (lf 6125012664882062114830) (lf 8255348851) (lf 8255348851))) (node (node (lf 119307280490633) (lf 963877533110681628) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325179) (lf 7600896323561772761134) (lf 17114325179) (lf 17114325179)) (node (lf 16711885001) (lf 141303753916438) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360888) (lf 11140382742) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 999887088878043278) (lf 9371702673355143708688) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 57729259970569) (lf 8043708259921224646714) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967038111) (lf 891820489163980868) (lf 14967038111) (lf 14967038111)) (node (lf 1056889) (lf 7748515307749944885286) (lf 1056889) (lf 1056889))) (node (node (lf 11879686285) (lf 7600842270470639566876) (lf 11879686285) (lf 11879686285)) (node (lf 8707854109071898132620) (lf 9298140911126400680014) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893035) (lf 1107960283043020808) (lf 893035) (lf 893035)) (node (lf 3326251) (lf 137454523727976) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 40134926082057) (lf 3195205) (lf 40134926082057) (lf 40134926082057)) (node (lf 96768768655502) (lf 9371927859933582409756) (lf 96768768655502) (lf 96768768655502)) (node (lf 122609439662223) (lf 9150666044325327929434) (lf 122609439662223) (lf 122609439662223)) (node (lf 13429788193594314408012) (lf 639588115719241740) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 82209907429036952849055752) (lf 3506545) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34638576050203) (lf 9371846801737359360040) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002018649834406036) (lf 725164211931660302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 138555110105300) (lf 111060204470286) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 120409073901723) (lf 900827140340645946) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548449) (lf 9150548926545760272430) (lf 1548449) (lf 1548449)) (node (lf 138003676356811) (lf 1157562553523453978) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578791643) (lf 1044942872669356054) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10847144912193109426215) (lf 9372026932528314974224) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8560262142083443753096) (lf 9150503904843137646664) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1810593) (lf 1157560357452955718) (lf 1810593) (lf 1810593)) (node (lf 3326217) (lf 16509747242) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13624369291) (lf 3244363) (lf 13624369291) (lf 13624369291)) (node (lf 16174686383) (lf 7600842271570151194654) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 141303082745889) (lf 14027448525) (lf 14027448525)) (node (lf 8523751531) (lf 7305658327697637818380) (lf 8523751531) (lf 8523751531))) (node (node (lf 1946361877) (lf 3277179) (lf 1946361877) (lf 1946361877)) (node (lf 8389107771) (lf 9371756731943835041836) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415303) (lf 1157554856136638478) (lf 135804250415303) (lf 135804250415303)) (node (lf 113039213253971786519593014) (lf 9002956941965119864846) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 85837127663781805736230924) (lf 981896882039767116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 178125984563269) (lf 8855364995867386429492) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241755165) (lf 1318954) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672121417788) (lf 108861986488346) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10920940896786848227336) (lf 7600842268271616311320) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 129207314768011) (lf 9298239987019668127816) (lf 129207314768011) (lf 129207314768011)) (node (lf 974951) (lf 1157560359734657128) (lf 974951) (lf 974951)) (node (lf 3408153) (lf 111063828348996) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112710479126669) (lf 3318163) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098981675520925844) (lf 9371846796239801221150) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 7718264915) (lf 1044923633363648520) (lf 7718264915) (lf 7718264915)) (node (lf 7584194641) (lf 7748524300655548481548) (lf 7584194641) (lf 7584194641))) (node (node (lf 30238650343447) (lf 878294295977984016) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 8855419034664868462636) (lf 4228341815) (lf 4228341815)) (node (lf 8120901717) (lf 1157562553120800788) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 111060607123476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 52228882915343) (lf 5829855753602429288464) (lf 52228882915343) (lf 52228882915343)) (node (lf 117661167575234) (lf 9371909859828724056118) (lf 117661167575234) (lf 117661167575234)) (node (lf 6376054863) (lf 13557309514) (lf 6376054863) (lf 6376054863)) (node (lf 8523800639) (lf 1062940778772643878) (lf 8523800639) (lf 8523800639))) (node (node (lf 10994736881380318609451) (lf 9372080980121890029592) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 114912724082885) (lf 9150666036628746534988) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282160193960348811304) (lf 9126985736) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3309863) (lf 129755928952906) (lf 3309863) (lf 3309863)))) (node (node (node (lf 96216999387275) (lf 3228009) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825639449) (lf 9150666011339979096094) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400518164) (lf 141296639754252) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8255332435) (lf 9002704740385986658318) (lf 8255332435) (lf 8255332435))) (node (node (lf 7969822190145161560200) (lf 963877533244899358) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819226783) (lf 9371783754641110941742) (lf 12819226783) (lf 12819226783)) (node (lf 67626206978123) (lf 88521021145114) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 1125991174495322134) (lf 2056315) (lf 2056315))) (node (node (lf 1318945) (lf 7600842263873569800208) (lf 1318945) (lf 1318945)) (node (lf 99135754527527676485861384) (lf 8043735281518988918842) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 778333) (lf 945863679390810145) (lf 778333) (lf 778333)) (node (lf 2105593) (lf 9002902911963730853926) (lf 2105593) (lf 2105593))) (node (node (lf 15906349229) (lf 9297996768450533867548) (lf 15906349229) (lf 15906349229)) (node (lf 5436465227) (lf 9372026966613175435342) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 111059801817096) (lf 1007723) (lf 1007723)) (node (lf 3391797) (lf 135256305746036) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 110512261177481) (lf 3162439) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719401) (lf 9372080982320913285148) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378728590) (lf 9372063002007264231514) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057873069) (lf 8559928838321111941132) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114908697043081) (lf 3211639) (lf 114908697043081) (lf 114908697043081)) (node (lf 11585104751533025091610) (lf 9371873823335123632168) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1761367) (lf 141296773971982) (lf 1761367) (lf 1761367)) (node (lf 138554908508340) (lf 134149948997646) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 981886983952629915) (lf 963877535123947578) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105529) (lf 9371927869829187059758) (lf 2105529) (lf 2105529)) (node (lf 138003407855771) (lf 17248337958) (lf 138003407855771) (lf 138003407855771)) (node (lf 1144052860663316666) (lf 1126015363751493654) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 100617059377319) (lf 6715317487938654404632) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486246156383649867) (lf 9150512912042392404040) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 2105553) (lf 1157554860163170378) (lf 2105553) (lf 2105553)) (node (lf 3326221) (lf 1044946171204288554) (lf 3326221) (lf 3326221)))) (node (node (node (lf 42333143965709) (lf 3391821) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879653521) (lf 7379517371482252951582) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 1157503178686709768) (lf 14027432137) (lf 14027432137)) (node (lf 8523751503) (lf 891789696731267084) (lf 8523751503) (lf 8523751503))) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 9371783753541599313964) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068487) (lf 747686058761961492) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672183) (lf 9932292116) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 121506572230797) (lf 963886881576763476) (lf 121506572230797) (lf 121506572230797)) (node (lf 954875284611965122) (lf 9371927873127721943092) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16980353243) (lf 141300532297770) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245757) (lf 129752707727386) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15637749927) (lf 9371765728147973521432) (lf 15637749927) (lf 15637749927)) (node (lf 8634058123378647646346) (lf 9372081006510169096264) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986798631) (lf 1157562559026380908) (lf 7986798631) (lf 7986798631)) (node (lf 3522841) (lf 134153572876356) (lf 3522841) (lf 3522841)))) (node (node (node (lf 918820095555379338) (lf 3473761) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93696104730989123407757334) (lf 9371864810638310735902) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117661972979906) (lf 1157559253780561928) (lf 117661972979906) (lf 117661972979906)) (node (lf 132507057856721) (lf 81373390077966) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838725143) (lf 878304192119652376) (lf 5838725143) (lf 5838725143)) (node (lf 4228309039) (lf 9372026947921477763116) (lf 4228309039) (lf 4228309039)) (node (lf 8120901657) (lf 1056790) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445145505848) (lf 134150351650836) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52231030431767) (lf 9371630615761105649680) (lf 52231030431767) (lf 52231030431767)) (node (lf 48933166964805) (lf 8043681238323460374586) (lf 48933166964805) (lf 48933166964805)) (node (lf 6375989279) (lf 17248878696) (lf 6375989279) (lf 6375989279)) (node (lf 140204578693311) (lf 111061815083046) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1417261) (lf 7526983236581629083676) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 9372062994310682837068) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789159081) (lf 7305604282303086018568) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457321) (lf 127557442535506) (lf 3457321) (lf 3457321)))) (node (node (node (lf 113811198697611) (lf 3244397) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639513) (lf 9372080983420424912926) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206611) (lf 1157532865769537548) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 7748380186566983991310) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859676187) (lf 954870334661230632) (lf 50029859676187) (lf 50029859676187)) (node (lf 499761) (lf 9371846805035894243374) (lf 499761) (lf 499761)) (node (lf 52232909840411) (lf 882790193923629082) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732068443) (lf 13153894422) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 270353) (lf 9371765723749927010320) (lf 270353) (lf 270353)) (node (lf 110514274869385) (lf 9150566947541339553850) (lf 110514274869385) (lf 110514274869385)) (node (lf 729169) (lf 1157552660737228868) (lf 729169) (lf 729169)) (node (lf 3252619) (lf 8560235097389424853030) (lf 3252619) (lf 3252619))) (node (node (lf 1433647) (lf 8043699236229295472668) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 9371927890719907987540) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266859) (lf 134149546344456) (lf 8255266859) (lf 8255266859)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 109962438246537) (lf 3293511) (lf 109962438246537) (lf 109962438246537)) (node (lf 3288702993) (lf 7600833264370896437278) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 9372081028500401651824) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091565) (lf 9395421196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674638256168252833928) (lf 3408249) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 9371927866530652176424) (lf 137451705696443) (lf 137451705696443)) (node (lf 65426781003847) (lf 891801246435426318) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440377399) (lf 7748515294555805351950) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 15944730714125) (lf 954873085252239432) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445588753034933305504) (lf 9372062977818008420398) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9224371956933029675162) (lf 1157536166049300518) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 7748380193164053757978) (lf 2072701) (lf 2072701))) (node (node (lf 12215189671) (lf 6420178589958019465240) (lf 12215189671) (lf 12215189671)) (node (lf 129206509478091) (lf 9150548940839411433544) (lf 129206509478091) (lf 129206509478091)) (node (lf 942187) (lf 1157562556744679498) (lf 942187) (lf 942187)) (node (lf 3293455) (lf 1126010965704917034) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1207006484530069517) (lf 3277139) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1387141674337476628) (lf 9371765731446508404766) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14027399313) (lf 1157516372826439688) (lf 14027399313) (lf 14027399313)) (node (lf 8523669551) (lf 111060070252556) (lf 8523669551) (lf 8523669551))) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107357) (lf 8043699245025388494892) (lf 12685107357) (lf 12685107357)) (node (lf 1108004270019068102) (lf 1157532866306408468) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1144050661371592886) (lf 7231871355800711905300) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8117414157133615939732) (lf 981902379597906006) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 8043618185729653817398) (lf 1630279) (lf 1630279)) (node (lf 14832803997) (lf 141303082745898) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345000124) (lf 7305793443383040573466) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128104447402121) (lf 9371864807339775852568) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710789) (lf 9298113888429124780108) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129454243913) (lf 1157562559697469558) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473693) (lf 115462009143366) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 1107989974287311014) (lf 9371873817837565493278) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327135158341) (lf 1157562552315494408) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011597390000) (lf 9529638926) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 84628054252200188107210772) (lf 1135014318682636312) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341855) (lf 7600878309163263246382) (lf 8523341855) (lf 8523341855)) (node (lf 14564384921) (lf 111061479538710) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456473) (lf 747682203089190934) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 105014032031887) (lf 7379409277394614468624) (lf 105014032031887) (lf 105014032031887)) (node (lf 44535120453641) (lf 8043699252721969889338) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114587355) (lf 17248993398) (lf 17114587355) (lf 17114587355)) (node (lf 1153061708849987774) (lf 134151559610406) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 11068316686594672508940) (lf 6862963500321660567580) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 130306960629957) (lf 9150548944137946316878) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957033337000) (lf 882780298319052808) (lf 131957033337000) (lf 131957033337000)) (node (lf 3195179) (lf 137453047332946) (lf 3195179) (lf 3195179)))) (node (node (node (lf 927837190414786698) (lf 3244399) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622839) (lf 9150368779262130241576) (lf 16711622839) (lf 16711622839)) (node (lf 134704470319253) (lf 1157540562351046668) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936103172250681428) (lf 882783596853936142) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3959676955) (lf 927848737299611694) (lf 3959676955) (lf 3959676955)) (node (lf 96718788214909369626001440) (lf 9150503890549486485550) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072629275) (lf 909815645750247450) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243696187) (lf 15570108438) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 1319057) (lf 8043681215233716191248) (lf 1319057) (lf 1319057)) (node (lf 128107132035269) (lf 9298239979323086733370) (lf 128107132035269) (lf 128107132035269)) (node (lf 1827037) (lf 1157562556342026308) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 9003056034351061729318) (lf 3449251) (lf 3449251))) (node (node (lf 4228243499) (lf 9371873816738053865500) (lf 4228243499) (lf 4228243499)) (node (lf 5302181903) (lf 9372062998708729348180) (lf 5302181903) (lf 5302181903)) (node (lf 16846250187) (lf 7453367386077380771848) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 9076843028238220197958) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 22541666230281) (lf 3522881) (lf 9224480056511715786868) (lf 22541666230281)) (node (lf 105015105872015) (lf 8855419025868775440412) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439695047) (lf 9372026971011221946454) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727060930605) (lf 8707773004689676255240) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361882121) (lf 3441009) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622825) (lf 7527172394363048755240) (lf 16711622825) (lf 16711622825)) (node (lf 134704470204565) (lf 1157562552583929868) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028021) (lf 1125977980355821582) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407060603019) (lf 963877534855512118) (lf 120407060603019) (lf 120407060603019)) (node (lf 2105535) (lf 9150512897748741242926) (lf 2105535) (lf 2105535)) (node (lf 122610245066955) (lf 1157554856941944858) (lf 122610245066955) (lf 122610245066955)) (node (lf 114248139087094465260372026) (lf 891820483057057814) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 1474732) (lf 9371873810140984098832) (lf 1474732) (lf 1474732)) (node (lf 8560262142083443769540) (lf 7822338331533634011208) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1810649) (lf 1062958374515998790) (lf 1810649) (lf 1810649)) (node (lf 3178761) (lf 15570108458) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13624254603) (lf 3539273) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 6715398556030482104350) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 141300532297761) (lf 7583965257) (lf 7583965257)) (node (lf 1080994218401956012) (lf 8559982881516640485388) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 679959) (lf 3187075) (lf 679959) (lf 679959)) (node (lf 4094124085) (lf 8855220876281263800364) (lf 4094124085) (lf 4094124085)) (node (lf 103367511432038939215052822) (lf 1044923633766301710) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975260759) (lf 8560199055398266290190) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 51129237020685) (lf 1144024269602144328) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 9371846808334429126708) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 1157560355305472038) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419804) (lf 1107970178647670810) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57728185999369) (lf 9371657641756916432920) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314800843) (lf 9298140907827865796680) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986815079) (lf 1157562557281550418) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 1108019656671526954) (lf 3490065) (lf 3490065)))) (node (node (node (lf 112710479093899) (lf 3539285) (lf 112710479093899) (lf 112710479093899)) (node (lf 12685058197) (lf 9371783745845017919518) (lf 12685058197) (lf 12685058197)) (node (lf 63228026216531) (lf 1157533965012746248) (lf 63228026216531) (lf 63228026216531)) (node (lf 13503584173789402480686) (lf 135249326424076) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 954862087519273109) (lf 878285499884830736) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12684992669) (lf 9371873825534146887724) (lf 12684992669) (lf 12684992669)) (node (lf 8120901719) (lf 1157554856539291668) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295513) (lf 945837291111530516) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 34636696870935) (lf 1135043458626453624) (lf 34636696870935) (lf 34636696870935)) (node (lf 118211393167559) (lf 9371873831031705026614) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087631) (lf 17248583748) (lf 6376087631) (lf 6376087631)) (node (lf 8523833439) (lf 11140415526) (lf 8523833439) (lf 8523833439))) (node (node (lf 15637749897) (lf 9150666008041444212760) (lf 15637749897) (lf 15637749897)) (node (lf 100344827939109294114947140) (lf 9150566957436944203852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500509225) (lf 7231763262812585050120) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 137452242026566) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1216014783430656015) (lf 3342691) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825655849) (lf 9150566932148176764958) (lf 3825655849) (lf 3825655849)) (node (lf 64327135043605) (lf 1157509776025010188) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 84671925010446) (lf 7852679251) (lf 7852679251))) (node (node (lf 828750302635262088) (lf 1135014318951071772) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819292335) (lf 7896044228741662457902) (lf 12819292335) (lf 12819292335)) (node (lf 14564270233) (lf 141304022384662) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812229816) (lf 891803990382395414) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 999903581619609754) (lf 7527046280379342618640) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 57730333745161) (lf 8855364999165921312826) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114587343) (lf 891820487016497220) (lf 17114587343) (lf 17114587343)) (node (lf 1056881) (lf 9002893904764476096550) (lf 1056881) (lf 1056881))) (node (node (lf 15906250925) (lf 9371729701549977747484) (lf 15906250925) (lf 15906250925)) (node (lf 8707854109071898083468) (lf 9371927887421373104206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8255283307) (lf 1125974681820938248) (lf 8255283307) (lf 8255283307)) (node (lf 3391789) (lf 134156257230956) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1188989886728896521) (lf 3227973) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 104465417232526) (lf 9150666010240467468316) (lf 104465417232526) (lf 104465417232526)) (node (lf 999913480378728646) (lf 9298239996915272777818) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 13429788193594314407980) (lf 78074720927756) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 79724190736521) (lf 3539313) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624193450027) (lf 9371864816135868874792) (lf 67624193450027) (lf 67624193450027)) (node (lf 9002984002601856041108) (lf 1157509776159227918) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 138555110105268) (lf 115458251046926) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 120409073868939) (lf 918841538850160698) (lf 120409073868939) (lf 120409073868939)) (node (lf 2105533) (lf 9371909855430677545006) (lf 2105533) (lf 2105533)) (node (lf 138003676356763) (lf 91270269976614) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578791611) (lf 1044946171204288534) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1324114368627277863) (lf 9372062961325334003728) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 1663051) (lf 9298077857433082495048) (lf 1663051) (lf 1663051)) (node (lf 1777873) (lf 1157562556476244038) (lf 1777873) (lf 1777873)) (node (lf 3178765) (lf 16778215466) (lf 3178765) (lf 3178765)))) (node (node (node (lf 909811796654784651) (lf 3260747) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11879686313) (lf 8043564129339985739806) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 141303619682337) (lf 14027448521) (lf 14027448521)) (node (lf 8523751527) (lf 7748380185467472363532) (lf 8523751527) (lf 8523751527))) (node (node (lf 5704491029) (lf 3309947) (lf 5704491029) (lf 5704491029)) (node (lf 4094074909) (lf 9371765739143089799212) (lf 4094074909) (lf 4094074909)) (node (lf 122609976631495) (lf 1157559254183215118) (lf 122609976631495) (lf 122609976631495)) (node (lf 113038991888536552793096246) (lf 9224434964440348983310) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 86322065875085) (lf 1135019269370642508) (lf 86322065875085) (lf 86322065875085)) (node (lf 178126521434181) (lf 9371873829932193398836) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369885) (lf 2105386) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792886373586534460) (lf 111061009776666) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11879653543) (lf 7379517368183718068248) (lf 11879653543) (lf 11879653543)) (node (lf 8634058124478226456770) (lf 9372026963314640552008) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 843847) (lf 1157562558757945448) (lf 843847) (lf 843847)) (node (lf 3424537) (lf 115461874925636) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112711552868493) (lf 3375457) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 8043699237328807100446) (lf 1499191) (lf 1499191)) (node (lf 12470512453668972429395) (lf 1157552656710696968) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7584161841) (lf 8560181039900245147660) (lf 7584161841) (lf 7584161841))) (node (node (lf 47830836387863) (lf 878301992559493136) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 9298140892434703007788) (lf 4228341807) (lf 4228341807)) (node (lf 5973385241) (lf 17247322134) (lf 5973385241) (lf 5973385241)) (node (lf 66528305946681) (lf 115458653700116) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 52231030431771) (lf 6420151563962208682000) (lf 52231030431771) (lf 52231030431771)) (node (lf 117661570228418) (lf 9372026953419035902006) (lf 117661570228418) (lf 117661570228418)) (node (lf 8523604055) (lf 17248632906) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186634616894) (lf 1107976775717437478) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1342130966160048171) (lf 6346391615862070296604) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 130306155323595) (lf 9298239989218691383372) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282196222757367775272) (lf 891787497707847688) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3326247) (lf 134153975529546) (lf 3326247) (lf 3326247)))) (node (node (node (lf 113809185431691) (lf 3309929) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120639541) (lf 9298239963929923944478) (lf 8120639541) (lf 8120639541)) (node (lf 119311307530437) (lf 10805673996) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 91268994875406) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 981891931754414110) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 7600959373956556062766) (lf 17114325167) (lf 17114325167)) (node (lf 52232909905995) (lf 141297579278362) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827377979507) (lf 344086) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 270367) (lf 8855220860888101011472) (lf 270367) (lf 270367)) (node (lf 114912455614661) (lf 8855392020763685584954) (lf 114912455614661) (lf 114912455614661)) (node (lf 778329) (lf 945863682545041476) (lf 778329) (lf 778329)) (node (lf 2105585) (lf 9076689888258703278118) (lf 2105585) (lf 2105585))) (node (node (lf 15906218125) (lf 9371783744745506291740) (lf 15906218125) (lf 15906218125)) (node (lf 44535523139599) (lf 9372062995410194464846) (lf 44535523139599) (lf 44535523139599)) (node (lf 876619) (lf 115457848393736) (lf 876619) (lf 876619)) (node (lf 3424565) (lf 137455329034356) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 110512261243017) (lf 3211591) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719377) (lf 8043537107742221467678) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378695822) (lf 9372081016405773746266) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104127639725) (lf 8707502790911056789516) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001394393243) (lf 8855419032465845207080) (lf 138001394393243) (lf 138001394393243)) (node (lf 65426915254355) (lf 10805690382) (lf 65426915254355) (lf 65426915254355)) (node (lf 1135043461982617780) (lf 135249460641806) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 981886983818403978) (lf 981891933633462330) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1450145) (lf 9150666020136072118318) (lf 1450145) (lf 1450145)) (node (lf 138003407790235) (lf 1157532867514368038) (lf 138003407790235) (lf 138003407790235)) (node (lf 9372081034554964132026) (lf 91269800181786) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 100067236446375) (lf 7526974227183351070744) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486246157188956235) (lf 9371873840927309676616) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1712289) (lf 1157559258209747018) (lf 1712289) (lf 1712289)) (node (lf 3162383) (lf 1062960569982205994) (lf 3162383) (lf 3162383)))) (node (node (node (lf 42334217707533) (lf 3457357) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686377) (lf 7600878300367170224158) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 1157506477221642248) (lf 16174948557) (lf 16174948557)) (node (lf 8523751471) (lf 1107962482066276364) (lf 8523751471) (lf 8523751471))) (node (node (lf 99516339658901) (lf 3441021) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107741) (lf 7527172396562072010796) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061571270) (lf 1157516373631746068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775308983) (lf 6125012668180596998164) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 121508719730837) (lf 981901280086278228) (lf 121508719730837) (lf 121508719730837)) (node (lf 112163609419970) (lf 9372026952319524274228) (lf 112163609419970) (lf 112163609419970)) (node (lf 14832853149) (lf 141300800765994) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180221) (lf 134150754304026) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 128104984289447) (lf 8043618169236979400728) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058124478159274122) (lf 8855365009061525962828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 6912794663) (lf 1157560360539963508) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 135253084520516) (lf 3375389) (lf 3375389)))) (node (node (node (lf 918828891648401546) (lf 3490145) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135802102669479) (lf 8043708244528061857822) (lf 135802102669479) (lf 135802102669479)) (node (lf 119860996235458) (lf 1107974028146950152) (lf 119860996235458) (lf 119860996235458)) (node (lf 132507057856689) (lf 7305577264003856629774) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 47832447049751) (lf 900827138058944536) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 9298276000423524368428) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 2105366) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955257345633878072) (lf 135249863294996) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86441664369572614550798358) (lf 5829873768000938803216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729259987013) (lf 9150485882748046737466) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523603999) (lf 17248911468) (lf 8523603999) (lf 8523603999)) (node (lf 1153061709118619870) (lf 115459861659686) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 59926672416811) (lf 8043492070646436053020) (lf 59926672416811) (lf 59926672416811)) (node (lf 112713566560397) (lf 9372081008709192351820) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835670185) (lf 91268592222216) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506473) (lf 129756465823826) (lf 3506473) (lf 3506473)))) (node (node (node (lf 113811198828687) (lf 3309933) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639157) (lf 7379481348182792060968) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785941) (lf 1157533965281181708) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867061) (lf 8560036925811680657422) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3959660571) (lf 1135014319756378152) (lf 3959660571) (lf 3959660571)) (node (lf 499745) (lf 7600977388355065577518) (lf 499745) (lf 499745)) (node (lf 67626072694859) (lf 882790198017556506) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732068411) (lf 13288128534) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1319071) (lf 8043618164838932889616) (lf 1319071) (lf 1319071)) (node (lf 128107132035271) (lf 9298140900131284402234) (lf 128107132035271) (lf 128107132035271)) (node (lf 1056857) (lf 1157554859760517188) (lf 1056857) (lf 1056857)) (node (lf 3318163) (lf 9002956955159259398182) (lf 3318163) (lf 3318163))) (node (node (lf 3288719403) (lf 8855355975473992138780) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 9298239993616737894484) (lf 6375989323) (lf 6375989323)) (node (lf 7181262891) (lf 135249057988616) (lf 7181262891) (lf 7181262891)) (node (lf 3440955) (lf 8560235113882099269700) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 109962438312073) (lf 3342663) (lf 109962438312073) (lf 109962438312073)) (node (lf 7583703085) (lf 8043555122140730982430) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 9372081032898448162936) (lf 7583965263) (lf 7583965263)) (node (lf 132507057627309) (lf 891789696731103244) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 188437) (lf 3424633) (lf 188437) (lf 188437)) (node (lf 1126004373065261210) (lf 9372026945722454507560) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 47834326425623) (lf 1157533965415399438) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511271) (lf 8560172033800502018062) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 33537051025429) (lf 963880284506996808) (lf 33537051025429) (lf 33537051025429)) (node (lf 1614019) (lf 9372080992216517935150) (lf 1614019) (lf 1614019)) (node (lf 9224371956933029609626) (lf 1157552658723962918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 9224119719063502241818) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12215238823) (lf 7379409281792660979736) (lf 12215238823) (lf 12215238823)) (node (lf 113813212455051) (lf 9298122893429356281928) (lf 113813212455051) (lf 113813212455051)) (node (lf 194621209395302) (lf 1157552661676752978) (lf 194621209395302) (lf 194621209395302)) (node (lf 3326223) (lf 1126015363751493674) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1207006484530167821) (lf 3293523) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1387172460931514421) (lf 7600896314765679738910) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16174948497) (lf 141296371318792) (lf 16174948497) (lf 16174948497)) (node (lf 8523472943) (lf 115458116829196) (lf 8523472943) (lf 8523472943))) (node (node (lf 98966516727957) (lf 3359103) (lf 98966516727957) (lf 98966516727957)) (node (lf 16980091067) (lf 9150503889449974857772) (lf 16980091067) (lf 16980091067)) (node (lf 1108007568621101254) (lf 1157533965818052628) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136356019486902) (lf 7748380189865518874644) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 8117414157133615939724) (lf 1135024766928781398) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504854519879) (lf 9371846809433940754486) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16980353229) (lf 141303619682346) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513899808129212) (lf 8560172040397571784730) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11879653513) (lf 9298086838244058185752) (lf 11879653513) (lf 11879653513)) (node (lf 42336231399437) (lf 9371900864724097204300) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755017) (lf 630578717441228808) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490077) (lf 127556637229126) (lf 3490077) (lf 3490077)))) (node (node (node (lf 25840603766799) (lf 3195235) (lf 25840603766799) (lf 25840603766799)) (node (lf 135252682408119) (lf 8043735266125826129950) (lf 135252682408119) (lf 135252682408119)) (node (lf 46734814781461) (lf 639588115115261964) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011328954544) (lf 891790796242731022) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 84628054252200188107210760) (lf 878304192388087836) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325111) (lf 7896026214343152943150) (lf 12819325111) (lf 12819325111)) (node (lf 14564368585) (lf 141302814277654) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456441) (lf 10334978070) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 122608365592731) (lf 7526983229984559317008) (lf 122608365592731) (lf 122608365592731)) (node (lf 48933166964745) (lf 8855355991966666555450) (lf 48933166964745) (lf 48933166964745)) (node (lf 14967070879) (lf 16778535034) (lf 14967070879) (lf 14967070879)) (node (lf 2105473) (lf 135251071254566) (lf 2105473) (lf 2105473))) (node (node (lf 11068532865974057410602) (lf 7527046286976412385308) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 130305886822541) (lf 9298122896727891165262) (lf 130305886822541) (lf 130305886822541)) (node (lf 136355079848104) (lf 891787497708011528) (lf 136355079848104) (lf 136355079848104)) (node (lf 3244331) (lf 129757942218856) (lf 3244331) (lf 3244331)))) (node (node (node (lf 927837191354318991) (lf 3285391) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622761) (lf 9371765736944066543656) (lf 12416622761) (lf 12416622761)) (node (lf 119311307415701) (lf 1157552656979132428) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724936103172250681396) (lf 891790796242894862) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 6107160603) (lf 954870335063883822) (lf 6107160603) (lf 6107160603)) (node (lf 1564861) (lf 9298077843139431333934) (lf 1564861) (lf 1564861)) (node (lf 121510733439179) (lf 1157536165243994138) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243499579) (lf 15838576662) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12148121769) (lf 9371846788543219826704) (lf 12148121769) (lf 12148121769)) (node (lf 114912455598217) (lf 9372026955618059157562) (lf 114912455598217) (lf 114912455598217)) (node (lf 1827033) (lf 1157536168196784198) (lf 1827033) (lf 1827033)) (node (lf 3482023) (lf 13153894442) (lf 3482023) (lf 3482023))) (node (node (lf 3154468879) (lf 9298113862040845713436) (lf 3154468879) (lf 3154468879)) (node (lf 6375989263) (lf 9372081013107238862932) (lf 6375989263) (lf 6375989263)) (node (lf 137454793089226) (lf 7748515291257270468616) (lf 137454793089226) (lf 137454793089226)) (node (lf 3408193) (lf 9224434997425697816650) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p32827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27a436b9147023a227c30386050efa2abc5a087a307ce013c4ba9155844a454e215808ca2a30894329514f89fa36428a6c2250856194a8a5c2b10e5d45264f480510281451e15b852f0dae1cbc44e9145916a22ca8a1c4d5228303a44da513fa03a074289ec59506360c64027809ca2771db43b785da902321344085123a2461da448585a2a26f228445b51218ed61da45a9876d16a22d2433a876f169e170459f85c314fe005c0bf80c322411ed63c187b4a2530ccc3465123a26e0c541879129224644e6337824ca267332c3618cc4a24744cc2fd9037224544ce89491370bf618043b4876d16a21dbc5a7876b16a61d7c2ca858b06360c3c0a089e90a5e0adc39788b30ef62214890868d2266441c3158b4102fe108c53f82230b86194a894d1370ed21db45a8876b16a62c8434786772252448289bc6010ed21db45a8876b16a61d7c05591371642061c33b82b104de18641208b410fde14ac3be88b70e5d44de89891290bf61da43b68b510ede2d3c3b58b530b2a356c33a8b492266441c315817f14fe176c89ac5c31aa944ce3b4876d16a21dbc5a78b3f0bb217046aa51318eda1dac125868ea25f03ec896c6f91a1944a689480ab006218043b4876d16a21dbc5a7876b16a607bc5578187043e0ad40f187e90efe1ef46ad8675169202ec05e89b513d205cc895c52f025944a601886010ed21db45a8876f169e1dac5a9875f0b22162c0f78aaf0c56087c15a81e307be1fa4249877f169222e433a85270e5d449e19691258b3e202c453885ca2471da43b78b4f0b2a160c18c8307041e10545718639168d44866648769061e162c18d814113d2447c05689b4a23f164418d831501d144761f98d8ea2371dbc3b68bc70c0a303288ccda1014e338288bc025000541761df905c8f0f229c3c351158ed61da4388851520f5444e014800293c314dc083813e93bb277415682a913c127764ee82b513d90b563b284c70a8a15ea135c4c70eca09ac16a86a505fa1b548778800869f0c841a74c75886a31d2888d0ed0259443e183858302d144360828002a1cf15ec873846c909f15ec3a788bf109d442e19284b8a2131fb4120499d80c601844ce4c7586660e22246c4df0919292618f842f0ab6441452485990736137c19d4c7398e631d418e5107866614e41f146618ede1982882c5310a660cea881c9a100be26b2880c7ff05f9406e2cf901b039d43ee32585a50c89292621790fb0b3128ae524806300c228aa524ca4900be2bba87fc31f067143f63df82950f021fe287dc371082143e61908002a1ef17fc2d150f5804a014a879c78310b543c60ca825aa1df1df444f50ed8af61ee445a8850a1d722d43f350e982f21504028813ea1cf214445a884090af1e0442b857aa1cb14ac30581e307961fac41cc859107122fe46088bea1c722d43f650e189ca1ba286fc5f90c5143762eb86eaa17742ec3f450db8bf2189a86cc17b217e164418e50d7825a09043dd90d591421fba073c17b01cd058e0bb8162a1a7137c21a90d186660e3265bc5f90b4532d665a8cb70639433e29f8740a19b34bc696831c9a1f343c688831ca1970b7c14d50c98486431e0d88184a18702fc86180c4a1670c7c85950c5850a430e27190bea18305ec27380eaa17f05ec07547998f3222a441548af909a22ba841c59f2106063a85ec069093620623cdd0151055126e44b879a8933126c24c857a8feb23043fa434986420d2285dc88b0f7942e645a87b8a16f0bf4444888b100542d63b187670c1d42ce23d8456a163225c45547db8fb621ce4538872a15f41641cb50ad8ee221cc30650ab8496061a854c76f0ed61da45f8863717d5429e3b58aa915fd42960fd8201192920763b7876b0ed22c7c58d860516011f7e426881c8eeb21843ba87dea14707d40e947e583f2074a3bcc7790fc942863f2832d0ef2204a84fc5f7213b0e6482c81d2a13741441a0509983261f3e3bc87cea12f1f3c1a28779103d42564548798a11b0fd484650938b6e1dbc3b685d90bb60d440d08341031e424640e884d0f99423e1a88357066e35ea846c5e920c341842cf482d912e20b2845c5e50b3d422619183d7067520fe426883ea10f167c431883d90fe20f2842c59f21071f1c454885ea10308040c9507f87e6363283ec357068141ee6799079814a335a83bc76d0ed20c54183825b0d7541d623c868ca0e7229c3c7507188f60312837c5e920db1ddc1cb506ba03220b2834c76d0ed611f43465067804601f2832c6a91639418e3528beea0c3219481fd05707312aa63b7876b207e2aa282fc30f060e0a6a82ec39720b7412419650598fc6415e4268830a0ab0ef41cb47779062167c3bb8864a0a70d14828d02d1055413e1de904d872e412e19890499052411e453880aa08b1db43b484b30d71410e011808f00f941060d0818ea07f1dbc3b586090c162c62554caa90c0a2a9a81ec3f30c8940ee3ee87730f8e063a81cc11d007d40de2d090358046000a819c3bd066140c62cf8345205f217c816c8a9102d1f7e3ef81d0a057167c80d81d2a053225c3ef50278eea4096430859ea047362c1f98d96a04312e435c501f8c12182c607501d8b3e406e3ef9019912e218280bc7dd202b22a43e350139aa6199c6ad501183f617c40e9500f83f6064a806c1fb1a75402e1f98398a01316542c88347070d) (ReplayFast.packedGroup 6 0x2cfc268876f169e109c88487d90062014402789e912ea08948a987a10f461e943bd877d0efe1ee43d7880310aa055406f47d9a2121da43b68b510ed62d4c5a38677164233844da82750ede2d3c34b8b3f0b82134421391230b2a162c1f3832702fe0db453f8827044606b43c187d8968f1da43b68b5119c226d413a8a3d0ede2d3c34b8b3f0b82134421391230ed62d4c3af85950b1636c436b860511462d043bf882322120db45a3832707cd44263b48ce1136a1a5c59f8005001244f44ba4ce192161da43b78b4f0eda2d4434b8b3f0b8213443b58b530ebe338488f80ab01762c84158826f0dae22743bd910899c3242c3b4876d16a21dac5a9867716922c825a6c1c7030528f651e876d0ede1a5c2ec4b498176447a5a3c0310ed21dbc5a7876d16a21a5c59f85c109a2109c3af82750dae227c3be8b4702e61e8c4f4804b12ea08940464b4780621da43b78b4f0eda2d4434b8b3f0b8213443b58b530ebe451c5a3860512ea013c5a04a3d8cde1da43b78b4f0eda2d4434b8b3f0b821344891876b16a616542c58da90c0e18145578b41147a0f9c018804f00a225d44f48b4704e609bc53f817f164128f63b4876f169e1dac5a991230eda2d4434b8b3f0b8236a43028b410c0e2abc337890b09a2164418d8315090e28f4018804f00a225d44f48b4704ea450251ec7690ede2d3c3b68b510d2e2cfc2e08cc50ed62d4c8918da90c0e2abc2c8858b06360c54187814113d245043b4876f169e1db45a88697167e1704268875f04ea02c436b8b21114605fc3bf8a7f0faa088c00681ac92171da434b890b06721dac3b48b5316921dbc5a78697167e448c48585950b1628f48908b40947b18141948d768d7b40d404d46978ed21a5c5a086bd000a165418d8319147a02748a18974947b2d343b4876f169e1dac5a9869716821814891831b004a008c8878d07195a28f40a28ce08d2f448c3b4890b0b2a162c8a487690ede2d3c34b8a7f0d7a00143b58b530b220c548ab8607155e44f44ba800722d1455e3b5876916a61db45a88b490cea448c8af8db08d2f1a5c89191571b6216542c5915f066645741f3515f8eda1dac346515da24616542c5833307c2009c5a6515b81b633828abd1230ed21db45a8876b16a6242c2ca858b0cea2d248a4c33322411a5e8918769121616542c5869722430f841f38c2d804e000a5a6c7691216000a5a3c76b0ed22d4c15b852f0ede2d3c215822502ea1db45a8875f06361b5c44e889f0ef61df43dc87a310a604ac044857b01de053402e910f14791a5e3b4876f169e1dac5a98607155e45ac35e80050eda2d443af85910b160c6c18a830f064e0ccc5a48675099a149c34b85b90dae22743bd884108da02ac07689b50166452234bc76b0ed22d4c1998b490eda2d4433a876f169e181c557817f0d2e192c6d546bda2461da43b68b510ede2d3c3b58b530b2a164461685b90b8629fc35e8c53071a181c3028aaf168205fc1998b210d2e19dc62a46bd8ed21dbc5a7876d16a230b42e18a7f0b72448c3b58b530ebe45748ad8017002a26d44ba817309aa10ac8908b410a5618148a18031011a1e843d187a50ef61df43bf88350f5e21541e583c901be15ec19383f7168e40245a686bd094636ca8a1c7690ede2d3c3b58b530c0a448c18c830f190200dc0f98aaea2431da43b78b4f0eda2d4461685c314fe00544ba8017136a456c8ae9123121616542c5831b061e450c1f383e50666455c8908aaf006627a409f9159805a000a890c7690ede2d3c3b68b510b8629fc3b5912102fe1a5a8abc76b0ed22d4c3b68b51169219d4891876f169e320464186070d2e05fc55751438ed21dbc5a7842b0eda2d4426a8173121600c404687a10f461e943bd877d0efe1ee43d7880310aa037c0aa89e9008e000a0aac76b0ed22d4c3af858306360c1c29782b70af604ac17e815501de059c51e4c2da2461da43b68b510ede2d3c3b58b530b2a16442c5831b062a30b43038605155e2d048b5915f22b20f9c018804f00a225d44f48175044a14bc15b91530f421dec3dc812b025a02ac8a19156a2d71da43b68b510b220c5413a915b22d342fc4da51678092000a8afc7690eda2d445a4876b16a619d48af868d18a9457e3b4876d16a22d24266876b16a619d43af86d711461dfc3ea889f0efa1e8c3b78b4f185a18145a08607155e448c2ca858b22ba454c1f383851b5606b434b817f14fd454e018804f12ea05d48a94c2da2461da43b68b510ede2d3c3b58b530ebe314c6d4837b070a45748af88870efa227c8ad8c2d169219d426686d6985b1da43b68b512246314c8ad8da906f60e143b78b4f22ba457c443877d0fa635dc6c4835108b630b426384d5136a005c53f81ab0b6e45961a19163865e45868238814a2b709cc13a8a7f002e26d2616d12318a636a41bd83850ed21dbc5a7915d22be221c3be889f0f5e30b43b68b510ed62d4c3af85910b161b5c36a866f0cee456c2498b2101be02ec4da515fa2461da43b78b4f0ebe16542c585830ca6108c20f842b16822d1c4ba83e7011e105a8aec223044a29fc00a8974a2b71a6489187690b22160c6d4837b1b1212fc2528b4ca2b3448c3b4876f169e1dac5a983331682181462983851b51455e07791230ed21db45a8876f169e1dac5a9875f0b2a16442c5831b061e02ac249813d0cde)) (q (ReplayFast.packedGroup 6 0x313a561c76d0ed61da460f86a518152a3e3b587690b060c1c18d816b14ea1db460f875f0b2a16441c38ca91aea361466f8bb502a60d542bd86d721de214a53fc60915b5295658f863917e126063b78769130128f62e0890b1aea27ee1ac8d8493d309d48a349bd8ede1db42f087691836272454f8baf0b8e003462749818c0a182c56a49318ede1db42ca859107121762451c385066d20763b7876d037a176a40bc7830f511ffe0038c4e8ee70514654420384061db43b785db0ee51dd6817859e8ee71db43b48bd50ede2f441018b20847f1c4c2cf828b0ee9080e10180310ed21db45ea876b17ae1dbc5e8875f0ee62e4426884270b821f1c561817f165619dc158826f0dae08fc44e47c7843e181c53f4773840600c43b4876b17ae1dbc5e887c7000a00544c08175044a10ac04687a10ef61f9c3b98b2b02fe2b0c30389e88ee71da43e38017137a00544c0876d17aa1dac5eb86770ee51f1e1018b010ed21db45ea876b17ae1dbc5e8859106360c543e386770cea2cac5df817f1586181c62987d1017a1ffa3e8c59506360c6402d80590046026a3e3c20300621db43b48bd50ed62f5c2ca859106360c6418a87c71302026c011881713f6016429782b702fe2cac137881d015602c43e8481d82e2435a40bc31b04062c043b4876b17ae1dbc5e88591062a012c56186071b62314c0c3824b0fff03b4663915b13791f1e1018b010ed21dac5eb876f17a2162c18d830f01061f1c0bf8ac300b6015c30380251b62092c09e47c78ede1da45e8842b044a05d410180310eda2f543b58bd70ebe164418d831516560ac41378773137a03b405582410fda1fbc3bd877d0f421ffc3dd808905fa1f1c89589fa8f8f01743b6876b0ed20c6c09780b9221e1a4452a814b1a111dce3b482030b160c6c1878773015602c44fd813d004a1f1a11fc77b0fda08fa3e3c7691262000a3b9c76d0ed22f5426a826f0ed62f5c158876f17a210ac1128175040600c43af858306360c1c12087ed0ef61e843d687ff0112037417e805d02a205ac52a420396021db43b48bd50ed62f5c3b78bd10b22162c18d8315061e080c2e085c317222a3c13589810ee605d43e3817f16560ac440b814113f6207407689bd0162192c663481d84de001400b89bd09aa02c4070824121c61eb240bc76d0ed22f54137876b17ae0ac43b78bd10b862a3c2e08b91160224c405582410fda1dec3d68817000a005c4de84d501c1205e2dc85950b220e3419d84870c9636c23e3c7730ed21db45ea876f17a2080c2e08b910b862a3c135898116021dac5eb858b06360c3c5618607190236c401989fb215605023b9c7690eda2f543b78bd1040617045c885c3151e09ac4c08b010ed62f5c2c5831b061e19dc33a8b2b177e05fc5618a3d13f602f40a0426b8b2a0c6c18c80150139080e580876d0ed22f543b58bd70ede2f442c5831b061e09ac59582030f8e05fc3b98ac313f6181c0a08db1017a19d45df47c796020c6418781f30305080e6aa86030ed209ac595876d17aa1dbc2c5831b061e19bc125814113f61dcc54785e104e61da43b58bd7061e162c18d814113f60adc29781710b220c543e389810406001400387d181da26f2101c76f0ed22f4421582230ed62f5c3af8319060e06b43e887d30ef61df445987a310021cbc04582fd00ba080c108881c8f8f1dbc3b48bd104461db45ea875f0b2a0c6c18c809d000a004c0d689bd0faa13543bf88a30dad1dce3b4826b16563554580876b17ae1dbc5e8859506360c640bf81c71586027451e89808c071dbc3b681b50bb509ae580876d0ed22f543b58bd7047619dc135868f1b6109ae3b6876b04761a3c3b4876f17a21dac5eb86030eda2f5413782b10cee35543af8b4f047e1fb43f7877b0efa227445b86d70da215c439586690b3e217c3b988170f8e21743b8880b0eda1da45ea876b17ae19dc61782b11aaa1dbc5e8859506360c642ed85d90342071c0da8351013a34944c0818f03220894196826b1af20d0c1b98d8a969f1dbc3b685db036a16c46924b478b3e41ac1ca4b018eda1da45ea876f17a21dac3158b0102fe176c590d135151d2c065a3876b0ede1da4498876d17aa2f5c2ca831b06322cac3ec86771906188c0c285f90bf636e45908b010366027462a8981010a444c6574b019a7e1da418c8307041634940fd8b00968f1dac3b7876917a216542c18319060e188c2fd9037041e1054580863917752d063dc88b50f592cfe3bf888896431bb43b4876b17ae162c2c1830f060e0a8428f8b630df22f2a557c319061e000c0bf801d008207ca51ec11b03aa181c019805b190125d63b7876d1b56071c2f0490b988e310c1ab8c4e90471b5c1b688a31043222c41147d98eda1dac34746978082000a0aac76f0eda1dac3b4875f0b22162c5a98b4f16a21a5c59f842709a217044858a3d19c226d40b9827502aa2abc10f86070ca6221c3be87af104225d407087d906d925d659080310ed233844da8697167e165418d8319000a002404e897496431da43b78b4f0d2e2cfc213876d16a217043b58b5302aa2abc303875f043e29fe32988850ef61f9c4f4c2b503c505563b4876f169e1db45a88697167e1704891876b16a62d1c33b8b2102aa2d043028da90ede1db40bf85e08fb30c9c055849282ab1da43b68b5119c226d413a81730d2e) (ReplayFast.packedGroup 6 0x1db43b485950b061ffc6d8435f8eda1da42c5858306c231dc6c08d7f010a327c00180290a3633ec27c8c1485630c643b687690ede306c2ca859107162ecc18d809d131e08940ba842701561d7c2c585831b0a313c6cf8c7f0ca60d7c0428009110a222465489cb0ef61dfc05d80b90f7221540018b39142600a4158852f0252146c2bd84f118291b562e28b2a85f30c7c2ca859105aa0e2c19b83d50b06103c89882d50b2a16441c5831f06720c6418d833707be027436a83d50ede1db43b4831505f207243e18837175e18e457a819512160fcc6c586c30d763632485c76d0ed2365c36186bb1b3520de3b787690b8226343ff876f0ed2362c623867700122cdc05d89c88fff0d841f98c488f8736141f98d928dab1dbc3b48b9717da261c2e08c4f1b56002433b89c101762cba17cc5950b220e2c3b482f71b0a313c6c983f3172e2a54005898685ab1dbc3b685d9063e02dc3b7876d0ed61da42ca85910b16160c16a8bfd18ea11ec10186230bf217ec207851917de30541c88d7f1b3a364427d83fd19fe444c65142d58b7202dc3b787690ebe16542c8831b06320c5416a82f916020f7c63a809d17f22fcc4c4842b044a194c443877d113e1ffc36a82750f851b563af85910b061b523ffc7690b220c5426a87c3a17e270a3c2c67704de11a42b886d685f316e4193831f22621dbc3b6876b0b2a162c2c1831b06320ee4315833b0c4611ec2fc85fb081e176c28c878f0f0a1dec44282f90f8602740bf86030ffe19dc6c58d971a7e34940fd83f321251ffe3b787690ebe25cc8a88b368f8714ac05587690ebe16442c18031079620dc3bf87bd117211a43b884b9166202f45024771856e04b217cc5950b06103c3b787690ebe0be46138c290ca60fcc5f642d5816e16e4193831f0ede1db43b585950b22162c2c1831b06321dc463a847b040618ac311852b0bf217ec20785db0a321e3c3c2877b10a2221416a869701390b56263876f0ed21d7c16a854d0af605d417c865313190b565f3898702ea0b523c2c78f0a561da43af8835116611a43c283c7072205fc597478f8ede1da4211841b17d91e163b4817f16691dc624a831f01561dbc3b587690ebe16542c5858306360c645fc833b07aa0f7c04e898902ea10ac1128653110a22243bd877f0f72215416a8bf508aa146428d85f90e2603bc0848a010a5e0adc09444698cee452a16ac52105a90fae4fd890b1ad20d846ba40b7816e19d422d915f1ab50bde3b7876905ee17045c842f78ede1da45a78bae85a3170c3ff410b8f5e228442940b7816e1db43b489490216310c29380ab0b2a162c18d82d114260adc00182f714e611a41f583e30092010c87a8023221d11a605585950b16160c18d8307000a1dc40b3802d07c50bde3b687690b2a162c18d831908d200143b883e3005a0bdc1cf802b191e2fbc04c8061131d1dc63b4876d0ede306c0188049008604b456c898f0f7a087c215808d0cf71dfc3d244698ed21db43b78c1b0ebe16542c8858b0b060e245d984cb084e0fac1f1803100464444208855517dd0fae3b687690b2216541c48bb3005a0bdc67c8cfb06b230ea17bc0ef0eda1da418d83a30056305488780f514e50b463b68769129216542c5831b061e000c02383e3005a04fa05bc76d0ed205c40b98a13139628f405b8c2f0cf62ce2085cc4308b61db43b4859506360c6418f83df06720bdc085817302ea272c4c780130139042e3b6876905ee0c7c22d833918860f7c1ea8527015616542c8858306360c5418783eb0ade130c2678c09139641ec07784b9217e004c22b8003131e042c4f0810f005229cc5098b8308220b4415b812917de1edc03087850f8605621f8c8c10f850fae3b6876905ee1dbc60d8c4307aa0c9c18f85270ebe16542c183eb07e211a43b8857a88d3310c18f832707aa0bdc1f584690eda1da42ca85830f1e30540858a730aaa36c62078bee8217042c001478f8eda1da42ca85830a8e152c5f78a73082201cc00144698a4e02ac3b687690ebe162c2c1878f182a146c28f84410dda11a4396913710851e3e3b687690b060c6c183854b02ce29ca3b8c41f08562fbc4c7841100de000a1f8c52701561db43b4875f0b22162c2c188510ef6210445984690e5a11043768519182a110c25c8c0887d71db43b4830f056e0ab415a8a1317062b6488690e885ef116c62183df07aa0c9c1dc852701561db43b5875f0cea1334236884110861dec3be8851116e1cbc39382f7056e0ad4346875f1b16365c64185f307d60e5441487710f1e00fa1f5c3eb07e215ea621c45b1886338618f833a988744c43b5876f0c56080c3b687690b2a160c31185fb081e338433a867b17de2ce46d88c431ad20fcc6b54db18ede1db40bf85da99c316542c1840f0ed216446c58d791a7e365c19483f3172e0e1c1c4881d1a4a07ec84946d58daa1a6425f4c438eda1da42ca8591064e0ca41c38bb297ab03845a0812c912b22a444a4bd1836606125e5c76d0ed21aea5dfc025221d29fe18a830704b527ee485836513f526063b7876b0ed2260453f8c1c977708ec3474b918b8e2a7a5b1d03508292d466bd83bd1b352d3e2e18a8c947b1db43b580b9016e1a424dcc5950b220e343b7876d0ed227244e58a3d13712cae0058c4e96431dac3b4876d183e1dbc60e85950b220e345da85c10012))) (q (q (ReplayFast.packedGroup 6 0x17ec4b98493064e0dd42078bed0f1e0f1c1e58391006a30444c6851f222602624b9c6ed0ed61da43b78c1d056e14bc0b8858b0b060c3c18380ab02520a740778b7f0a3e2622420c76f0ed21dac60e876d18360adc3d6877b116614bc3af87e70c021cbc33a8bf90e5a1bb4337806b0f7205c42c8858b061e0c1c199849301560a740948b7f0526333a3f3c06b0f5a1dec420876b0ed21dbc60e852f13e21db460d85950b22162c18d83150fce0f9c193833317f219d4266846d0fdb02ac05980e913911f9e10189f118ca1dc64f8876f0ed20c64187803903e62b52035c7ad0ef622cc3b587690ede307415b852f13e225143b68c1b0ebe16542c58baf00d62fe433a872f0c020ce41f38203065226046bc869102fe1dc20eec6010b2a162c18c830f005a07cc1f28981040501ae3b4876f00d602ac3b881dd166e02c488f89c88ee31dbc3b4876d18360bdc2f08cde83bb01ac05584690f5a1dec45987e70ed61da43b78c1d056e14bc4a2875f02fe06cc56a81dd0fda19bc39789810ee2080a3f6c76f0ed225142c8858b09260cdc3b8c771000507763b587690ede307415b89f10b2a0c6c18c8099131a00cc10e8c6903ba25cc63047718ed61da43b78c1d056e14bc4f8875f0b2a162c2c1830f060e00a401583e50c02189439685f90a3e0a844dc406b88d21eb43bd87ed0f721dac3b4876f183a0adc297817113e225143b68c1b0b2a0c6c18c830f060e1dc409480ef04822cdc593898d0132000c035829b15b229c2593c76f0ed2020c0198b2715a9090633b826f04812c9e0bf8b49004111a63d6877b0f721dac3b4876f183a14bc0b889f10eda306c2ca831b063202744c68b2717f22cd43378677166e2cac3b8803315aa05fc2348baf137a02ec598446993e21da43b7859506320c6c04e898d0ed6307429781710f5a1dec3dc8b350cde1db460d8677166e2cac3b8803504062c9c5fc859108d24342595c76f0ed22c9c5fc859506320c6c4f8809d131a20d43dc876b183a14bc2c8858b062a02ac59580ed092627241938333040600d42128b4f07952cd63b787690f5a1dec5938bf90b2a0c6418d89f1013a263445987b90ed6307415b852f0ebe164418a872b0e5e180459a80ab01da27240588b37165611a41c68333040600d45a7c981186605fc0038a9e96571da43b7831b062a164405580ed139202c459b8595063227c404e898d175e26f45958b3982fe00cc56a4b358dda1da43b7859506320c6c4f8809d131a1dac60e82b70a5e05c42c585830ee204a401a80ef04060f9c1998baf1662121c23d851d1b4613ec6084b318ed21dbc2ca8319063627c404e898d0b220c540768c3700122722593c7690ede165418c831b13e202744c688b310821ee43b58c1d056e14bc0b8876d18361d7c2c58675099a1cbc3008b270ee211b401a832707ce080a593c76f0ed2164418d8315015602cc5934b2b8ed21dbc2ca8319063627c404e898d0ed6307415b852f02e2164418a812d186602ac0048b2781da2722234c7690ede165418c831b13e202744c687ad0ef61ee43b58c1d056e14bc0b884690666080c01a9079025511a63b4876f0b2a0c6418d89f1013a26343d6877b11661dac60e852f0eda306c3af858b0bb63194019803515aa080c0bf83e7166e180423447ad8ed61da43b78c1d056e05c44f8876d18361d7c2ca85910b160c6c18c87ad113a2c9c59b8b2b1392135413a80df01ba001405580b3013a2fe44c6800700122a7c5d7817f15aa00cc59a838d1662124a59ac21d064e0ccc101842521c92cc633785b90dad2cae3b4876f164e2cdc3b6876b0b220c6c18a80e9121602ec3468ce2964f1da43b6876f18361eb459389c9223e1dac3b4876f183a1db460d86772262338a593c26f02e2135405880dc960303d48964ad981e62dfa546cd050d86342a539d133199106a60d48a3d8f621f5644587d4942705cc5ea4a058eda1dac83a4a0191421eba400c80105f927ee18d8023177d27c63b78769128a272e00189c3804a41ea4dccb7f13131be460849738ede1da418c830700ba07e41088b1a929305cc070808d0f5e22843d1492797f202f459b48458f022112485c76b0ed21dbc60e876d183619d433b8bf901762cda3f9c7830fe51fc646087f0911343b4095483790b21eca3ffc2190ca513c610f82b106ae0b568068d1e856334640fd8d34816f1dbc3b685950b220ac41c485d9016d087e69881fb1a2d02de2c8859505620e2489880b70ede1db43b4831b06320fac4938baf17662e6416a8dab0cee2c9c05d89b9043e2a34168897f06bf1af404e421f85620fac2c8859507121da43b68bb322620b546d58677164e1dbc3b5817f043e189216ac58b056244c42c887690b2a0e241f5876d1766249c3b7876b06320c5417b81c905aa087c3118625227a05fc0f7897f164e0f8c33b8c83010a32bc17cc02b0005087e3b480b70b221654158838917321db45d991310b0617ec2078b97043e2c9c33b9022843f1da43b78baf01561dac2ca858b017a05fc4f8862b157205c429782b707c6087c01881e321761dc216ac76d0ed22ecc17b876f0ed60c3c1838c550cee1b0c5938c5902fe2ae431286bb0bf2065461f829d15ea072c5ad42b18eda1da42ca859106360c6418f82d507160cdc19c83d507be11ec04e82f91766263c158835f188e) (ReplayFast.packedGroup 6 0x2daa1cfc58b061e0c6c09f839f0ed201ac67980fb0c722f9a039c30f060e0a6c015872f01b601743b5876900e601d4234854b142a276450689ef0df2040468640db8ed61da406d472f8ed61da42c585830a3e17e4389454b861e0c1c14d860103be05c43b587690ebe2e145bc8a470a5e0adc397854b05b203d445e81590e531e0c3e241df8ed21dec679406d80c600ac898858b061e0c6c043813f0cde0c843b7876d0ed61da42ca8583060e01b434683a50c0218ac2fc83e3220e147c1508a05069601bc039807508d2077c3bf872918f231b46338c7d039613e45bc472980d61db43b587690ebe164418d83150e5203b4019898f132225fc4aa85c109a227a23bfc76b0ed22b6c5128ad116022ad2394c59106360c54074801a83bf1da44f181df039627ba1d2c02b064216542c5831b06320f941018241130202740378d9519020d2c1df83751aed01b601591310b160c3c18d813f0ed216540cb83e5040609044c0872900de01b44f3839f80d61da431c89fc832f1dbc3b5862480c7162c187831b010e04fc3b7876b0b2a0c641838099032e00bc120839f074a083c03186250efd018e2c5830f063604fc035876b0ed2018c50a860713c5018e18d859506320264035876b0ed21eec3038991163e2fc4019806318c11eee0358769158e18e4555477f86320c1c1078595063602643b48d3d190232b40ff897113ce00cc55542418ede1dac101862b13020902394cd071902047466341df80d61dac3b48a1512b2278c4ee82250c0e1ca445c877f0fd2077a394c76b0ed228543af858b0b061cbc39485210dda147c5064781a16e194a3bec06b0eda1da45c185c315091dee07d80f314d51dc63b7876d0bb61c5e0bf87d8832f065c3ec44698ed21dc44f343c7852607420cbc319060e0c3c0f98087005e17ec3b7876b0c460e7c107876907460a6c38b824b02fe065c0cd8a7e832f162c187831b027e0c6418a8307041e065c23483c70ee24294675811d19691dc63b58769163e2c548978aec878f1da46308c6918da321c63381f905262bb2043c76f0eda1dac2ca858b0b060c6c18c830f060e07740168029013244c40a08087040609043ec862b02fe105410785db033629fc0aa83c708d200d4638446980d61da44fe863913cd0f1e035876d0ed2263c4b289710b86062c68f42418ed20c641878c8103e609044ac803912d1090601a803713c5021e01685950052457c88383210b2a160c20a834a80d70c3c4f8858b06361da43b7806b14220504898808681b717e438b40879ab60c3c4f8858b06361da43b7806b142205043b58c1d0eda306c33a8677124d01ae4f8876b0ed21dbc60e876d1836165418d8319062a0c3c183806b0482027486c898d1392021c10180351866036c0038c63153e44c46418677166e05fc063c62b13023202043c7690eda1dbc60d8319060e0c3c18a824121b227242ca831b13e202744c684690ed6307404386750cee2fe459b9107175e26f40048b391865021e043859513e211a43b4876f06320c1c187831500d6090486c89c9063602744c6811b18aa320c06d8009000e00cc6648baf153e2b54883817f018d021e2ca89f108d2162c1f183e50c021da43b6876f18360c64183830f062a01ac12090d9139209d426a831b013a26343b58c1d056e14bc0b8875f0b22160c3378a050e5e22cc3bd8851113a1b4c34c84bb180e12842518c7d1896021c2bd424188d201ac3b587690ede307415b852f13e225143b68c1b0ebe16542c8858b0b0600143f38bf90482272426a82750f0219bc1e38203220e0f941f1860108f21cbc459877b113a1b4c34c84bb180e1284252834d1b010f1e0b8876b0ed21dbc60e852f056e0f1c3b8812b13e20c64187803915aa07cc3b4876f02e21dac60e852f056e00143f38bf9078e1dc4095803915aa09044e4876d1836135413a877d01622cdc3c0866f00d61d7c18a83070c021cbc0bf88b30ef62274369869904be05540ce82511a291e063b587690ede307429782b7000a1f9c5fc83c7048227243b68c1b09aa09d43be80ab01622cdc18a830f04991dc63b4876f000a1f9c5fc824113921dac60e852f056e0f1c3b68c1b09aa09d43be80b1166e02ac18a830f22721efc3c088bb0ed21dbc3b58c1d0a5e0adc4f8875f0e5e31c44f884690b16165430083e50ee2080a3dcccff0786319a3bec1710f7109061e3876b0ed21dbc60e82b70a5e05c43b68c1b0b220c6c18a80e9017602ac59b81290f761df43f782408fcf11a43b587690ede307415b852f0eda306c3af85910b16160c18d8315060e19d426687e701de059c53880f51822147c28d86ed08821cac45b877d10861fb423547e78ed21db43b78c1b099a1dac60e867508d20adc297817113e21d7c2ca85910b160c6c18a87e7139203a405581290f761efc3be8781108622ec236872f064e0f8c1019131078a320a3f3c4cd02e209d405987b981c22d0409444698ed21dbc234802d128a000a3d6c80b06611e3e1878307053902de30080b688d31da43b7859106360c541e38469139203a448591311a1111a603587690ede0c1c2c1831b02ce032453843c7814a01ae3d6877b116620d43dc876b0ed21dbc60e82b70a5e27c44a2876d18361d7c2ca85910b16160c18d831908d201ac3f386010e5e1cb433786750dda2fe442082030c46)) (q (ReplayFast.packedGroup 6 0xcc59d8aa302fe2b6a039c76b0ed20c3c2c5831b0da206ac0a08a15000a01ac21580830dae0cf43b68c1f12961d7c5da801d0b8213440e3807306d62094001885903ba22348a641ab800a01ac215822502ea1b5c19e876b0ed21db460f8031011a1ea43d288091116216c41387b103562ed42e084d106d506ae00286d7024e1dac3b4876d183e01ac3af831b0b22162c2c1830706ea0dec2498bff099a1b542a38caf1b5635e42e18465154615ec00b89cd04ea06ac06f45478ed61da43b68c1f024e16442c5849317fe1b5423085471ae235d436190451af51b566648cbd14e611748228cc28da31dac3b4894b13961da43b5831b062a164407689cd024e01ac2c5830f02821b4450a80b301622ffc59d84930ee600cc01a8adb17ae05fc1998aa322761b523b9c3270ed61da43b68c1f00d630cc2ba8007176a2a8c199817f018d1b5e18c83070b2a160c20b820f073d1b466318c37010a322235ec3f3193d15d626a842b044a05d42e08009011a0db43d48809104d15ce00281270ed61da43b68c1f00d60c6c2ca85910b160c642ba85730856108c4c88bd701320054009804f009a00c455189cd15b6285413982b3142602cc35e422380d61dac3b48223044a2a8c00a89908a8f049c3b587690b22162c19384670a8d19e659d867917fd1af6055854789262ffa24cc211163d0e7e3b5876917e21264035426b90b21e9a0efc225085602220d5c16b02a629d2093c1270eda1dbc1cf86d10356077c2a3826b0bb5151e0e3801883bf1dac3b4830f2262162c18d81ab028228540b88127073e1b4400285b90eda307c4a585950026005c4c88aa30d1a09cc0018547006a2f5c0ef91068a8f01ac2158225011a1e9c42c87d7035906ae093839f0da2207400285b90ed61da43b68c1f129601ac18c83070062151c4e68013002e26445518175044a10ac139808d0f4e000c42c80230fae08240d590a5163d151e018839f000a049c2dc866f0ed61da43b68c1f00d61d7c0b9827509aa1b5c44f88a10f46151c8aa89908a8f1db41cf81270da21dbc00a85da8a471db435e439f8da21dac3b4876d183e19bc18d83152262164407689cd04ea049c2dc875f09aa1b5c44f88a110a605cc4a5806b0b160c3c1cf806306e61dcc1a38bf1083e1a342458451182e000c2a380250af604f42918a148ee70e7c03187690ed6252c2ca8583069e000c013802308290e7e368876b0ed20c6c18a91310b2203b44e68595071228141cf47718eda1da435c439f8b22160c25c876d0ed21ae43b58769062a0c1c1cf46d18eda049c35ec76f0bb10d7e0218002824f0c3c898858b0636049c0a0813d004a0b463b587691296000a093c7690ed644c44a5831b0b2a164418c831505a2049c076838d139a2ed459083eb13221af4031412785a21da43b58a1502e219bc3b68c1f129601ac3af85950b220c54183800506be09d426a81270b82170c5da8aa3070e0054031899100620894215808d0f4e1e9442c888b114a1ec436980df0d32000c4fd8a75019e03346058b532012098c0ca8a54893318e458f41278ed61da43b68c1f06be135413a8005142a05c4337894b0ebe1b5c45288590f66037c093800306a71dac3b489fb004a008c53a87731a09049e3b587690eda307c1af8275142a05c4337913105a235d4662894b0b2a1644031807318fe0e1c6c28127176a0d4c8898a8e86bf1dac3b491310636164418a849885a31da43b591310cde1db460f806b0ebe0c6c2c88315064e0b445da835f000a1dec13a849981d227321afc06b0ed61da43b68c1f0b82252c18d85950b220c6418a80ed189e2734004835f13210b463b4876b0ee22cec50a91310eda307c4a5806b063616542c88315093203b41c589cd00c6128c3e8817f15460b4434b899089471db43b5912889331dac3b4876d183e126413982751546005c4e6449986ea001450291310cde1dac3b4876d183e01ac3af85910b061b444e684d50932170c55180151322089421587830da61a6425b8c0b09462f5c1998bff0166330c3bf8cbe894705c42968035011a1ea43d288091116216c3d8857b0946037a3c1c06b085608943b587690eda307c26a8171113e229445088590f461ecc04680e1006a02cc5eb833317fd12663b587690eda307c36889cd09aa0dd40028a0502e244c4337806b0ebe16442c18cc51b3e1b5c059889f114a2ffc45088590666214c3d98bd701be108c29684990972302a368c375000a28140b8866f0ed61da43b68c1f00d61d7c009801713222a8c112842b0b86367c6c2877f0da2227c34688a106661e8c5eb803501191dfe3b587690b22160c34c849d096e302a3bdc4270b82134441147718eda1dac5dd439f84be0e7c5a941df8ed61da418d858b0b060c3c183802b074600b414d8169027e2e140ef8a148dab1b545da40c78ede1dac06382028e2f0c841ba8336873f1dac3b48ac3073e302a031c06321f1152e45d846990b21efa1cfc0d119c9021e0438a0d13de04044ec40878ef6291c07a8b7880e731fc682811d198901b66798d61052634ba031c66f0ed2162c18d8319061e0c1c043813f00c600ac03681f305361cbc06d80730ee20e7c23480710a9628344f789d9020233ca2a5c30f063207cc183829b0e5e1da40ef8b79148e03d468287170ef90e7e1878307053601ac3b4839f0c72) (q (ReplayFast.packedGroup 6 0x1da417b8aa090bf1d14323431b8eda1da418d48538ede1db45838b050b822bba18dc31b10a61a8c3508ade90a71da43b6831b02aa1a9458748499056191c421c8a910f5210684b8192904f36dc6d28a051af5208e433859e9017217c2cf47ef8cd235723f6c49d1aa51fa637f86f900251f9e37e86f700251f5e3d98be70de62f923e8c3b920d91f161f98d888f7f0ee41cb47bb8ae61da485486f317cd1ece3b5876916ca2dac3788b688f631dac1018b610de22d723d7c3bd19f11ea631a896f00c228c23d3caa70c6a2a923d2cc6903b634823c1c769158e1dbc562863715491dfe0ff81ce8ef707fc0e9477386ae0cb236bc637176d1b5685781d28da32acc3798ace8cf3321c1e18db48ae718fc31c806a8a8f0f0c0214523814632e2266cbc9178a181c55e44a78b3e40bc1a0404384061dbc3b58bb70c6a2aec3038bb8808327ec3b7876b160a29645f5805f1306010c0208bb70c162b1224ccaef172e18dc5c94465945625ea211c171016609c407043a5846202621cfc5ef0c8a0e541b5d05711010d4e2ae875c8677158c25b431b95c2419458642d58c86170c35640e381c6030a168c4350a661662139c68b0a761cf2111c76b05061a1c373414182f2050210fc2b70e59031e13d80c6843315f42c083e4835713642b0842f0b31049e310833a8217042c4b882191319042e1128217163503ae192847d08ad036e13a84d50af6042c06e40c789ba03a2009c0c70026008c16840c78b16165406d80c707c6004c01582d0818f004c3b5876912960c6c2c58319061e2f5c07581f315b6031c01c8a15222604fa075c06b0ed21dac5eb842301d61db460f876f06320c1c300862b0c4617ec0938991035600540e381b3176a082c2e082d5163d07760fd8d1e8357036c3b587690eda307c035876f1546176c2e181dc824f03ac002801300ba1dac3b4876d183e01ac3af831b0b160c3c0ba822501161e9c3d28859111622343d8914d0b82170c5da8aa3002e05fc4e68b3b04ea135407080ab0162050450a40eb81b61dac3b4876d183e01ac3b7831b0b2a164418c830f013a26440758bd7035607cc093838d0c462ed42fd85c103bb364c6ba83bf18fd06ae3b4876b17ae2b6c01b80c6824f16e43b4876b01d62f5c2ca8319063602744c8817501b6004c02e806b0ede1d7c1838601229a188c44686030bf6216410587a7163e077c10f83bf1a6e07ec68e40eb8b2a0c6418d809d01b6004c3b58769129616442c5830707c60f9c01580eb081201f4105834b0c060e32075c60100d61da43b5859506320c6c04e8991085608940ba80db002601743b68c1f0ebe16441838389176a17041f5914d0c0622341058859163e1e9c10f82b106b2022a06dc01300ba1dac3b4806b0ede1db43af831b0b2a16442c58319062a0c3c06d85b9016a0b440118029005604fc50a8171024e02744c8822508560774300914d111a21643d3808b03be00d45eb81ab01d603b44e6800901662ed463a8bfe83571da43b5858b00260b44014830f0636008c09f8a150b2a0c643b6876f01b600ac093809d132201ac0b8805d0ebe16e40ee8601229a223442c87a703be00cc56d803517ae02d42c881ab0bb631d40bf80c483bb16542c58319061e07cc1f282408357148c06d4127870a1762075c01305a2008c631812719921dac3b4858b00520c3c18d813f142a036c05a876d183e16542c88319062a02740768c37132227340038009006a00cc5518bb517ae2b6c63a817f0cf1036e16880db002601743b587690eda307c035831b0b2a16442c5830f004600a409f8a1502e235542e085c3176a2a8c1c58015000a088c00b8991139a10ac13a84d501161e9444587b101c202cc0588bff16760ccc0bf824081b7004c3b5876912960c6c2c58319061e0c1c81a8003005200ac09f829b170a01b406d81f30749036e39780da816b1dbc3b6807386e61762009c0b50ed21dac2ca83190636004c04d899102ea01cc05586d7067a16442c18315060e03ac0b589cd14ea00240038bb5154606ac1a38bf1073e018464580cd21e22d4a0d5c76b0ed21db460f84d504ea049c18a83071816033c2a88ce301ba1eac4608849094e1a643618ac319be2d4c3018262816b0c640098307041e30d43b4876b163e07fc61f401380e602ac3b587690eda307c0358005016a088c0d5801500262a8c4e685c304e60d4c0b984d5147a03820d5c1270ed61da43b68c1f00d60c6418381dd0b862a8c0d9836b1a4a06ac657436b8ed21dac05a876d183e01ac0ee85c31546005c4e681b3132205d436b83750ae6088c002807301560c6418386cd0d9603843d788a10f46022c1088b1f06bf08040ff8d1086a709cc0d641dd8dae02d41bd8319060e07740d9820f03350776654876b0ed20c6418381dc816b1dac3b4876d183e01ac18c8307176a17042918ca9016a00740d981dd9a3e06ae1008498816b0c6c2ca83190132148c035876b0ed21db460f8bb50b82252c001835319bd01ce36b81270ed61da43b68c1f129601ac3b7831b0b2a0c6403989910136026405a8bb50b8225d40d585d90a8d06ae1af8336816b049c3b587690eda307c035837506f600542a38aa30b8636aa039c6d7024e1dac3b4876d183e01ac18d85910b160c3c36881ab02822854039837506f6124c2a38bff1b56332464180b50b86) (ReplayFast.packedGroup 6 0x3d041de84f920d92dae14b8b6a96d309148634443893a3fd45b4859f1022415c2214b7f8872026a5b5c29906392da61e183bd1c9e2c847fa4b6789d2030a5b2c247030d2d4e0d7819a969f0ef422e832a9693021401e499d8d5e093c0ce81a10b9e172c1a88609133a0d2a5a2c24f033d110e1988443072d2d0e24a83e9069d2d063c987e296770d2c1a8832c96730b243a04b3786a22cd61f4834a96631ccc38c4b2b877a2c9e82d83949643009458fc31f00052c6e18f85a2962b1b0c40588950d5d2c3e15d81f28ca319440eb8610961b1c74324860c9603110c5534af383b60f0c3094a118d8619f430285c8933b0fa41ca498f87ea0d0c8288394916b0cfc454c395114f0d441dc8336912f0094097811691270f0c1ca489187ea0d1243fc12f018921d62438ce0903716cc40d47c78b5e263a3d4c63f0f51036e0b980da8f0b1d8c3e347658eca1e1242cc99d220521360168a108847133c2114127863e049a10fc763043d1ffe3b387fe816f02dc009482584f243c2404c76d21b904ae0b8812a825305c4094412d82e204b23a7c7610e9d1b4e3b286d2811b05d4046408982ea0222329c7670ca503860b980e081bb05cc06e40df82e6037a395c7630e551c9e3b187268e5b1d8c39647c190121f023fdc85910491e563fd87948f1b1fec3c64793909a1e4a3c5c84d0f1520d645a883490d721fc4494869912e21d23c8c8970f212196454886a8f1322a43c4485b914e224242ac8a710d1167e432859e8af7216c2bd485190aa15ea402c8510af50bf640282fc9007200c17e4aef8e8a17b42d6864695db0c7c81a415782de055a0acc16f02b1022e0ba808a82b705bc0ad487d8bda21f24a2c5fd12892b862db819286a71da41a942738ed609ca56dc76d21c10e960be83a483bf05d40ef4ad98ece453256ac31f220927860bc89e0958710d48834abb8ed6433a55ac573215102760be809c812f05f404b409b82fa026a09ec17902790cde18f8336813305f404c413b82f204ea09cc179027104fe0bc813e87670c8c1d9416b82ee05aa0b3c17702cd197e3b7865e8cbb1dbc32e465b8ede196a32cc76f0cb11156192845488a70c942294aa78bee0e5a19ac31f06690d36190834c86970c841a54457864a115a1d7c323075d0ede19183b681db05ec07640e982f603a21d8c32307610ed619183b48e831dac3a046eb8eda1baa3aec7690eb91ba63b686e88dcf1db437346e58eda1b92371c76d0dc52a962d8908082cb05dc0b2416982ee05a23adc7690eb51d663b487588eaf1da43ab473f8ed61cfa39ec76b0e791cee3b5873a91470c7c45140c782f6031a450c2c721d11f4e45087d2900f0bf42bd90f3100d1ff63fe82fc95470bf44048806954317cc2fa85e71f2d21f62f885e51f4910662cf901910f9104e10081ff1e95084e20c858108250836106830304252a7e1de832c953b19946ad49318b1616541f08ca3195a326c1de8042903b2074498431b8bde0e520aac1550ae60c6a54cc3bd1ad12a566cd849d1b21217642e859e92e3354c0538cd68eef1ddc1cc84eb152a11661928458915f17bc830415582aa1db43b4897090631db43b4806b17de17045cb47078e0e22bc4184a97939a0fcc6514a95892a40c2549d05107312a3e2c8858309712a2e3368d528f5b229c3d64a89a2c60d02542d16106591f5e3b587690e251ece3d987e90fad29f6035876f0ed629f23ebc76b0ed21f5a53fc64b1aad29f65b386f317d51eee3f487ba94f71d1403549458ed61da44a24a798eda1da42c88583204129de1ab8a7588ba0cba539c357065521063b687690d761ae4127849510811e7e3fd879e8f3b21343ce48418b6e2102538c4a50689297669a8d3b06ae34c252cca5d00be261a0aac76d0ed22964831815494b31a843548b4494ab15cc2e24a318eda1dac5d886f1174928563258d8890f71b0c35745c58ede21ec2e285c70b862e4a2e2c76f0eda2fa42e28b949423144c1db481b868a1abc40d889990fe2262456c87f115928363b7876d14f22c1c2e18b0493f701ac5f785c3152925c64b88be092171db4485487b8ede1db443d49f193d235024a2c5170e21249e3b689449217242c4938a7d0b8229da4a2c9451532170454549ef8ede1dac5828607161127a669c849d1a69279e1a289dda05a1f724e6c3fb07fa35fa4e5c3bd20dd22ce4598154939327248a78d02939313ec27b8cfe937b1db43b4806b182a170c54e49b98ede1dac0358c0f0de62dca4c8c76f0ed601ac3788bea931f0d14322898d92f62062430c6650bda1c7c8458705216221824c4c64b0c89260e3b78769093126063b5876917be2f843788bd892ff1dac3b48ba117361bc45cf497b912e21f2455c5ed0cd21d144554975a24a0cc24b7c5f309fa0e62455c707204e22aa4a2c76f0eda2e8c60685c7152d242e3b7876d12151fb63f6896f1b191fb63f6894492e72fbc583863717d125c65a186a317b925be6c084a119b525962f8902a92b341fc6cd48b3916634524a2cda5093e3392433c7df06890bde3b6876900d60bdc43385c51765249e2e185c515e5242e58b8a7b0b8e2bc2460c5730ede1da45b3863716d5218e431859e916735741288cd6913f0c641838315061e433244ec5f70ed61da45858b090de61bc484e488b87e6352a43dca911526170454448678eda))))) (q (q (q (ReplayFast.packedGroup 6 0x20b481481cf03ea07ec6088ead07720cdc1a883732012104c0548c171e31317e81290d110d220b481480250052317c0ea81db030606840da8e0b1c2b07ec8414c5f839e07d40fd8c111d5a0f0c70543698b5a4094868831f00060da40ed8bd718be384e73380a91d1d2f5e01280291c1d0da618f80030b5a4094434882d2052073c60883c306d22f5c62fc0231c4602a471f4bd78b5a40948688bd71d1e02a40518e5297af16b48128869105a40a40e78c1107723384868885d10b6202c4328e6d090e02a475543698b5a409481481cf03f600941b444978b5a192c2e486a10c810da62d6902510d220b481481cf18220f0c85a90d110ba216c40588650b3e20fc3ef83270052125c7098e151c16317c19e8368892f0f0c0148bd71c250da62d69025105a13bc405886510d240a41b4849718e943464bd882d20520fec0ff90cfa046073a736c5ad10ba216c4058865204a21a44169029039e07fc6088e6d077221d2863c1f920a942ee2eb8692a0cb0c942368bf906e6158419c833708e6419285bc495215f116c22a4cf383aa061c11d83b90c162b6e670845b0d051cce192847906720dc41b78adb0a121a34229873319e542a628a8458974b07545d250a5a102422c7054d17877a345a845c325222d42061929112a0cf410c83380910391340e7488aed1c8131f6160822706392efe2cf8811177e3fda63dcc7d18f60c72680cd031a020c7283ac6c30b9d1a2e34587188cff1b0c33f5055a04a202c81490152083073c0ea90410305406e0c181d520353cf61e183bd1c713b0622e8ec09d3708cc32e4e69a04a167c41687df04c9394644c87ca888b40942cf882d10221112712cbed073213e479e4e1f83aa0742701d0431c0538661fa83949bb3410c6ec4dd5a22e39426e7c59f10222e147128f3d17da0fa48218a9f1ba92c062cf8811204a20b45f68b0107d20d946e790431c3d2c061de8b01065538467348e9b09f241525ebc31f1c222f5c70c4e57893a0d0a70cc31f1c32384445a80a31cad384624e91171c2141ae218834aa0cb10b41f2906395da1052222c445154d3ab60da819a9d573aac5088eac953f0d9454f505b84fe0722736ce6b142239b270cc3b919c2121c0019117005238645088e14a0a7090c0c25051838a09161228184a06720a48239032874b10e41d2504987860ef4715ce2b206a39c2818caed07c940be0518eba807b076c01e5027838e0dec2ee47f78fee20ca811c3950c1219123fec3bd0b5a202c432902512f60cf43258c710b960d44268834b0ffa0fa43a58640a0430fa431f834f092a1ac2603c251180d40660e788838ef2220a5dfcbbf17d940360fd8f509e173fcc1f98a711e1540262d68f6b07e629c47744b3b877a2cea7d2cb3507313d2e22b8455095614227a0c7190e260bac1a942bf8e361c4415f87409c9f0b143a04db184fa1b9a6d1cda3073136ae1bb834a9b4713ac22b4d2f88ea115a132c3f511510986132830104c122a645483409a4b13ac1dc8aa69a2f0e5c688c4eb08ae116c1984d0588f243fa67cc37706f2142422c8457095e11d42cc4cf3895e166259dcbed0b3e0fa44088b3a99d7145422b4ce588ee115a671c47919c1335e4089057065a2cdc1ca4cbd892a32f2664c2870dcd142628085090b31331e1b98336998b11cc22b4cc388f2115265ec4eb08b12f76812859f105a20445ee4445888a0cc265cc09100a532d61a8834a933b16b419e83bd18ea40944059029105a21a44bd8865112a13bc4ce86c710a13226218865c98eb16b4812880b205220b44348895039e07440fa828b033e093c35887430c7e18dc63a839899071f7c1a14c7589d61c5438e860e98e3192c2e64c67814e3bd21b1c36321d9313e0898179026a1662625ce39222e3caa621c38521fd30ee0538ef6986f02a47964c3586a20caa619c6110c1a07643954bf3893a2fca422c32d007a1e5440948218c96202c2cf90251086415c81488690c860e5c0e9860d0e8613ac145871d0e291ff6405902510ca210c814886910a11fde3bc81ce8d470dd487f457986de0d2a236c373069508f60fd85b5204a40a40e781d903ae074c2cf883f0152217442d880b108640541e086090c161914410864307221d8422780a32106064c14a82670d461fe43fb87f5108a43543fe823d0af219fc2364c2f8d52190a613c42d066d13be27783f7073121462d6864b06d220840eb81d9034f0f040d348218b5a07f43a6864286d3192c2d681d1039e183c30882cf03ee14ac15681a78776201c42886c9104217242e581a706d1104e0e7849d082639cc5768e2d183f0f0c6084c1d9ce62bb47164c1b87e60d1260bc3f3067d30461ca86390c21302e12881929813029c7724c078b6a064a5ffd017039d2ff60fc819297f30dcc1a64bf58eea0d0a5f9cbed068a3d8a5f8c45b19c12fb61de8b4697cf449454f4be5a1fe0cdc26b85390b312f86824839497bf40a40e74bdd866211141cb4bd983f2073a5ebc3b90722338422d844e95770b1455d4bd586c20d0a5dfc3e917770d2c1a88a9e976b0e342c084ba973707545cd8ba58342060a5d0c24f034206725cdc3b90c120cdc1a885cc94230ee4670833708b60d445084b9981523cf2340c6c30d0128462d38a10972f0fd48298394972b2f440d9824903360674173831c972309e412f4b859fea) (ReplayFast.packedGroup 6 0x20c41ca8ab5105a260e37790248deb1bd437d80128f4f22d43d38aaa92170c6418a830f060e31fc63b835718e522d62b9876f0ed22b1431b8ac69153066c27848518bf60c8c2d147fd94aa242a399c76f0ed2260c2b98af10c6a2bd2363cbff031d1b161ab85448d0745841a04545950a0d02253c5a9094d13d62fd83b2888b445c04c413b827604fc16180c2888714c428f43f7858e07ca1f6ca5301e627e21b3c20d041e08a40ce42a786e243fa11ec64b0c2207664349024834f326464d859882e705cc0d385ad204a40a486881d9039e076c82a83251c5507662d6902521a221a4416832503f6076460881db1c550766192904882e716b40b9836707e60fec0ec90252052073c0ed9055183907660d38601071e41942d6817306ce0fec812880b205221940e781db1a062e6c4104173847a07fc0fd85ad204a20b4434817307e639cc5768e2d03b6307a0b9c1a7047a07642d6885d10b6167c3ef902512f621a4416902903ee07fc0fe81fb0c020e3c1cc839509d60ee41e183c10776338419b88a319c6429422d846f08e611ec1be83ed19e6074485a828b07ee06140c381c501da2ce438a87430c821814341867d054e09bc3628c5f137e05cc403854509ea22d478c43f78c0208ec72786830e2a18143a1864087db22a47b641d98b5a4094434882d03fe07ec0fa81d9072a30441f483f303aa076c7398183030e38b413f9066847b0e3c30081a720ca07fc0fd81f50b5a1bb434c9025101620b4434886503b20e546088aa707d20fdc1f686390c7e15cc0ea81db09d618340c18187214a14840d0827f047a110c22284ef20ce38c2277c6c30b95111630687631efa30cc6918c710b9622ec268885688871ccc124830502f205dc2c28ce905361d74043423d8d32324473b87330b961b0c73c41d990ba216c40588650772338c7ac8a111eb9069e0d3823d03b10da61a885dc86cf4094814882d12f6433a11ec1b51d5a07d42d6901a83b316b42cf881103b208f45f683e907e638545dd8f6a847b07642d683691c2a3d920ecc1d9077a16b422241d98b5a40944bd882d20520da40ec81cf20460fcc11e90551ec508f60ec8369064216b405490252052073c0ed8c4a83b30da480641a786d216b40d3823d06ce0ef45f683f303b2208422141d98b5a2fb41f983e9077a202c44a859f102240948688869105a07d460881db08862a7c0ec8ea31c063932221cbbf1ff50d9e11e85ad06d2069c4058865204a25ec43490291fee35bc6b6864b06ce191441083e907e60fdc4288ff30d8e32d42e443678b5a35b46b7859f0fbe3c2c0fa85ad10162254812882d033e066c12781a109de1ff41ca423d8b5a0da40d3859f102240948688869105a40a41b3823d077a2fb455383e9088620840e981031e8508f62d6880b10ca4094868897b10d240a47fb8d6f1ada3d9474e864b03f6190c3228821039e1d2c1f983b9078621440ea8e4b0d8e008c11e43678b5a0da40d3859f102240948688869105a26741b383bd17da0fa41f9844310423fea1b3c5ad204a25ec7fb8f6506ce192c0fd903c933b16b41b481a70b3e204481290d110d220b4814833d06420d9c1de8bed07d2110c41081cf03b63752221c3bd03ea07ec6088e751eea076c54f8dd91c5d0d9e2d6880b10ca4094868897b10d240a47fb8d6f1ada3d9474e864b03f600a43228821039e0fdc1dc83c310a2075472586c7047b015c2e5808f034a37fa0ecc4ef03ea2d120d3c369047a069c2d6902521a220b40ec81db06ce110c1ca8aa707e613e47088b851b9e07d441044438b5a167c3ef9025105a26741de8442933b16b45eb8e2486cf07640ed85ad204a43444bd882d06420d9c81183e9069e1254054899d1042389c81a8e6a933b0ef479f8cf519ee26721b3c5ad10162254812882d03ea066c0cf81a1049e13bc1ca860906cd13be2d6902086cf0ef42d6902512f620b41cc864109f21d8479f8cf50ff907662d69025105a167c3ef88692052073c60883bd03b20d9c221c3f317310d9e712839914e213e477041d98b5a4094434882d2052073c60883bd101621944bd8c75092a0d3c1a683e906a20e6424b84f91e7d069e11e83690b5a40944bd882d06ce30bc0d3902307e6394c1de8faa834f0d9c61781d903b6075c2d6880b10ca167c3ef9025105a07d40fe81a7072a0fcc31f8fab168a16b44058895204a434435884a108862c0474541a789de16b40cd81a10366069c5ebc49d18350d9e5f981db064216b481290d117ad069e2d683bd0c12359c7fa8d631bf631c41b381a6985f16b48128869105a40a40e78c751822127425083bd1e0d2fce2d6880b10ca4094434882d2052073c63a81f518221254250819b077a0d340d0835118e23c3211ec5ad101640543768bf31c4207ec0c9823d01522084799423d8b5a409481481fb039e25ec1de8609185e08f2710c0a91e2d2fce1b48e2117e5394e4108fbe9c4316b470ac1fb20a92fce2d68e1517e60fcc7a94bf38b3e1f7c5f68bf31ec538562d6902521a20c8470a81db17af2f5c0014e158b5a40948688869105a40a40e790491821382e1f9839498bf159c207441382ba081c040436986d216b481290d1063e000c62f841303aa076c0c181a1036a382c70a8e2f004639d2705c0a91c2a38840118e64882716b418f800318be40942cf87df10d2)) (q (ReplayFast.packedGroup 6 0x415c41187790ede1dac5a3839907721fa470f862a8f4f226443147a38c7a18cc03547a18bde17b46ce47718de62c4a3b2cd3f03fe32ba35ecd430e8a3502327cdaf0e8a36b2316c62d0c5e167a213c5a720e90f2e40588650b9d032e4e6864e816f02dc30180ca85630fcc2f781fd8b5e064684d8394819702dc3b7876d0bb221441e58427070a07f42ed81a106a216542c1840f0d7a0ac42d787650ee207ec1a08c3f102a207c3c387cf002206440658cce8ee316bc2f7876f0ed60c6418a830f060e343c6348c3d0682205440c8787205220b4007839507320ee401b84eb0c4607442fc87bb1a511d9615880b70ede1db42ec83510bb606840fe83cb10a2109c1c286bd0b2a160c2078319062a0c3c18390931a1e227458b8d28856302dc3b7876d0bb20d442ed81a103fa0f2c4288427070a1af42ca8583081e2c5c15846bd8bde1dbc3b5857307e634d468c8c4718ee16c40c787cd0f921e2c82b9029001e073c0e981d5006e189455385f90fd24472352c3fb0d79193e1af909289e307fc0fd8c92856334d4158889d1b1d109e3b6876f0bb617642ca8591038e0e221e5c76d0ede02dc2ed85d9038e1dbc3b585950b220e241ef81ef0c5507f605b885103f90db63b787690f4d07f669b85f11afe16bc3b6876f0bb606842ec83510ed616542c88603038e34741c481fb031e1f343e487df20520d0c24a81f70c560ccc3b88455152907de0ea81ce816f13c418f85a3016e214469b85950b06103c18783070bf207f430c81f7116a072c14e88c083ef214405b85f91b3a34dc2f88d930b4a16542c1840f0ede1dac0fb873310a626742e0806b15562c620fbc8510b2a160c20784f1016e07f430c81830bf2367469b85f11b26169418f859107160ccc00a81f722be01f46cb80290cca33fc8128293153d07f642884f1016e17e46ce8d370be2364c2d28d7f0b2a160c207876f0eda1dac3b485910c56075419b8351071607f40cd8d1d03f628340e7899d0fba40b480a83430326125435286b91b3507f63b7876b0c5634dc2f885a5034205fc0d987d91a3a365c0fd8665210507de6ce8d371afe328c54b81ff0ec902de278831f0bde02dc1fd857307e6327c0018d3510a2162c2c1830f060e00a467d81f7223a147c15084fd05262ba20fbc9bf1a6902de278831f196e02da085c1b3033502de1b684f10b2a16442c18851081e02dc399838b063e1db43b481f71a76350c08581fd13f5042e6a187330ed2160c1838015002e07f4085805d02d62962085c76f0ed2042c55a8005061e0c1c64a904300fa1e8c01482cf054223020fecab50ede0c3c18386370de229f42138be283ef0db40fd85950b0621442078ab50b2202dc399838b0bde2a14278876d0ed207dc0cd81dd1a522d144fd41f783fe07dc0fe85950b0621442078ab5000a17bc19386010ed2005400b864f168a01ac4c387a3085600c41ef808b04061e84295883507951e8e3b687690ebe162c187806b17de261c4e081750856022c13a84d50f4609ac50082fd01c20adc055814113f9193e0028b3886db13c42ca85910b06214420780b70e660e2c00285ef063e1dbc3b6876b0ed21d7c5858b0516122c1c1b68a0d0c9e005400b896d135a05d413a84d5162e1d943fd8ae5055a0b4c17e883701be027c07047fb9a860c7c187830705160a840e9910d0fc6279488b9057190e00d41ca47658ed62c243b48b0b061e0c1c37986f115ca2c0c213c2a1021f043c001436d8b2a160c428840f0bde0db205bc5ef10a216542c1840f06a22bec1f980b710a60db669d889d137e36ba05bcafb07e613c419385950b06214420787fd1a7607740cd80b7162e2c0205bcd3b03ee07f46158ab50c021db43b4875f0b220c5421386370ffe2fbc446888f110a221c26887fb228a43bc1b68765000a2cbc05b817f01da2b1c4e082b504ea2a8a580cdaf061e0c1c58047fd8b2a160c428840f156a2bec1f983510bde2a1427887fd06c220c458b8b39168b1bbc37890609673350c62e81fb036634a258ec3b9168d2c5e18f8cb695f70d4454284f1063e16542c18851081e361457d8853106218dc65b830f060e363c580c29d14f92bee69a85ef0ede1dac2b9899d0b8201ac58c89bf1b1e2aae37786f320552a7e81481d2937f1dbc3b585f90c4618941dc81d51556073a4cec5730ede1db43b48b170c6a2c72278c5950b0621442078591070e1ccc27888a99b2635fc1ab8d6a89e32a143b7876b133a0ee44df83f309e235d44548daf0bf2188a278c5910b2a0e1c2c18851081e1ccc1f587fd09e2214a4dfc5910b2a0e1c2c18851081e1ccc1f58d851ad226fc42983bf07f6242c8218c9e950b16bc2d28d84933b16442ca83870b062144207873314ba17c41f5876b0ed2267452a85f9150a410c54f8aab15eb074c145871295571dac3b487e320ae2a9c2758710953f16442ca83870b062144207873314ba162c0ff89bf034e0d5c6544a858b2a21443b7876b0b160f8c3114a559b1e35f41ab8dae933b16442ca83870b062144207873314ba0fac3b7858b133a22a44df889d07f6327c82183e30406284631a8afa937f16442ca83870b0621442078d850ffa1ccc1f584f1836613c2454c5910b2a0e1c2c18851081e1ccc52e83eb07e60d5c44e81dd036622a24cec5910b2a0e1c3998a5d0be235a46ba83f310a6) (ReplayFast.packedGroup 6 0x181c38f8605157e365c10186f122361b545578690816f018c6ca8351016e043c0318d950bce17042de835110c621ac87f845b0cfa01d66cb8a05090e01d46c8410f8cda19944f440b78e3e365c5028d9121fe121c03ac0a31981018e4288d4f016e043c031859510a2160c20a807521f1018e65a8062821f02dc0fa85c51a6a17dc08789bf1b1d043e0cb85c51b0a169469a87bf032e361433286691b16043c6c645c587e617123bec1b30305171605b81f50ede1dac2e2877d0c4a188c0ea83b90f411df62e285f7016e0c641838871041e065c031835103ea0c3c2d085f90efa075430c81cf066e1f8c52a9057073213ac3d9911305411df62fc85c50bee26f4438819700c602dc0fa876f0eda1dac3b4862b07720e544158843030606cc0ca86bb10f61df46d7487b86a20d844188c5d0e8a31622e2c9bd10e2065c03183511a760d8461f81b30b8921c642885950b06103a031c19700c51f5e301820a8f772bb4107406380c635523becaef1b591cbe01190f8832f180c4de4063832e018c18783070e5e0a74087876b0ed21c442dc885106320c5418783071a9e433414d851520262a14541472f832e018c05b876d0ed20c6418387d71ac21cbc10581950d751cbe3eb88510b16160c0388519064a2144038872f016e0c641839113041d065e0318851016e1db43b4858b0b060c6418783070bf21aec107820b032a0a746b080710a324204397410f90a202dc3b6876b0ed20c64187830717961ae434681970bf2082c0ca829d021e1b562c5858308a214620cbc76d0ed61a3c42880b703ea1dbc2c5858303ee065c31183b9113a05fc3be84eb0a321f5c1458d4f0bee1b523bec76b0ed20c3c1838711053a043e0388d6080c7043c3be80630f76221a3fbd12506551eee2fb80b703ea26fa3d0c5f70fed128e3e7887080c71df40318dbd0cd6169c42880b70f42128c6dc86c31016219444a85cf03421eec1278ce7094221ea251c0631a86018c3be8dbd0b4e043c05b88510f4236f433584410b0607d43b7876b0b22208c42e8779208e073c0ea862b12b20ee46be84bb168e128c1a6911c8efb018c6b0877d1aa52a0e2fc80b703ea1dac3b485f7204a40a457a477d8bf24452356c5ef20d907de19285a2821f21446a74063821e1ab403181f7051617d42d28327106a407485180b683ef1694193883510a207dc3df8d9b0d861d143be47f78fee0e520fbc5b914b20c9c41a81f693d336445028d9683ef17d442880b703ea208c3df87791b2e07dc25147e78d86365a251c76f0ed6128c315477d90a21db43b48b830fce1efc6a7406380c6043a038c9e90ef9018e2c885950b720e1c4de80b706420e3437688510b16160c18c830f060e000c1078023005201c4150851f027e06cc4f48062937b2c0405b477d8efa1fa44de49e98ede1db43b589e90fd21bc45be8b810b862a0a4f4c76b137226042e18a9b0de62a024c0c76d0ed6304c3798b74906b1994597406380c626043b48115010e2a3468446ad8b4a043c37685b910a202dc18c83071a6e35043568d3f041e1af441a8321206a018a4c0c76d0ed230543f48b82906b1bb42ca85910b16160c1c38d35081e28141f98519096e27a44c046ad8cd2214469b85f30e8a1b0c05b88631016226443286ad0b9e093c0d087bb86320c1c0ce820a821f1bb42dc876d0ed220d43328a59021e1efc6a086bd0d862eca087c7bb106a0c8437688510eda1dac3b4858b0b06366c3618bb117661bcc5188b57021e147a54ac5a7204920d642888351b2e36dc33485a70f7e34fa41ac6ed061e0c1c54a829d10692a562dc87bb152a29641a6876d0ed61a342288a050dda1da45d48ba70dde2c4c35e4a958f760d342c88583097520d63f4876b0ed220d24bfc76b0ed22d545d486f3174d20d65ad86f116b11eee58587bb0eda1da441a897f160635024bfc7bb161620d433288510eda1da43df8b031b3520d619388510dda16442c58583106a2cbc3df8d97140a146425b8a9512fd2cbe334866d104d2c2e2d385a91b191efe2fa859f1046415c3bc87be952b2a546bf48358dda16442c585831a7e281428c84b713e225fa3ddc85116161eec33485a7162634dc6988d3f0be61db43b588350d192c4e2fa8851016e07d442e859f1046411c82b87790f7e35ac6cb81f712b31dbc3b5862b22be0ee422d832a8f7f17d405b81f50ede1dac0e781d303aa1fa43df862a8f77214405b81f51b3636346a085f30b5225643dd87e70dea42724acc85112b12c2e42886651616366c6c68d410be616a483f87ba96171db43b48b038d861d145d94b0186320c1c1054945861e0c1c4a24afb8cc6199c53c8da4928b1f5c4a2829a95d316a46a54ae59a6a16a469d4aab828a01a254fc5f1039d2a162d28d5494b316942d68dac941b1f7c1a049fd84be06724fdc3210b4527961a385d890f7198c43d49c18402063a4cec66708ba113a3fed037196502de3fe80b6930f40a441681d312e715cc1cc4971a08a14623b8c76b137218dc3b88ae8888b0c842ca8319088922ce8a28804913b34e4443c0a7199d214e2ec8d3a906b116c3ffd125065d1dc631b87708ffb1ffc3fe4815a07e1f8a3ffc699062a0c1c12f86990e8a067c45940b7816e0c842d185f91ac11ff66ae80b7208a25c23fdc99d0ede1db43b489728fb318d458c47bb8b3e))) (q (q (ReplayFast.packedGroup 6 0x160c207876b00ea13ac3b48715051616fc26883510b7216442c58823101621742cf8779205a21cc82b81d7106209bc44881d103a60cdc0ed81f507d6069c821890a84df0d4419b88a883af01ac2a480630ebe0ee47058d951852183432886110e9a148415a8806832f16542c1840f0b8201ac03a85490b7e134405b876f0ed61d7c6188d9b1b1a41fc1ad908f17d60ee4290839f10ae0b6c461874e80eb170403585bf00c616542c5858300ea1a6c0eb81971b3635046c6835706c235ec62c831f211e0ee41f2840f20fe0e7c0fa81ff208632c20cbc1d700ea16742dc85c10b7e02dc1a880630eda1da42ca858b0d7212540cb826f14aa363c19b83b907ca2e5c5768cb284df170403a826f064a1da43b686b920ee1aec0eb83510b160c6418a830f060e1b4c06390d920d21c8400187bf08a21454062813f008a1df23dfc5950b06103c3b7876b0ed20c3c1838715181e2f8c14d8671139a420465746d38b2a075c2c185b90b82171c03a826f081e1da43b686b920ee1aec035869b09a202dc1a8876f0ed60c1c3df8927181e27145f188250ce209d42a98b110da60b6c44d88bf0e9d1efe1a8845121fe0fac3dbc1b3003d1c860318aaf0ef909be3b4876d0d72075c54741978ed21db435c8351115243fc53c876f0ed6281422881971b2e19dc60741d79a9e227c03a85c10b7e01ac34d81d7016e0d441378dbd0e4216741a583e9073220cc3bc876b0ed20c5418387b70e2a0a2c0e981f503f6349c12f819e8f6f16442c1834d08a212ea390c06b0d36018c3b7876d0ed616542c590ff0d1a0f845a88db70ce22f3a137c0b706a2358411fc7690eda411435d83210ed616542c58583061e000c1a584150052146c865871483af1674031876d0ed236cc35d86b90f7e042624a80631b2a0d442ca85910b16160c6c4835706c220c46bb8c5307720f9487f8b97195a023c00d80c708f612e203ac06300ea36542df835100c634f42fb81090b3e415c7d241098b7e018c6c48d3d106217dc3e840758b8201ac2df84d106a216e43b7876b0ebe16542c8858b0b060c6418a830f060e055c03a886310ba167c41e887320ae183430783b908420cdc43d826f03ae076c08483bd078231cc1cc83e90aa615ec40b834b07d635a4002908d011a069c047898a821316e41a883b9066e1dbc3b58c0f115235ac1948bf7069a125422881091b2101d605b81570b7e0d442dc85950b0601d41dc860b066e1714137823f0e421c8c6b583c518f22d8c1a547239046167c3bc905712e6073a390c8a90b3e0ef482b900b1ad108fe3b587690b4208fa2e2cd9d077a35f2137cd37077a34c20abc5e90bd634da03ac5bf20da16fc2e0835100c616542c5815707c243fc03a845b0eda1da433786c30cee366c35c8495032e3644843844e832f1dbc18a830f08a211ec1268b3282af16fc2e083510b721dbc3b6876b178a218c19b883d115235ac1a684950212364482284510d1a1f9c6cd41098eda1dac227899d08b6221a05bc3510eda1dac37680b700d617142f381970de61bc437787210e461c7c13781090b7e055c3db906d110f1a346cb47b78ede16542c5806307c221748238bc500d61db43b4845b0daa1ae45e086a1066235ea0abd0ff0f6e055c431883d08b60c9c5028487110e1254227906d1b21221e035876f0eda1da460086a10d72209c0518cca8f6f1bb42c585830a3228140abd06d1b2d042603580630ede1db42ca858b0b0630345bd8bcd0a32147c084810d07ca0f840778a0f14da00c487f82dd0aae04ac23d86d50f6e447c60183f1138e033c0ab426f832e02dc03586f30dda1dbc3b6826f0f1e2dea137c197016e01ac37886ed0b16160c187830704de03bc28f82a1137109be1a880b70772065c2e283370b7e179c035826f0aa6221c0358b451ad5221e2e285b906a20ee419b87af077a0f144548c790f8b0c8488b426f8b8a0d441dc8197066e1ebc43d84d108421c843af880504de42e43e2487b984a0ef461447af8f5e33fa3e2c6ed06a202dc2e2806b032e1bc439087230f8a1c7c2dc876d0ed621ec1de88a91b2e1a3436a834c90f701ac3b7876d0ed61da46b58d7907861a3409586d50d72280c3508b508f8b0ee43b78a07066e04ac1e283c31ad509be2e281970e4213443af842110ae171c30583b90e3e02dc03586f10dda0d443b785910b16160c13787c50a320cdc5a886a1097630023e2c325221a0ee42e281970e3e02dc03586f10de61bb41a8876f0eda1dac4dc833716a21a845b886d50d1a2dbc1948d7884df229437680630b16160c34c86d304de1f1428c8871864a43da3e2c76f124e2b340bf8b328e531ca42bd41978ed61dbc05b8943032d171605b86ed00c61dbc3b585c5128643da2e2c0631b2a02dc03586ed0de217142de8d3c8b8b018c3b7876d0b16160c2d485a70b7e36246d98971181916f637786f10de617cc4c39024816f02dc1a885bd0b8a192c3e2483186a2018c1ab83371aed1f1603185f30dda16542c185ff13f61f142078b4510611efe82291188d571d14355467d80c619b43348da1208a36ca2e2c5c10eda1dac4a381978dda018c87b410f90b6217205bc5c10dda0d442dc80630eda1dac2ca858b061e0c1c05b88a91ad60f84190836518920d340878bd306522fec36a8c130fd20a745c0410f80c63654376876d0ed6) (ReplayFast.packedGroup 6 0x27bc1af819b0342010c1dc8395105609be4328c7080870c64183820f0b2a160c20a89ef03aa010c3058ab4842b018c2ca858b06320c3c0f983e50f0627bc2a381ff18d9075e1fa8190834f0ee40c8417382e6065c6a7807500c616542c58583081e069c1f281d706b60f0c63b41d786320c3c03181f315d216e43b785950b220fcc021852303ae0e2a0d3c5950b06103c0b9826f1a9e065c03a85b90ede16440d3838b066e0ee42918ae90bd2018c3b7876d0ed634d450a8bad17560bdc5c941a795d2018c3b78319060e069c0eb8d35142a2bb464f820f07f60ad20ebc3c1077617a43b7876d0ed61d7c32583f300d62fa45f586cd0d96182c33b87250ce22b145969025101605fc4bd902d1522262460b821505b6075c2a78c23100d069e57481a686b72ba42f480630ede1db43b58d35142a2f345e78bb705ef1c7c3388573104244720d3c5e900c60bdc50a81a707f62bb464f41a78ede1db40d342f78bd21dbc3b6864b07e6069e0d38be882e7353c0cb81730b72018c3b785950b22162c2c18d8b0b520bdc1c58549081e192c1f98bb706b60e7a2a4c5b90b2a164417b838b1a9e05cc69f8d8b0b52065c2f4876f0ed6160c207864b07e62fac30581d72032262217bc1731a9e065c03a82f71b15148e32583f3172509be6a7819702e601d42dc80630ede16542c8858b07c20e1c291849504de35e41de864b171509be2ca858b00c60f842c885b9070e1db43b4826f077a15246b48d310b5216fc33186b916a116fe2f4876b0ed24094391902909d6074414587e90e2a1712291c075032e16542c5806307c216442dc838702e6353c291865104de0ef46a345498ede1dac2df426f8ede1db43b58b8b171e2e342a486770b862adc1378b248ca30c942c885950b720e1c2f4806306320c3c6c58d790b520ef42a4898f156e32bc81a81f28a4716442ca85b9070e162c2c184890a4635e41de84b91711148e2c885950b720e1c29185a91b0235a41de845d170d148e57d85e91016167c8168811068636045a78d68847f11ec22a4173832e353c03a85b900c61dbc3b6876b0b2a16442c58173047e148c1f08d31070e0ef45c58b8d156e170c543817f0d1d148e3b6876b140a34e434684870a4508fe0b985b90eda1dac2ca85910b0608fc1c38a050d1a0ccc53c84b713e219443038609178519463b7876d0ed61da435c89f1180a182c5e0423f8b7205cc5728d4f0bd201d43b687690ca2281469c86a703421b242e68865101619ac11f8d408d93181c69c8d350ed616442c18ccf0972127c5cf46a783aa060a328c0630b2a162c1f08d310b8f0ef42a445bf8c12182c5d645498ede1dac5c58607171d1486632809f18c505ce03a8d4f02e61db43b5868d0b721dbc3b585950b22160c207864b11162fac5c9860b070e0ccc5db44d18c1226e20b9c1731a9e17a403a85950b06103c2dc85950b2216948129029039e07d40eb838b0e6505ce3b68d4f0bd201d42dc87690b2a16442c1859b02e60e1c1c5840f0c9601ac0eb81cf0fba219442185c913121a6c83f823f847e1ae20ebc06306320c3c0fa88b503e6042c82184f082e713443b4876d00ea1dac347817303ae363435c8d4f0c96018c3b785950b1608fc1f08d69077a2e2a268c0751a9e0bde3b785950b06192c1f9840f172509be0bf8a86847f281454741d780c61dbc3b6876b0b2a16442c585830d321a9c34d8b9d17562ec425b8605140a0f845c641738ed20bdc0bf8ab8816f07ec5704075816e0c6418380750b2a160c20787fb041e018c2dc858b02e622a4818826e82e7222c031876f0eda29fc5f440b7816e35840eb8d5306a201d40cb8173047e35720b9c5a50bca19ac18c8315061e0c1c3258b35204a202c4bd8865112a0d344c485cb092a07d40d086af0336062c68e8d0f17da05ca0ebc351069616542c18415210241ea0cbc0631aad055e15b80c7806a222203ac351018e0d2c03a876b0642168c27580630ed216542c1830f060e000c20a80290bfe0a6c38a41098b160c3c0118029027d031e2dc83510eda1da42c88583032e1aec35c8109097241dc502906907d6031c3db41098ed2065c3b686b90b22160c25c85bf0eda1da40cb81570d761ae43b5807509d61c442f1810909a2075c22b44d18b2a160c0ab87690ed601d427581970e22103c3b686b9092a178c2e0835100c6162c6cb8d8b06ae0d841f98d7918aa1f1c19b835b83ea1d9482183e483af1da40ab85950b061dac03a84eb0e22103c2f185bf0b820d440eb8d351afe336c1ad84d1034e0cdc54c44d18ede1dac1c88573179e19c4410435b8b2a018c2c583e108f6027c65f41d78b2a160c0ab87690ed601d42758711081e178c2df85c70b8216e4031876f0b160c6418381d71a6e09bc1f290371946083c54b82b583fe2c120ebc76f0ed6075c15a839117d62a4433b860b165a05fc56242b58ede0fcc5db41d787720fcc0d3c76f0ed62fac3388b4682af065c2dc85bf016e0d44031876d0ed216542c58db51b3a29546c78157063e0cdc1dc83e50b461ae424a8b970ff9065e05b83510b72065c52a8dbd21fe1b0c6dc8a05090e369c0518ccc832f1dac03a84eb0ed21c446a585c100d616840cb86a10d8616542c1840f0bc616e43b78591034e297469b8d3f07e6281425b8bda834f0d6c1ab85c100d61a6c35086c90b2a)) (q (ReplayFast.packedGroup 6 0x9066aa82410b4e353c0ee84fd0196018c3b585950b160c6418790451a16104426883e503e6221c10186f1158113466a781dd09fa355412085a7019641148458d0a848335546a781dd09ee13ac37a87e909fa01d42f986ed09a24094405902910ca074412081fd00e2068463880630f7d09060ee80630b2a162c1f280cb0e2e171c18c809d061e07cc0c38ce10cfa090405e81408cfb0c3c03185950b160f943f486ed060e1bc414e80630ede1dac4bc8b7d006e0ad464045c7861e1fa427586ed060e0a743d844d183ba1bd46a785f300c61dbc3b585950b160f84268876504061bc43908bce89a316542c5806307c2077427587e91a9e13f427b86ed03fa1ec41f5908b0f5e341a1f5c0631b420ef46b841fd81960c8418783070e9907766aa8d4f0dda162c2c181dd0a3e14640fe83eb21161d921f5c1dd0dda032c6a785f31aaa162c2c185190a3e41140fe83eb082219a4812882d07320fa41a786d507723382208cd4f01960c840318db30786445c64243eb9a9e018c2d38db307862d445908c8483fb018c0659045088201d46a785f3072e20a482388730fde41b42d38db3065a209c6bd871f16422bcc64241dd9aaa353c2f980630ede1db43b585950b1607741f081fd06bf0e5c1018bc7178a2f2441685bb130507f60ee8d551a9e018c1af91190be615241de8d710cda0fac0fe8723051613421afcd550dda353c0ee87650f1e26e484585c70c96032c6a780630cfa0d7c20845c780c61da42a48b7906bf0a4c68341dd9aaa032c6a7832706be077482288350b8e1a9414581970be60f0c0fe85a719091a9618c859501960d7c1dc87170b8e0274187806303e607743b5858b1372338423d814104821e9c0cb45c786be0774376876b0f1e26e4845806d16ee18140cb435f8dda018c18c830f060e065c1af84cd0f6e1b5c0f9435f9aaa1a942e380630b2a162c1f2833306bd171e03a8d4f0be6032c3b7876b06962e9c5188ba307d21bbc3d1435f8d4a35546a785f30dda0c3c18385c720da0d7c36bcb210541171e3b6876b0b8d1a966aa80751a9e17cc3b6876b0ed201ac60a8203175216ec199906d0b8f1a3454e41dd9aaa353c2f980cb00c61db43b483b903ba01ac2a48c150cfa36842dd85bd99c240942cf845b09e320b441f83991686113a0eec3b91aaa065c5f881dc88230fac2f990250b7a42c438241dd9a9e17cc18c8315061e0c1c1e181dd18f60fac2088a8b03fb07f4812441186320c54187830705262c8468043eb8dda0c3c183829d06bd07766a785f3019619b41f5844f092a0d3c1f48399105e20cc41688ad0ef240941af828b03b90fae41d883d10c607f4145835f937216ec4c041fda16240a40eec1d10c161c120b9c29303a5032e1af81fd0312353c2ca8583082205cc0ee83eb1a6a032c64a43eb83120c64183820900c61dbc3b584f121262c145848d890c0e22220eec6a51a9d05ce0fe818906320c1c10485950b0610440b98d4f00c634ec6d487c303ba27bc399435fa0f60d7c0b98d5486bf00a43b7876d0b2a16442ed85d9038e2c7c1c441fd8b2a160c207817303fa347c1af85c707d61b5a399c0631b5234ec18c83071952083c0ff888a8daf018c0b98da91a76353c3b785950b160f846ba83bd04061b5c3d045c782e61f0a1f5c35f00c60c64187830707d61df408587bb03e50fae0b98d851a76353c03185950b22162c1c5833707720f945768ca90e660fd40fa87a086bf018c0b98da91a760c6418381d503b631fc3be835f15da083c399435f8b2a16441c5806302e636a46a7858b07c235d41f585c683fb353c031876f0eda16542c88319062a0c3c18385db0bb2180c68781c7071207f43d28aed1a32018c6908319060e082464983f506be27ba0fec6031a32018c6908307062a0c3c18c8d0f1a9e07f41048c9307ea0d7c44541fd8c06353c0318d2103fa0f0c634876d0ede176c0e385950bb21644576838883fb180c68c876d0ede353c1838315061e0c6468785d90bee0d441f981fc913b4054552489b8b62063a445c76f0ed62c24444c7a10c0a2c12399c1731b0a353c65483f500c636a42ca85910716160c208873300860cdc1f5488780c636cc0ed8c8490f716dc0c748318b6629c2412c6690b3d1ff63b7876b00d62c643788b108fcf2ddc0798a0a8fb316ac81247d189fa0a4c84f47bf9a0e422c6d046d38da62f323dbc76b04062f2437987b08f4f182436847a38b762d1a266c76f0ed613323c1c87310511d9618c8315061e0c1c3b283c318e60ef43b2c0631aee0efc640435b8b2a160c18c8307082a0d6a3a6d11705411c8631a8b468da71db43b58bd30c0e2afa366c3bf168d1066577866908311aae33487a70d551b2e42a885c8d93009409780588ce316a41a044a786ae129a328c0130ede1dac3ec8b088b8b16c481245bf90d218422a4c06b0c0a004a2a3d0851549148e3ce8068878300b428983b487771bc4523435b841e0db217bc02707ae0eca15ac6090c0e2d82021c3b90bd20e544148873056a169432580430c210ad62ca858b00c60f841dc85e906320c1c1078583082a1dbc3b682b513de1e8c0ff8d3b016a176469a835103ad0ad62ca858b00c60f841dc8319060e0c5418782b50f4234ec05a86031a6a032c68742b586be07fc3018d3a808716542c1841506320c1c10785e900ea) (q (ReplayFast.packedGroup 6 0x32c6a780630b2a162c2c18319061e0c1c012802907ca31940f9816b088a322c1e18060809b04b402682150eda1dac18c830f00c6065c101876f1832182456b81f30046056210ac19704060134065832100c61dbc3b68319061e18143058ad303e6168c81b81588423155c16e884e840716542c5806304060f841f28aed02b301342ca858306320c1c20a815880870fec0214203832e07746a7804d0ede1db45e6876b17a6181c10186350c6e1e82101c76f0eda2f340ee8319060e192c31b8d3b0fae2bf20fec5950b06418a0acc20f0ff50136026812c82a71694137880a821327440678994820b27d452780f316b901d628a8112809b01340a98105138601d4080802906320c3c03181f3032e16542c18307082a083c0848c6106b6076c64a4109832e353c1fd821482030c64187806303e616542c583e5032e353c3b587690b06417c38a84eb0a3604240ac8765020233820acc76f0ed605640fe82b516bd07f63b7876b07da181c52880f313ed056655889df01e6286a084c0cb208a065c6a78d0b0f721a7c34d906e8203065c6a783c30eca11ec290407582b201c464380631a9e19e42c585830a3e34342ca83e5032e0c64187830703e6350c150807503b603ec0808ab081f7273c50f80fb143104160a9804d032e032c03185950b16160c18c830f060e07f40968109020a27840838047008a146c20a820f04060d3c2288ce106da09041088930848315cc554832a820b04240a9804d1a9e065c3b587690b160c6418783070e2a041409e813f008e011403a820f040613e4120839106571dbc2b98a10848316542c18415032e09040a28211143909062ca8583082a018c65290b3126108463b581450082181c52d420386320c1c10785950b0610540cb8d4f191e33bc1fd81ff13de0db20fec58b061e07f409f8203008a04b2101c58b03fa0c3c09f80711a1a054c0cb876b040608440968023008e32cc0a28a230c12294a108c2030b1607f4187813f00e234340a981970c0a181c0968023008e32cc0a28a1a8407162c0fe830f027e01c46868153032e1dbc3b5812d0046011c659814514de29443058a2083fb054c0968159832e01c46a780630b2a162c18c830f004a00a46a181f307ca026433c8c87196601860ed8a1b12ce018402f87a082a7160c183816b02ce00a4096415180c616542c583e515da0f82096d0f9019501362c18307025a01340b380630b2a162c0cb81dd09a20f92096c5950b16018c0cb81dd07c20f94018806b0026181c03880cb06421da42c88319062a0c3c18390d901d20dd405590ff017202ec0a882b70a5e04b423488bb0e5619dc8b38aac82a3459c4f1404d80c616542c5819703ba0f94018806b0026181c03887690ebe41e40268159134e266c4d5816f056e14bc095804f0f7a11a485c89550cf622ec112842b03be1cac0a8815305fa1b3c4024159809a41e403185950b16065c0ee83e507c201ac009860700e21da40648327006228944ec804f056e14bc4b1812b0aea11a452688bb06661cac33a8a60809b16542c58063032e07741f0832707ca00c403580130c0e032c3b6876b0ed2011c028804d144a26ac4b480cf0aea2b2c55c834706661a34563807b1592018433a8cae80ef169c43288950b9e2e84357407180c6355c2ca858b00c6032c03880b507c20c643768d4f0b060c1c0ee8745040601dc5a88765208a14641f584f7041607f43b84077840616542c58063019601c405a83e103ba1d143b7876d0bb20d442ed81a11a9e17cc376858300ee090428c90451af6349c19685b1101a203c80a882d031e15cc1c94077840616542c58063019601c405a83e103ba1d243a3876f0eda17646a7876b0ebe0c6418384ed09fa1bc45e78bd30c6e193431a8aff1772084403b834700ba294c5e1816f02b2131c394424183ba1dbc18c8307178a18dc1058af88407180c03841dd8a92080a03ac76f0ed601d455e8acf0c0a2b3203ac1d50ede1dac80f84cc80e3018c03881dd1a7901c60658071208a09042d2806300ea11046a785f30ede1db43b585950b160d7c2dd88271b6e0c9c1de868d07c2080c22d832b1022192c5e786ef0b3d16ee12084f18c9629ea208c1a5031d0d7e0ee80cb00e2411412085a500ea353c2f986650e3e3504361880b10c6219443585cf0cfe068411d818480e301c4120c1dd1a7501c60ee80631a7a01d4120858b0dda160c28c81dd1a9e17cc031876d0ed61da42ca8d390cda13dc0fe8071137225fc1af871f0c0a181c69f87b707c20ccc348817f0da22b421afc0cb1a9e0d7c278845b20da0ee41de8ce11a610d7e3b7876d0ed6304c2dd8c0e8483162c37685830a32353c2f980630b2a0f94120835f0cda10446d485a51a9e018c2ca858b07ca032c2de906c882319b403185950b160f946a785f30ede104463f83c3072e080c5e290570c5910462d2866d00c616542c583e51a9e17cc06584110b7b16f43b244f1a04a13c42cf44118be641b21afc5f300c61dbc3b6876b06320c5418783071b3e368463d83c306bd090603185950b160f946a7876f0ed60c6418a830f060e13dc6cf8da118f60f0c10186f10c962f3a0eec6ed1a9e018c187830703ba13ac27b87e904820a742e384111b41171e0ee8241139213463e280ca8823353c03185950b160c6418a830f060e0f9463d83c30f61) (ReplayFast.packedGroup 6 0x17e439887188f4f11ec67047a586ea0d323d1c45b01891e5e2f8859e8753144c22c43a787ae0ec215fc5fd057d0e6e1d3839b075219321d6c42d054a11641d684568f1f16942f2885c8f1b0c742ad83b48f0f1694812897b13111dc61b985dc8edf06d42ee476d8b2e16341f0817d02f201523b5c17d02ee102403d47698db21a3a3b2c71f0cca07660ec86128ebf0adc395474d8db2177a3a4c36506ae311213dc27b033909fe13f827703391d1e0f781868e67044429b81408e530dec1a547239a36094466e4721877e21122a9c5a507fa41f2260c5ef1c1510c619083230862103a25ec4c10afe12f216cc5550aa623b4178894082b7017c16c815a8e2f09e4114819503911bd62b5816a8ddf137c26b834c8daf12bc1a746d58afa162420a46d383da079c08041e583ca07ac08046d1877a0e7a139c2c504e51b3e19086bd8bf6168a327c02b08120eca19cc321068e193c19b853906711abe2e3906b0cbd1a961a5834f09b20e32222c22d088a171c1a54127824e1a4234fc3bf1c65196621886588d3706cc75681850efa19fe0ce82e704ee004a291c523110119f61c6834c8ceb19d433cc3fb07fa3eea0b4c2f10ad605a233bc5350e7d19d674583f31d19194627284e10671193e0ac85610672135c0a8464d99c20ed419b84df0ab614c42178150832f15640cb463b8c961842318c3bf065918be459872a8c5b0efc5f083308c1715040a046078a7a0502302c18704fe060a301c1c30305173e0e181848b9b0d94196400f810a003a2e3c43b0cbd16f60d985988b773efc1ac8fb08b33060c16081848b2b06d40c145918572061a2c5c6bb0d82136c37545838ace1d6a2bac78d102515ce3c387968a930d6419645218a2211620cbc4d9032d14261fd839889eb14cc1f144f187a60dc40a844e987f613461cc879900d11336171816a898f06d42ef447782fa05ec0d9801888d31224855848a889f0a740884445886208b432f44198fbe21ba1f6c4370cbd0fae21d8658878715940b243ad89ae0e4e2b08150872314441da436d877a0e5209ec2c702790d7e26d86e886b70a1c404412b8a5e451485c90eb0e5a04ac14981e0865717ac0e7431d87aa13d218cc2c90c421cfa18ac4e901d10c3e2d186150cb90c1e0ed803d1682073a168c51108ad0ad61ef8336854b14cc29c84568547016402a8231013509be23b825d818a030414090be848306ec12b819c8027004c63e423d802633e210ac0131729080e0098be483fb004c62741dd80263d2a0e6c0130a1106ae0098b6a832f004c1684159802606aa0aac0131491054600985988203004c18e40f585263ae2020c2a305fe0a92009c041002617f44a240cb93ba0d0205ac3b907d20eca038c7e714d101b62d2823c80d703d44f640638b5a1062009c0630026355a030c64712f61712009c0410646168c6b0806d0fd213ac2f3806100820c3c18380130de201ac0ee8607073a227c14e88c10f660734318901c8027358403687e90ede1dac1878307002602d400980cb0d7a1dbc3b6876b06320c1c0a8820b00e22c641f4864b0202214a0a8c0130196065c35e41018ed21db435c8319062a0c3c183820b1a1e01c442083471a69032e0098d6100da1fa42f3806100821dbc3b58319060e0544065820b00e22c641ce862f214e075408040cb82a23584009874500da13ac2f3806100821dbc3b585910b060c641838155032e05643fe8c05041e12fc25d802b08120d2c22b8991076218ec06541979ac201b43f4876f0eda1dac3b4830f060e1aec14e8aeb16fa065432585db1aa905560a8806d09d61db43b484950d72056424a84590ed21db435c8155069e1fb20acc0130c96180c32741558ed21db424a86b91ac2010418c83070ffa083c20484590fd905466b0801300da1fa43b7876b061e0c1c05ac637053a2df2038cab50ca101b66b080710e3e004c3a2830f060e0a742f3876d0ed202d40368d5d0d721aec24a815102aa192c31b8d550ede1db42ed81a11ac20c3c183829d02a2093c03088230f9e06343018d1482ab35842f3806100820c8c4dc85130b3e168c6a9883f074226742278bf11a8d05463b7876d0b5e1694317863b1a9635544f28a7c816b1c7c009876f0ed62df4317886080e335843b68769016a1ae40388d5c81970d4422d83b906661fdc6bd40718ed21db435c804106460c6418a830709e21d140ee807104ba082c0aa839d0b4502d63b6876b0196356c346845b1ac205442c885831aba351c2788a05016a35520a8c1511ac2179c030876f0eda167c4088d5d09e21d146aa8549186a17620a8c5b10b5a29643018d26816b02d425b412d8b5a22aa065c76d0ed21aec183831504b60c3c183829d1ac2010419185a301960eb40014101a03a0732065c9b90c9601c63018d5480c33584031876d0ed61da418783070dea19943f786b91aae2a2c6ad904520ee2814346881d08a20a746aa864b1371013632585cd174a1842021c1b303390106026807119ce01340cb8d4f025a010403081510086322a020c04d032e032c6a78319060e0f0c1de8c6519b2008c05a81fd1916083c66f83fb0c960102030c04d025a333c6a785950b060c6418380610046322c20a820f07f607fc57b4061832e07742c18307025a01840b380630ede1db42c58319061e07cc09f81010da501860268ccf032e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac4f5821102ee20d2035c21100d618040bb80f10ffa03cc06d8105010e0bcc14882d30de6135404480711012087c45b8a0101f6029406f40fb842203c4079817702fa25843fe80db020a021c179806b0c020a44044880900e2087c45d883d149622e459f82cf145e0b3451c8005000e285c38b85b90baa2b643a04089842203c43fe80f301b6041404382d30de613540bb8179059e28bc1668a39051a05f44b082ab00d618042c2816d0b2e04843a0842b024a03ec3108a4f006a14b4095888d04d620e442b808907920fe402e838f082a295a095c17d02ee25842158317060a194c2e18a17032a082a092c42b006607843f590eb04d622140468653000a001c2dc8717142d04860bb817d12c205e430d861d149e016c01a8c6a820b05f40bb821101e203cc4b0806b02f21d9c3b1874114d2186c30e8a4f00b600d461040db82fa05dc10880f101e62584112874100d605e410e80fb0c2a23bc2d1408782ee084407880f305561ff40b68179061a163406d856f0ae2132426784d509a6298c52f86f3149621144278087154620fc37686f10d0a1cf206dc177042203c407987fd00d618040bc80db04d209d41368a390de628cc4208087020a01c440487150de2087c45d88b1117e04842a78a630d6e1c241118740824305f40bb821101e203cc4b0816d10ae10ac3a787410d321c22082c06b061a163434387b30e79036e0be8177042203c4079896105561ff403586010b2605b40bc859722020bf441b883d149604ac06d8125100e202429681210a5204140708a5f0c3600141998741071a16e43a54125842203c40798177149601740bb821101e203cc477806b0b0a05e42cb830507fe295c20b834714c6153c0438cb70eb5036e0b680f1055644040958aa3117a200c33d817d02ee0844079896100d618042c28179060a0494044856d006600d407d81050c4201c439686ed01b504ae0be8177042203c40798961055601ac3008179084a10ac08287410c36187c03880fb006604aa092c803100e19ec092808881e308440bb80f114811d2e112842b0f011d060bb8179140e03cc532470982ee05e41088585060a1d64043859306261ba43fe817d02f6174c2e880210e821c24003800d12f91d060bb817913b603cc50b470998b61d1462b46f384221bcc5ba42218442001c13888030faa06b2038c21102ee05e403846f382ee05e440e462f804e0ed203bc6c300ed108e2f881fb17be17121ddc4b308b10b5e0be817705ad0b76441864685af000403d42af8b5a1d14358421182ee05e408a8cf083bf11e422b414f8b2e1634191831f07c101ae0bb8179022a01ac67841498db217620a3c6d90bb5048e27b906c823f179c3b2411d87f607fc3d040db8eb6036c37c86f314d5036e1dd8a4080d7036c081806a81ef1ed440b883a81b701ac0bb817901b603e44e940db81fe01ae07b8597062e108c0bd80f7136e01ac5ba84d504ea1f4c0bc89eb02fa25dc0bb8a4102da0c342c682250856036c3f3873f028e047415782b3023e048c5918ab31292001c0bf8a80828f245c0bb8a4102f20b743848086823b04742158225100e0bf4090812504d620dc0ef814501b90476112811c81b7089426a8275056e036c08ec14f029a052417e826b106e209a06dc2b70a5e10ac11284d504ea201c2bd814b028e205c0ef811d01b501ae3e980f702f626dc0bc89eb02fa25dc0bb8a4100d6164c189816d061a16343a582d704e209a41368a81167a2c8c3fd884116e6021c21585570c5e1d04373835b0fce1a645aa852f09a60842317c17b136e05e44f58177148205b433786890d0e2db43f38529099e18ba3e9c0f70b2e0c5c3b384238cba2dca16bc0f705ae1d2c429817b136e05e44f5817d12ee05dc520806b0b260c4c0b682fd2202200441b91450fa62204540800708462db443586eb0b7206b2440c0f705ae1d2c429817d12ee01ac3fd888108562dca16bc177148205e416e82d7010e210459e474b82f203dc4f5817714820c342c682af056e2c8c3a587e6910305ec4db817913d605f44bb81771482164c0b682fd220220dc8a2883d16aa0d6c4358b6d0a52133c05988070292037241ec83704d6134c41e486b8cde1a143f3852f0e55214e0be89770442089454087fb16e5213e2c9817704e209b450b8a330d120d6a41fc593062605dc46288bd0e9e1a64373866f0d0a20fa422c585060a1acc3ae42d382ee05e416682d314722104043474b8d0e1d02111c17702f203cc420808702fa258421582ab0b2605b41118db1101229a438a866f1b761cac45d874b10ad21062c283050d6b1ad43ae483f8e5629a241ec009085220ee070811d011903de07b883a8e131c242d1483b82ee05e441ac0fd13ad01ae2c283050dda1d6c035482783be047406e481d941203cc533480981e614bc53447fd82ee05e40bd89a301e626623fdc597062e174c330406b82ee05e4043858d061a1bb439f86f100d605dc520817901e227aa378c17702f21bfc379807080d705dc0bc86f100d629123fbc533166104f629b813c8cfb1edc33e47ef8ab212e23f6c35717e903b614080bb09c603b23f4c1ff0be219123ebc537027d1f0e00f809a8f7f0a0c34486ea8f7b08c404e47bb89c612223dcc3d5076913461fd820109a11ede1a6842f069d1ece2fc871a8f630ed421683b68f5f) (ReplayFast.packedGroup 6 0x226a27dc20516a5036640e81ce80231e2c4088011065e036422d80c289f313e47bd8f1d09fa3dc227cc4f909f613dc78d44f989f23c7a1c9c56d0725118630f8e9a88bf117c7b28f6708c23af222fc45f1d823afa22fc46708be3dda11cc0790f7e01f20b3c56b02cd026611c80989317262c22a499d85ce08b4080473d8c4e188c164c2c90a7714ec39e439389ae0e4a4cdc53109ae15640a8499982fe17724c5c98b21fd26565b38692872f0efc1cb49918876188a381c4f70be61c0a4c7c29d05c6044a4c6c5a90685262e670819708ad26261eb8336930f08047a449838ad2105a4c0c1fb21321aaa4bfc24b0309221e2d88886879316b41e446c58b521b12187c43b061d0c1e2f58306913f17bc44f483d864620f213ac5fd04e90f1e2fa83c689df17ac27741738bea05ca179c5fb05e50ed601683b48f6300b43d8497d811e0072043c175010d25e685f80c292ef04bc088497380d213ac1458143023125c62fc89fa92d308bc16481f292cf15fc28d42bb85760a6a388c7310e211aae2d286aa92c710ec74d41bd837a06724b0c1c703090786015840903c10be619182f8916b10241a748a9915222d24acc73121bd25560fa8198929343ec4c68340928f0d5c7c348b58b6e40b480a8341116a21ea1dac5fd07691ec62fe87b0928b06d40ce49438bf63e22498c185030e06c40f2492784b2081c0cf465d886e1972485c5df0cbb08dc32e48ef8db21a3235bc5e70d6d23160e380f091871cc431148c183de42aa45fc8bf0bf217ec7e948bf9fd617f47e648bd846a026a45dc5630ead22e60d0825486a70c0c1a948b583420da2455c2f10eb9221e2f88886910b16b42f688849153192432248458e6221143d748a58e621a5244fc5f11f2d223628d806a911717b47ce48898bde17b47ff44ef8bea17dc7ff429f860a1634186829f09dd13e627c8f7283c30d2c0f0834e910f202c80a888690e721cc307404d8bca0132443c1fb18152216431889901ed193e2fe83b68b7b11dc2de44d18db21a4a0f0c1e10812134432748819cce3ce41288aa48d8f092c855818503aa0684363486b83f6410242bc6d90d71214e1bb865c8b7b16f408581b30efa06740c2822705ce09fc080467f9d5a06d40c2867f0305213e7c686691f1d213674c86651d29211e13f80128b071afc35c8583069d211638882e50eb921061248186907f1a54346828306bd20f62fe85a290773f6c3318fd890733d843348f5e906f3ce43348f3a842b1df40858227042920d62f4904e904f0ae4126482184a23b5a40ec7db0c21205e2f290fa85b740cc16d47c18f82211a206c40d080a0542404c4b5081a0d3a403c5ef07f6169483048038bde16942cf43b58a2e0ed2031c5ed00c520062d287968ffb16942d88f588ff716fc19847f187f60e7a291c5e50a451fb604780548a47148c87d43ff8b4a0ffa3f3c1f507d201a22c1c2eb0b051f56256834c84fb09f437547d385c6059a3e3c3f5152622423d9c5a90f651ed60ed87b48f4317943d047bf8ad2059a3d9c7b310b91ee61e287728f6b17ac0e847b3a08e1dca3d8c517076d1a0e1ac86828f5707fc1fe87c68f430ff487d4053811e014a3c6c6671fc11e1e2f285f11f111a0e34185488f030d641a0476b8cda3a623b3c6671d291d962d48bd481f703ec00e475f8afa162420747418e8200622dfc5bf101d1d6611581008e9f127c1a2474b85da059a3a0c0e701d2139c00e472d89ae122a38bc57d0b0e12e2221c55b08851c561a8849506991c262d885a51ced1c1609780c08deb1d6c35d46f380a62dfc02c46f185061baa36bc17902fa014a36ac4d709251ade38f8704812b025402b46ab8be2208a0dbc303062206dc4fe46a98b1e12fa34dc3e105451a1e17786ba8d0b0b7c0804681880e1b5a33dc19f1722066a30ec2df0c3919462c486d50d4919362f4835917cd188627e906c87270edc3d883928c3b0b840cf461b8afa15fc24945c38bca167a1bcc4ab06f20d320f8ce5d014a399a0f4c1f103d204022bdc351069915c614990108adf15bc2788e628adf029c747456d8a6214e41da43ad8bee0e6213ac51104ea0eb41db449189c21152247c4910b0e123a2b3c5e91a2d153e0538e608a3b3a341de8e9289e3029c72e44ef8a3a01aa268c197076d133e26785f50bd63aba267ce870bce3a0a264d0bf218213741a444318bee431a1ffc5e9104101de331807687f317943c343c98bda1aaa110c17504410ece2d487ec874f17bc268406d8bca01b2187c22d061d054e2f28152872317a45f641fd804a07f2044c26701110db61b784f086b719341d9432b8b4e13ba18cc6630d010c562f490d085fb169463840f9885a03e2179c3d50f190b6e2f4836c85b316cc72b42d38b5e306a166c52f0ebd0abe2fd87b88523121c87f428d8a9a0b62144c027074d09d62fe839084db076c19542558b622702112c5f70729088e192884c843f14bc10f421189c21efa0f0c02b0ed506562b3843083170bc437a416d88ee1a6a095c4e506b5049618f865082430a2418a41058a7e0c6207dc28501d103e6217833681ef19a415740f183de060a06dcea507e63a9a044c2db09920344354818b01be09543f887aa80e315743ad406b842201ac081806b042203e4108807100d5021e004842901ee15ea038c17702f203fc4e9406b82f2)) (q (ReplayFast.packedGroup 6 0x2410a435b8012103213ac00904e907a600481e883cb00240f2433980121b4a189c0090735065e0048196861b002419c430580120db216bc00906b5004e0048012847b002411e42038012080a0eec00903b9073600481cc835700240d54159801205620aac00902a9054600481508203002408042a186de0f3419b41ad87aa3382003c26701a2001c06e8a3d03590a7e02787bc8537060c19b861f0bb905f62d3897481631674316400981621c3c004829f197505ee25990a882f3179c2cf41778bca227a0a7c7750e9d03261f9896e80d70f542fd86228073199435b403589660d3a019d0570981002600482d712b90026004875d19a50026019858d0b2e00241f18d45029e008c0bd81790182116c0be83a321ea0ee46698331101e02944168c8d19da0fec112403382f216342cb800907c635140be83a321ea1ea2004cd4500d6002414d806b00120ed423b4009806605f40bc800900b631ba019ccd3001200d401c80c9006500e61df8d4c806b00e401a403382f205ec4cb817d02f626a40198950807305f40bb817900722754019895e807305f40bb8179007200dc4ab408789a6021a01ac17d02ee05e450d89cf006a256a0fec3bf154d02c604f8cd280d70c34182829d1a8a357c69685f50162257403584eb02f205ec16b82a11a9a31bc06083bf08b64132058cd4503fa356418685930626163412684931976119c058895d05ae0a846a683bf18dd07f60fe8cd302f205ec04f8cbb08fa03020e8c7e310ee09b40e886130c2218cc37b879685af05dc0bc802d05ae044a058c17902f62ca44f980b1137512662f2894888ef271467844658bd2224a227c20100c50c5e30c87e485af144c28b81fc854300940a7c17d02f21b5c0a7805485370c34182851100d60a6c227830d060a00b414d429f82f205ec23d80c084c70f5419b425f86e643fa12dc5a7162907f60fe817702f20c341828615053a00b408841fd8b0a0a7a024c6631529002618b83050b0a165c12f840f04b6083c00484770b263ab41c5865f04c6168c0fe87c50eb6012419b874908ca32844eb849884c7165c18b865f0b260e2c18f8749123623ec31c892283fb002423b825f0b0a165c207825b062e0c141078ead0006164c2cb838b062e0c14107830d0002168c65b804903e60cdc0fe87490e1a119431f8c9884b705f40bb830d062e01ec16b825a84bf16142cb825f054212cc1a784150e46276413142a186420c3418b8615054232dc0f98b210ed91c8e2c285972102105212fc25f0e46098c84089da8e47276c192825f061a0c5c4e380230e45271e12f89d9138d276e12f82a1005243e44e349d9861a0c5c19090350e4522360ff806290bf0fec0ff885e8e9322343a48d6484bf00241898317060a097c4e8c20f033d26b60da8198839f17dc0e740098012344a12dc02900461c8c13140099a9a096c0ea8d490b6e34b42fb858502fa05dc2cb8317060a103c105807f03f6275c004488d8e9235cc1b08c40801305f40bb817b039e26b44b68a2d0fba40b41a0834506a20024067801b1871186680b8bfc80930c3418b80490c3207ca3e2c263089e18523d4ccfd014a3372131c585061a163418282628edb0c3418b81f3004a1db23aec09f19751c3e6a880a719a518562c2830d0b1a0c1414e851900d50a862c2830d0b1a0c14446425b84b60a8430a875d089d185630a830d062e07cc150825b06421c3c3aec029192d1c3e2c2817702f216340898cb70a3118563e282a0889f05dc0bc830d060a01d422742a184b60c5c182820b064216140be8177061a163414d806b0a3e32dc0f98c97004601e2131c2a10a3e01aa12dc58504c60c4c186858d060a096c30a875b053a1b0403584b30a3118561318313060a096c190830d062e185425990f90e1e1c8e65b81f28e1f16142c6802513a1185619086c10b461c3c386806a84c7165c19082631d3618542d14263860a16143ae87a90b2e017420a831704160c4c0bb817b04c61c8c4d68a2d15ba033466947a986260c3418b830513b11c8e189830504c605f40bb83fb0f5236643918ae293b307fc1008d0e8eff17c43bf49d787e60fec64e49d38cc6108a4e8c51b03f9205640a81ce939b01dc405488d853622324e4c3fd068927160548d508a8b0d642db85448747053c2c68597064e0f8c191830d060a000c4d183a3138911960be817708c925ae2f881d092bb334c0528cf08cc307e443d414f809207bc0a780028c7f1d2418b85970cc20c9c2c98389139218fc24c8ca707fa360a3a4c749189a0d646c1463f8b2e0c9c2c983890e92192c24c8af10c7e2eba232ca2b08ca25ac032895c88cb05f40bb84649393165c2c28417064e164c1c48cab18a2361c1ac83fd0931271e2c2817d02ee165c207807a83fb164c2c28177061a165c182806b03fa0a6a0c8c3590321271614d806a938711fc2428150850f0a1c11781c88de3049409583730de2061225dc5610975270609286e8903b26e40cf82ed020106fe0df881d004126fe1ab916489230efc826435f8dd20d7c24849bd87fa191a4dcc19d0452067a39dc73b0cee34bc39f49b7846a02724d5c17f0d29268e19191588eb30b9c3ac47f591621fd414a4107820e000a21fc19b04b5026621f8098913706fc0c143f7845e0fda40ec23103051efe16181408d0b09dc342456d83f6) (ReplayFast.packedGroup 6 0x1a34452828302120b0413c82df0e260a6419c42df8bf2188c21a858f05060ce4141875313321ba213cc5f90e6208cc0d581010e321c4c3aa87530a0a09e42c786550dd109e647d865e821b17e439887130e2214cc2af810d0a350426398868d0bf218944528283021209e438c87130aba0bac35a427985720b7c2c28279087d0426398868d196e14ac084422b8002020403d822b111114ae1928321097a136c3f786b30e2104264ac85f90e62189421b868d021214ac47786e1108a14cc0a8452b830625642fc87310c4a10dc51c441d89ca0e1a084c9590bf21cc431284370d1a2294141841d0afe042436086e8883b17e439886250d1a174c0c1406590b2254c4a68065129d0d4e7308e591cbe1ef472d41098afe1db2068c3530cbd033e06780d701a226844cf89930a9a2692067c109146a1544067852b135e26c44d98761083a05c251aca37146a28ec2a6c54d083a1d8c0b84a5391de2c340a4450b8632142c0a8463b8bca18ea528c385188625840e380bb0041293612c825702010c762fe8511075d0bce1ea831d05e62932230c43708c1293e1a881528f1f17943c7864b215929366708337085e1632525c1ff141d29260ea8b4c948b028476e4a418496031211cc023011e08e251ec1f920762f6214dc1c7070a0a6a4ffc12f21e914f6289802d0762101c200845708b226fc26b853d02a113862b6901713d1097e1b985d909c2097a4fcc3fd04aa08043e4897b0c8927ce21a84e50711275e20384010b1a275c1828ce08c670dcc31949b58e6218924d3c6ff0c8d23c670d88058142388a3a5ce1b013e387203ec07b0e9601f23d1c1ff0efe220c40b411ba0e6411c01f833102361e8a295c9b501ae269a214c42910091496292852b0a4e14a44fc452b8a4a27cc2978bbc8a4b1494295852d13fd23a6005800d118d1db63a8876d0dd123360528f3280bf23a4466805f11e1246e26d84be88431084292891a947308dc32f40dd81660372519c5810b1e12e24afc95f105528c61e681508e2317e43884a2f805a141c2c0857d04460ec4516c5fb07cd20962d98824850f092c855897f050e1a4a24bc5e5092d28ae09780be944b00ac13a431988b2115c09ec4af08e60542087c663021e0c6202bc055027a015a1f2d0ff086a0f92511c59b22c92886217843d00f5219e2cb85af07fa219a50fc3f315260b4a319c34d069618cc10144bb869a12ec1a54a1d8a260e4a266c5650999286e0da897e943314f42444a178b3207ca50ac4190ce1278616389e09373249c4dc810082f319940bc439ba1920e6a4e5c4fd1395284644482ed02210e6e1cd8247020106660d882570331075e2f481d6941f16a41fe84989417008c65c4a09940e400c3349000940f19b43359006940b029c0518eb0909317bc424850894070fd458e8ce08a1317bc28444e98bde13a2212c4b304d3116422a834f0f6e156c29886ef02a1037613480d101b9103615c840c818f109406341578ec6106c0ab49fd8ab610b40a848538bbe214c2ed42038ac2080a33fc37309660d2412f867f08b127de013827484130bfc185820892b7198c4ad49f5878a076c30949f187ea0d024f7cbf908da0dcc4f6c56113ad27ae2b283a8819716bc3bf83fd019515261e285488797169c33186c3079527a60fd8a9e8c4317cc31049e5850a0722401c3611005278e21a838a93bf0efc4eec3f30d89276e81d87e4826304041238131218527663ce806693af0cdc87f842d0b1927561a5834d085a0c324e3c8a10a820c7c0018187008e271a4e7c7750ce1271e161813e938b0f144ba49c3803e006421e8386937f044c2668116936f26dc2cf49bb87ea1dda4dbc7df10220d0c197c495215e0cba4d4c5e9077a1eca0ebc3bd03ad26761f983bd0d89200e1f9880313371f7c33849978f620ed41f483b90d8902d63ef8811068202d4196498b83fe40aa4b7c09300a9257e81682d292af11ec675477386ae255c3b9495d88fa33aa09dc13b0181256e2d9859e92af45844c6495189ba03021c9c4590726115a4a4c2f102cd09e611b8279020124c62c784db069a105a491c2ff0616083a459c6671be9087e23e845482e305c429788b3043d175611b85d49237132c19490e691f71b840a845d58baa171a44fc539086a054214fc439053d04ae34a812a912712c422c488985720b8408041238cda048a43dc19b033a06140c1800985ce0022423c31d055e0554131481d88de05423e2c3d705ad1ef61f981fb213d064e0c99017039d1ea621989b68f2f10bc0a8476d8622197a3aec4b5069d1d666f483571bd516ee2dd8de91bd60d5c6f845bb8b761d3e1b083651f551d267738eeb093a3ba2391c58d21fd1c3e1ef8ce08e1b12bc0a8454b8a9604a237bcc091ead1b5e7d983bf1f991b4e72482931c451ade18583110499039e14080e68d2f11ec2494685869e1edc2ad81508cff156c298846f06b605440aa8c26857b044c15e829c8c7f16a44df45478bda16c42a34633885a0df61be83368887115422184588c5b11e42494619864a32da30ac321169a071c34b861186f60072277c4ef154222242f48f9c8b8716dc84b887a8b2f16bc2e140098012211a2c9c0090eb1163600489c28b0b00244ce439380120e4a249c009131511de004899a881b002434243a3801220721cdc00912610db6004867e842b))) (q (q (ReplayFast.packedGroup 6 0x1cfc16281868ef73e0479682931f8d1db635b82c1858207ca3b1c47908a517860c38605104d08ce11985e08ec312bc25587490ec20dbc19b4761895e12ac3a4813d19c11d661178b0e8a7b05644c442a580560bac0a882a507610426204853c80fb00ac03e8109069514d641f853503bd12d61b790fe81bb12d406e475586e604e20cbcce1032e43fa1bfc37f02a10c763a48473063a1e5c19b474f86e634123a4c3d314611ce62ac8561075d1cd63e081288e4f257c26043b790660eda38bc5af0b2e1c0e1fe8a0c8993031426480c08dc3029c77146df814a3bea32fc3c50cbd1aee2f385eb1f3d16fe2df832c8d6b1c7c17842eb8a0e0baa359cfb91efe0a4c79546b184a2301c72886b08cbf4284136465d9df6029479846599dca19560528f1689930a0426446539f0e376c0ad8f468c5706bc0d881008c470924080461f9e8a029478a425b87961c5412d45df8e6a1a3a2e9c49d112101862d885ef00c111163318a0880ef17dc12d88231016093c069879f00ee067c1a884448ba319a42f988228b0b17c48414577817a181a2b5c6650bea2172061c0c3017e1bbc50c456587fa279c15a4275805a09d22abc47b1405155624a84eb0f8d15460168517023115361ac8a74898f16dc3c043b79026159a199c53915860ccc51683b6874b0c84885430f809e0e920ccc1bb0dbe176c2d0859503320c3c263454b804a25da2a1c323185914be1b2800e8a570fec0ff909e8a4b076c06c44e5869627b41a644d9890e030a269c7370c49132e1fe8830898b0fcc418440b88160542261c5fd163512de1b884ab069912b60d2856c893306740cf81a103ea12621e1c3710fa905961e181650ad20d3a13dc28504f512862d28fd4893f199c3368fee89330fe459b8152888b1f9c1a543eb87d619641a540ed87f61e8a073c0ed01ce090c86090fe8853177c32e85d881e703cc0ff898685d713fc0a840718db2215c35f82eb00e1108610087f0883f07340e281c10201086629982190a3d107636c81470bbe10ec1c4441b88f643fa208c4ab0532077a101c7a506ea03e4101834a81f303e42bc440d86ae29cc85b898c87e30c0c50840d98bd603621f1c4811329096e331825a86a717bc50f433b89ca24c2183c3fb1091048e2f9812285f71d3c3ac417182e2061a059c2b701650bc62f589f485c719b438142df8be21eaa165c667140d0ad62f8877a853314cc4fe428d89be227a13cc56b115509ce2f8886a809b1694026422b8b5e1262110c669110907a636c868d058a13420e6c2490e721da20cac2b507be07bc07887470baa436c0b84015887a005445e4175888a066a0b8c18319c20cdc13985d50c5505be2d789c882cf1b0435d87171466159426d815082b716ac2084157814a3bfa09cc90b0bb104860528e5c8223135c4a8410d810a0f14183410989b210f40a840f39ce207ec73e40df8bde205206ec4ad02a1035e0508ed6819f16c44fc40c79d523a841df8e1681670b34297854a810f1d240438f6f093e3de2043c4a1094a3daa032cf8501523c82009c1cd08b1001e2fc80070b45003620f8652800f229408482c10e621a342fc832306420c7c1928111000e004c032800d092a021c18182ba8113161c2c783e2810f0a0c080840d05ca1c4436086e90b0e259a032c5f90e321c4c2ae851b0b1214cc311805f8466197a009c41d086a2642006c731114a1a34141810902220c9419182c10bf2003417181010466188c0b3810c801b1cc4452868d0506042408882c10bf2004c0f7805f0272188c119810105ca0484398868d0cde14ac006893511ca02cc46d405f850607bc192831f0646017c38882e50671017e299851b0b020f8a009c24b11490036476892b127e24d448f894102de155c3b18420800f229408482c10e621a3414181e90466040416585d10ba6187c37088ef0b7200040888325064217e4300866f0dda092c0788139001a1c643898f410aba0654009833b1156020404c812100be033c00388d51232244448688df121e134c3b1841b02e1001e00388d1119e231c46588c901ae02cc75a40078a4a01943b182fb0aee24ec47b890911ce2374059800680cb05d403291450e4e249448188f71212239c49788dd098a085c13382ab010e031a032c08900ca0ab449240cf851a1544475408980ca23cc11088d680cb05d4262842880bf1494476892b127e24d449988d3123e2454472816f0aaa03cc2658156801b04240f4861f0e62044445282c104961a342e980f1027214941b68283046604042e886550dc223bc19283230c0219bc376828b05ca0b8c20682e10e2213ac032851b0a8615642ad812104561f0c0448727116222dc1f88a01001a23b4480890711a6017c46d406585160c941908323050615f43af84b70456026409080890e4e22c445b83f1140200344768901120e234c4a088db0aae017e066815a801b003448e88e1120a235c26180dc801b0c8419184c5019e0d4c032805f001a09c406f4089924a252c48188f7121224fc46e88e9011107a639888a50d1a0a0c084831f064617e431189ab067203c42ee843507c614cc3fb82e50e210446452810905821cc434682830bf209e431182df03d205fc088401385de004a088c00112fe0ce4078860b05ca0bc408841e9863e0c8c2fc87310e261c4414c853303d20f8a16fc7310bf2) (ReplayFast.packedGroup 6 0x106c03788af0c321a6c1f18f5b1cde3d7c1c88f5c87c7092c828847d07c625e220dc69b1ea20dcc20d48af86da39bc7af8f61111a3d1a358c5ad0d61217e4a281b503360b9c0db820e80df0c84037800280c316c403046b18bea217a18ec46f063909be2c3826e829f16bc0a7441d8b5e22ba0e6c1cd0839100e1ea8402886b16d43584333886a0cca208c41119850fc618083f0837706ec371441f802e107a09ec46f0279196e2e3865a8ba716cc2e9473f8a7e1cfa210c5b108410cee2bf833a91a30284468481581522052396c5310e59005e00b897e8e7b0f5439e44458d3211124c0c5f9136915de161857683a3179c0e842738b6209ca3aac5ab13011b9e3e8826906ef12ac1bb407380e61d5464483110dcd26ce4d98f029393027c76249b38b5a0fec830450b814a3bb2096c4fd052604b2281c50b0a060c620ddc6e71b6206ec0ce426f826609ba3e8c5031a5d18f62fb84fd0fa218f483049b19cba027c72a49af9e06269e04f8ed6934b3c1404f8ed8911b0fec446469b9dca027c75d456d8b021a6a09ac0250afa04d428189be84570d5c1154405880a15e2251c56d09460bf24b1c0a11da125360ea828b1299051e3a68963028d268661d8fbc86ef12bc1bb499f813e37324ccc09f1de92656765809f1ded264e49f8ef8932300a458f498798ce3eba4bbc029025e1fb24b3c90d1f09257e0518ecf013e3bea224c80b20c240b4224834492a714e424549519d8e027c778466b83aa27fa11ec8ab047a0d6a266c66b1f1901d609780250a2a42a403a84cd112d1cce3998118929f3b1404f8eee929b1ebc6928958929717e439887af12b226d4389843701a125060538efc927f027c766437b8bba08f41bd8dee9277412c11249358c921fa2498cfc911af029c77c467f87f60c6a25ac35907e617bc46b41d38bee074a04cc25501321f3424a905708b213ac28440138cfe0dcc25a847908de01cc0098437198d24be3318fb4874b15841d2492ba0521dfa464c66b0cce3fb2081c6671f8503fe0fc8103212a01a407e80ff213d040e2fb87dd1056040c3f245e98bd22322492c3fd0402097a081c1030759247e1278aa4923b199c72243918cc60e4248cc5e916751e6e3cd8254922b076c4f449118bd6208a051c0a3121f029c75a490d814e3bba2c2c5b10b09242e0fd85f10b6240aa484c1fb180d24161ac80b49207199c7da462f814239522b1c563057d0bde4eb846c82ab0f5c17b862f02aa0cda2c2c1fb0b09240605080a51d69186e258861b08a51ce6288845908ae135c2fe83d50e720c7247dc0a51ded22be1f988ae91ef0d4419b88f387721302475c487000d05f61df817c829f17bc0a746ff87e602c422d86fe91d30d6446b41a7890e0a446708351034d239e04f8eb889930fa4264410f88b6043a3a7c74f0a69043e2d3810e89b712fc26d868c8c23184479c43918b5a0e4206ec0dd0b05235e54488d706810b4e1f982d311cb32f41d648e18be6208c3bc880b108607fc15a880707f6269a46fc3f3075914062808ce491bb0fd43c047078be61c1c1d6437782a20ddc1ad47778b5e0fcc3bb46fb88f61bec85946718ce22a2446bc81908b620b46d148d58c963cd22aec55d04f9234e1f98a1505f9053e1f9814e91a3027c76f48cf9e6e232e3328f3a9153199c79b47bd83f60fcc12f477187e61a0a380c3250b4611f4075870b11dd097e2db8843115101ce3b8807304be332237fc4570df71154275849506a512d625a81dc8a6b14d466142dd8b6e17cc0fd83f300c20b7437e87010c8e0dac1d642dd87e607ec2db85f30f7a074c37d82dc80c307ec2f9902b20c21bfc03048c9877a38621adc35b0699195e7338615a06a388a308c6631e6d09063e783b6845b275419b4127849642ac2438126839b06d44a28241045a09640e6422d8336051c36c822d10a508860cd819d03ea093c0318b4304410b562d681a1033606740fa824f05a9005e1258291002e13622e1c11f0e3e0ee456d441f8496121c2688286883312741b087650832109a04cc3fd0402170a037c1c70e521854813861100de02620e6c1cd083e040432b8146918f0c248614199864a168c34b81b5033206142cc862d049910762de81b50c5a10722b2c5af0ac914d625984af095611e429a84b502a10d6e1ad834a916f0d443ff48b18486173a07dc49501f522ae2808d2e914b16a41ab81d687230fec1c8463f8bd2218a1bfc38306fd03ee22d863e803703ec00d489f8a82011c09f472d88a21cb206dc0db07fa0fec7fc48898aba1b02442c5b71db521ae1f986cc857b0af408c485985720a72424cfd7014e3bfa410c8211d690d6e255835a908b15840a848319e42209e0528eee903b3ce40528f02851b0a341a54815814e3b7a3fbc4f709fa3cc23f8cf2101423b123f7cf3b0fcf029478247d586c2056c84886708f873e247f582931e691ae65778b4301ed09f635c827d0d811f0686d81708e7b17ec31445738ae6019a02bc02700ad10ee21d8262881710f419b44038bf61cf21a3c403081508fe23d823f066a0dd43e0847b095e0cd41b783470632054429b84c88cb7098c32d4109805a144c08483b0888713fc662401388e604f4009850b08860d223e0c46f06e20cd23d5c76108aa0cdc1b782eb08b11e9629c881c85d711bc17547978c9607ec292473f820a)) (q (ReplayFast.packedGroup 6 0x268c0b283a70d66010487c83210b4617ec1d58f2b07d605145238a430c6a28fa203c4ff08a204ea200c27b217d0e9e41e800a82f717944e2400b801605ec746423f8b4e218a0bdc00b1df2002c0bd8697127d05ee0bd800b1df105ee005817b047e3f4c1d3840082f7002c77c800b02f6002c7e8823f0c32002c1288aa50f9240a47c182011f9a027c13680a51d9a38f403a8f2e847f08fc1b6850a847f002c11f840082f705ec21343c98b4642ac4bf847d01d61c2c4d5434f8cd23f4a11fc00b1df208fc0058fcb1f06080412885b50be21d541dd86c7127d08fe2038435001613947aa85bd047e12541e4423f847e0d3a1e4c00b1f963f3c7e986c30791151e2f8888a89cb002c7aa800b1df21a641af893e886b10d4285800b077616b419082690b7a139465b84951e123c3c7898dd11e220d942f289cc8a17002c7aa44e5801616b41908cb7014a3cbc675908b02ee116c7d68fcd138a38f221ac00b1df2002c21a895d127d10d60058427814a3cba203c00b080310947e843058ec21eac1a6834f080e0c121ddc6631f9d0e7614982b483bb0774480416b93d605aa1ccc5f1052619a42d6898a872710046d5428d8a2600b41c9406387d2018a084c1090a2609a44fd8457095e0e741464391884a3ce21bdc0a51e410c660ff896485b717f44fd4241805e000a11ac2350de508fe3db88af0cf9077625b847b047e07720c7d0ab21f211f4075824b13c20312060c47d050d01de27280c08017002c72e842500ed03563e687e304e501de06a861901aa01dc00585b10bde048404f8e971cce3954128895712ba39ec183900e81ab01dc0c4826100163a6474b87450cd209441068e7b03f62b8c21a818b00d30354513400b8bde002c25980770b620fec10083bb09d6063c1cc400b80d225c42f7800b1e06002c1208697134d09060348077135e3fa47db881d00ea08041db8e470ef209b47c6400b80d201dc18c862d0482110477f8ef507f608041db83bd0f3e1f3c593842100ce0954324864b001606841bd8efc848301a403b80a5013e0e4416d89b30482220216dcceb12ba116c4cc842705b50e460ab895d1da50c6603b8069071e0c641c880131dfe3c0477e83fb0a150e4618c8f011dfe0e4477a431980ee01a41c7809f0632004c34b8ed31daa3b44213850b8402198c1fc43198b6a08046038307a02a1f3c40586631fce0edc7da406980d212cc03b85b104020eec2758509031f0c1c4158743202a247c360406980d20c6403b40d387ee0312034c07700d20eec27580d280d301dc2f785b100d2027c100850b031e2a940d0897f1041142e1fd87cd0f92415c4bd85090c8e13ac07589af0e8a2692034c07709d216c42f7806887ef06141fb8186889f17dc2f98f90874f0944334854681a714241d3882b01a62272034c8230f3e1f3c1fd8201154a034c03443199e0a3c0c1fd844e85ab3f943328fe082fb3e2c3328f8e8287142c78f4077828605f416a807711a226d403b842504d212bc255850102a208fc4d9831906be15e640e86630c220a660528f00847f08fc85982990af10c6603b8321084a1a4c40e85a7123225c40abc1571e6901de19084250d2601dc4d7894f0632198c3868999162e14d45908fe71d2a1d2c403c1db01d91c36675845b13ce02c4213809f07f63972213c3fb1ca90c664a785f70a2a09a42558427133203e418c4427884a27b44d7407799d6116c190842512ae445c4ae8077084e201c3318e970e1a391a403ce951c8a1c361fd80b080ef25744ab8321084a1a4c13484950e1a3bd47448fb71f6a3dfc2d380768e1b0c8488b84250d26201c7c68e470bee1c32403c321222e169c48c8807127717bc497480792e2390a349cefd1d22027c0528ed11e66255c67591171f62116c7c38e41077e0fec49d42d582fa050c349880711a20b544dac9011d710b562128807103a0d7c16a49b39dea029479540c1840612dc0604895814a3ce216ac4e90fde17cc2d3880b112a217442a82d5014a26cc09042d585aa3cda4d9c4fd1365201e21285ef2116201c4d789a50e96169c334892f133214d443d822d03420d441e58f01013e3b52403c42506be13a42728425100e3edc7448f7f136a3ee21afc47d16d20d7a403d08b0bde10944e385a7100e40941df897b1c1e39243588e329333266476449ed8b4e201c1df89e7a1161d2a4eacfb70cd23ee24e3ce470e1b0efc2d288068d27050c7488f87084a1c321afc24b06be1a4a386cfe3111a3f92060d0c908f608fc85f89c70181139625b820309ca11ec1b7826f0e1926d62d388e0925f0efc403c85d208e2d1c59b832c84b7067c0cd824f0342096a0bec80702fa3d7c0bd865882fb050c7ac88070d363b940528f1719d625744ab807508b63d1c7ae8f511c5217dc331817c900f050c49784b3077613ac34d8f59043e39bc7b08f5d0cca201a497c1431eb224bc737470d8e1a11524bcc6970d3524be7b088391ebe169c4708f468af7335c1df8e28884f24bc7db42d5809225ec36186690e8a0f2416a84950af6109a457c57f082914ae2fb8de689d313a433286631fe113a67f686691fdd12467f586651fcd106e20d8a451d65106e04f80a51d6d050e1b68321083622bc25985a30776115434d85e309d6116c7a38ee5014a39bc78b81ff0a5613a4248828b0286152c71448af86da) (q (ReplayFast.packedGroup 6 0x68e1fe87e883270fa4144418f834a10620b1c35702c506362cf87df102210320b1c1630765062e3f290170cc105ce1b089ce816b02d42cf41658772047a0b1d0b70ffd05368148570825b14241fd81ff12e60ad2076c64906d101de3cc806680c30184005893080c3080c030406f8bee3852030c12d00c20c84001816302ca03b40b99117005201bc03b8941077e062c0a6876b12e21e5c74940779c82383c2d584310cda39244b880771c8505ce190806f025a018479985ab02e6195c1df81231e7625c43cb8f34831716ac2fb814a82e717dc0fc843111521b1c50240ed82c60c84001806f1e563ec40148e8902e601bc7d883210cda3ee465b80ed1f6505ce2d5843082cb0184096890d02c70c84001800b1e623ebc88b80291c7e3e14747814d877e043a0a5c3bf17b904b609685bd181104f62d28e40825b002c2de8f5681a7092c06940ed8b5603b418a81d50f9222e40c1410f8cfe415c06a40f78bde2d1a06bc64b0a4901f60fc817280ef0ef4325842080e7232441d40638b5a16947f1406181521b7c005c4250015012613e81650dd5004e14984fd0c7a1c1a006c7a900f1002e0068f0300160c8405291131e7100360098eef0092035c77c80771dca16d46688cd50b7207ec0398f0501ee19a43a28ef500c6373448c81fb0bee01842e2890b084616144bd82a9051e086c0d186431546223c006406380c61ca2039c00b0642186477f9035047a387478081db13a5004e03e807304a207ec60387c90f9625ec44c86b900e601f4024807700261fbc0a5818a80fb002c190911306f501ce024800b00fa10141b98bf908da01cc09e8411066901f603b8f510b5a3d1c02480d71eaa004c03e88390642029478b859f222e15ea009c0d70016043c0968013047a0eec44340138bee16d406b80130c3205340a5830712110536005826906ee14041a5412d801609a41bb85011391043e005826906ee140434d410983b6108a07bc74f00e7002c1bc840506e62fe4236813d066a01cc1ad40d780160de40b1407d8bee17d47e940498016420403e804900ee1ff42f885350cb207ec06b8f031dfa3c04331880b084640540ea815b030e373411d810f0d45035e03b804900fa196429a80f71e721a5c06b40f783f6301c3e4902913d207540c381830d2e1adc101905a80fb3bbc02486971391012603b800b0ffa05347728ef51dde420477e85f11e060c8476f807d1e02198c0248801121620b440882931e0a04240e98ef880fb3b7c77e8f0300fa3be40968f0501ee37340dd84ac81ef3c0c0968f0503f6002c19080f7032606dc0d081bb031a1a740c7881120ae074e2b38cb71dfd063e77e87e310de40444f485cb05160754325818e83771f343e4881120ae40a42b3901113d2253477f41b79d6a060c12281d50e8227a404787e31c3a1e4c1df903883273bf4400890b0846204482b828b03aa159c0c7c94b1dfd053600590810299062e2748886829b05341bd818b103a07ec60387cf014a15e43558f3283170dec0a680770ffa01f40c5889503f6301c3e7818f1f960d3c355418f83f6301c3e780a50ba23cea0c5c1fb103a01f41288c070f921f3c81489b3084e064c0e981d50516252c05283b71e69053603b86548213002c01584090a22193a07bc00b0e5e063a03ec00b0056102445a84af00fa13fc23a83b10a7e20fa039c3dd00e501de084800b00ee420476f407781ee002c20284b70212140c03b88e681ef053407b414b8dce002a07bc14b0212002c41b80f7031600d47978f2b1e7216b4190892f0c29062e2fd81e081ef04240a5883710fa062c79d8f391e663cd4110823f0932068444c824f02a61c5407b418b8296002c1bc887102c710241c986810549052e084814b0016058c29a84b7162e1014281861110f608b47998f3502d3068452741638212052c005816302d2420479c414b836e0de430c814b001505a62d685f10016420416d800b06423cbc7998f2b196e3cd446a83bd206a388c0ed892f0b7e18441a888ab06b5058e0848f21029b002c090c02921f104260848121014a3bbc77c8f03025a3c12090c1dd0212029400588270be23be478181210c320de40db814b847a06ec0da885282433bd41908efd02423c04331825b03ea32dc77f83bd07fd048619083c912010426077800b081222d425584af00fa162415240699be20bf46f94041877e188201ac5ef0a8d002e01a800b0212399a01ac121001700d4182800a806b01a40c58035041a01a41d38441067a03bc02081690d3212cc0b18ee51dde3c1410085f10b6215c41498ae714520c5c3ee814d0296405425482551096099c3f9825282d30e9c0b4403580d200d40c5c1091dbd00d61d3803502d301a47778f0307323c12034c10900d21a64052839082cb0c043ad416382d2058c17486c0806b12cc1b68035069a160c3db85bd06760e32034c109112a0e9c0b2810904c208341d580a51e2e0d7c1288201031601a456f43ab874e22ec084816504c20834052835f9e763c5c12882010e8a2b8a0b2c109112a0594084834b814a239a0b2c1090b7a217c005854302ca0d3433e90c907d505961d3885f06be13a400585430b7a059487c81090956100420385ad0642168c22b85e30756116c45b834a82130424005416590be0e9c00586810eae05921f5d0c10b0e137c09d41658016) (ReplayFast.packedGroup 6 0x19d4267820d03f61f5405d8404837f121c00b828682ab062c2ce8123061600c42db833d031216e418781550426065410680cf0786101433a81fb01aa097c3ef87dd068227a4139835106ba07543e48337030e25ec55d86450f0a2c220c5ce13061601942db81950f0e431a067c487052225fc12590ba8177130c010c12301aa415c3ce87df03f622c42db833d0dda13fc1fe8265048e0d040338351010643fc10880bb004206fc0d081010316033c3a9828b0c96170445f8b070e360c4c10944cf8f1a3f52261c7671d1d10164598dee857f15f42868751057d0f0e7c286671f150c2e185802f163d0c2e261812281cf1c14073887e829b1e9c0c388a120e1049e7e386651f85048e34b81230c020534093422590120f0c20281508247048c4244127863e1af40938f85121a049e08282a51342049c7e4814f8b6e03541f987df20ae08944538340824f235c0a780d520ae049a0a7c14f1e090b8e2718e7a8597431c746427ba18e3a2a095c3d906f9049e27b88de820b121c855829112fe21d41258127020a04aa0a6c14d04f60f5443a830a84f706240a682f705f213c443e82a51f1206243fe82ca829b18cc01a818900c21494267831f222601940c480610a4a09ec267831f22260a94171814c899f0a9401a8967099e3f542d590c71d1d133e4a080a70b56431c72e427b83120c7c0308525099e444c13d861e899f3e3c01a82a51fca16ac267414d9faa3cc40a687d88a7b12b46e9453b9016431c80a8dc5095a3a42267d0c71d310b2e8638e928247062430082cb09e2048c17c84ce8a1737bc2568fd4899f06242858709099d14ae70a8e7a8a17062430084f113de0a9428586bb1fba14ac7c288230ef214ec48a8e3e8a772c842b88f308a17062430084f1054a142c2db89ef1875142e18285e710461de40538eef0a16245470e450b964215c476f44cf831218042788e99054a133c81290290a1514d60c3818507ee1d6408b450b9cf607ec2b8826d1cce2c8470744f1802e142c29244ef830a0a14515412389e2048c277852b8b6e3ef2277c1231fba0a942778fc90a5622b431f44ef82462644747412389e20c1409185b71875048e09182e393222052091c60109de39ec2a7866d10ba216c81290b110d240a40918e950e3e33cc30782e30c6e073a278c60109de0c7c2788633054a3f747478fd522261f64858852a89e30c7c2789113102914ae7c28fd91f923cc414987f700710b2e16589668a4b42ac4bf84d9045e27921e9c1890402194a1bfc3d3066e3384242837e87a70f4c1e6837f0e45049609286ea89c716dc734441f87ee430a11dc185030608ec0ea84e2861f228c5a6830f14a10b2e2f581f9083e16c436382cb218d142e243829112fe21d412585d70e7e1a42281c5ab0b6e3efa20fc189083e0a942f585b1218d13fe0c3818503aa068451e42558cce095225dc00b0975068e2d781a289fb008c3f6432f8bf2230a18bc32f1f090b2e1658316882700a420944e5864a000a26cc24b09b107160e2905289c719942e144d78bde1ef20e8c1db03a112fe2d288e0896f15f42b644b587ba1214670407780ee0eb2259c26d0fb60bc2201c5e713890c2e0d683d50806331c32d805f061614ea257c893137d099e3e78266894b256c2528361190510ee1fe834080d701ac2f9852a80d738242fa8de080bf01ac21d805e895716a41ab867084cf204c40f826682830bfc0a041a78b36167471f8e1b0cce069c72244a98c5e399a24fc27503e1126676c85f51d8911b64b18f32825b126c09641498c920522203ce450cca392214cc8cf080e0a6207ec49501f9119646889b4863b11cc28885210ac60c7222ec5ef0be23e0a225c02d108d1076016841c88933f243368fd2888b3f3c3328fd2854b127c15244359bde19b46fc442787d21ec433c4425862a3f9a211c99f1b9505ce2d481728843087c2aa80ea83d31b6434681e90e7510762fd8a1c883317d411f441187ea0d6459540fd83fe0ff42d78565068a03f485e440d87aa1e9a204c5e3047d101e33287ee82ab17f40aa43a98a260ea4662853d05110ffe273838a87d71dfc44186b0879323ec79643bb878a0eca1dbc0a71e010ece0ff80d6875721fc2718a2a874f002c2b74399902a19721c9c5af0ee10e4617c8e3c871b00ac7c1436988b20da422b43899f8e19a47e24381a1023cb21bdcddb10063e1a1bcc5ef0eed0dde192903486e716b42d78fc486d70d648548ceb06d3125422d8a2286bf44942e6435b8c761e0c260434f87e611921a5c5a90b663f8a19dc44b089a0d4a02fc73d00be01aa13dc0a90dc106e62f8913e81c717b42f88f8e803f09ec13f81b9003e038c26f89c285730a7415c88c685b716bc16d40a38146254219ac08f0e810cbe3368f8e862f1114504866520090c1e3968070860b029c78242db8b5a16947fe42a59fba19947ec428f9faa3ebc7eb87b91c7d04e62c786dd070204e2134c35706b2381211bcaef06d608920bac175046e1aba133c357065e263212dc4fd083902d61ac80b484ab11744e242538bde0fcc2d78448847f0d644db423d877e1eca110c5af0969086e289845708b2135c25f8561145d080e1c4813883c31ec41da83e907721a0a0efc7750f0104b6814882d0259077624d9095103220ac13241d383b61dfa0ddc56b0e3e21ca0dbc51303bd))))) (q (q (q (ReplayFast.packedGroup 6 0x8fa054c409120900ee01d908b045d00ee0c4822f057e0304077800b006602ac4d180a9006a0acc01d831b031208bc060803305962134748823d1c1d0b2e0c4822f018200cc1fa90c70596101a054c00b0a0500ee0be800b00760c1405442bf845e0c9488b82be837f00cc22281be86373f0c7e38e8b062f1994863430b9bea19946fc42b3806600d42228210807734ac0be8e7f1c6a34cc7c98ddf077e02148368b471046167c27684f307de1e544088b49007618c41598363025102a60be8dc3015236fa182c35911d2167c1fa88110c62383215fc22f13460f8c2d8822f001619d40198035060a0c2c7c08deb1d160afc71d430b845e00cc4748ddb05ba37e2182c033006a08bc0058ded1f76111470a81df07fa3a0217bc24b07ee080a171cfb91f6621847da42678afe15642ae422f806608bc152859b0b3a0c2c18b422f8b6208bc0198f851fba17d470a425f8bea431a117c5b1121a00cc11785f5060908be70a890c840304bc012898f112d072612381eb030d056e019844f1c2904fe0fc89da81630edc7ec40a987ea1b3204cc3c50f2d01d61b2852f0aea18c2030c26702b500ce41e803300160c9401080611f563e047dd80991c7640d403a86751d1603fc796409981aa01be408905703f90186010803300de01840548099050e04fc7e780b11c7904fe0fd8033050e002c192903500ea19d47468f2f01aa1e745558ef8816307ec14383250dda063c40985a3117e0f14259867306610266192859d1f060fcc0588e33206a39ec1008099034203c47c48177114a20ac12f8f86816302c4413810f88b6033e6758f2081533eb41438f7e80c314044ae90ab04060b1c09f804509c900ce41e80a900de166c2ce82f7006602a4067806f06ba25fc0d0824b2156166c2ce8189039201844b8810f0e5e0c2c7c48e7b077a1e6c33f41c98b3616741858f80821f08bc0f9896906121da40e440cf815201bc2cd859d06163e0a054c03300de008405482e312e20f0c09580d520ae043c261872f019e0c3a087c10f0a120ef42268fd6819f0f0c06a905710220efc3188b37063500ce0378033069242ac4bf81ef0342033c1ba835b12fe06842cd859d06163e2419d8f8686b73f2c7c1835b1f990dd6037835d8b361674010830b1efd0d6e1ab84a2819f0d2401990ab03de0cf4037859b0b3a008406782f786160bda1a4c06f00420f0c17183490256133c1ab80d507e6266a1a4c02100de0b8c1e1812b09ae03541f987dd0fbe27a426381d5169a101219dc35711a50c4e79e835a861f247471f403380de00cc855897f03aa06842708f8306763e12185c1fb0d8d00ce0378021078600cc17142f7899a3e12019c12b0b360fcc06a80330fbe415c1df8345075a111c71f42f3877e00ce01980d485c7240c7d741c580163e02037c06f038a17f40fb427b84f63e02169c8230ef2202c80a82731efd07162d881c485970efc36286831be10a9e1bc8fac840711f452040fb99d603ec85441fd877e34440fe41c5838a17c4101428781aa1f7c82b82d2840738540e2c06f00163e0403783791f0501be03780651f0907060308dec8247268c030406f8b62048c037890c835b04040d581a782ba152a0bbce7b0bd23e22091c12312620c8c65b4123921a1e1c70a410383ca060a067c97f0382071c12581c509a21b6424085df02021d4c42b8a33040501962d885f11c29008634b80650b3a00840918189019e01cc05482a7107a018458b83c3099e04ac20284ad01aa1f2482b8103098608942428ce10772150426483948207166c2128315034d02a60818fbc80cb16c403281890246033c05482cb05f2275c14381ad0f0e0b8a054c06500420bdc7de89a3186d01962d8845d02ee0084032831f00c2444c61b8fbc80cb05dc153831f2226202c80a806505e602a428542f38a7a3cca165c02113410a9e01089ef134105de09182a712e205da15fc08503f203541fd89d882ef0afc153806102ee0b2a171c80b202a14ec1e98e7a859714ec4b342bf8c660a9a0dfc1bf1d190a9e0108f811f7610c474542a188fe0a9a143c9d7035a1a8c1ba837f090a0d242868562835b0a842fe81ad07aa163428683ae84a33f9c0d3c6671fad008601089910731063e3bc87cf04e5062e2fe87c480b31c3c1ef81ef0e8e02f402c41558b1a039a05dc02307b625ba04bc8f7068100860c480bb019e025c2618b2102460cf405d8189019e025c03981550b3a16dc0558427040204ac0d381dd00ce021420280970312033c18784cf00e616741e1820d004104ae7e786671f91025e05d8b210176025c7078e7b025600b417981091d2504ae73d814f1d19025e05d85b7012e00b41798787218e259a04bc0bb0312033c143809702560fd40c58f871f0a3e347c5849d0d86206c1288eee8257025c05d8189019e0a1c19e8fcb1fa23f3c7e4818f0d8612746f688b10dca12f41308ef904a22d2a04bc0bb050e0c3c04b83f503163e147198ddb1f1a02142e9881909360804033409782460c3c0c485b7067a37b471e8f83010a07e40df812b012e0834213821312d906fe0bb81be850f062409180cf067a0a1c0aac02d05e60552143c5b708ba08440c582e284230b2c7c141bfa18e3e0a067c0cf037d062e2db843082ab0ed41e682bf082e1ec205dc123067a06240c5859d02aa06fc03983c3107a) (ReplayFast.packedGroup 6 0x257c01a80b700a600cc3c38e15010600cc2748407092205ac0fd83c501ae0b5205bc06100a600cc005810700ae3ecc7d585eb01aa202c80a8ef5024e161444380b703423edc050824f030a166430d8f2b049a09d418082830de9049e27585130a221acc17140d593ee01da02bc053004e002c019818b21121e1c4c4835100ae056c06a812682b7431c29540d5909a1c0c06a405788de0ea422183d7068e0a24175809300ad041e019899900a600cc06f810700a603b443e803301be056c05088ca82b7431c0ad84a880a7014c117423780162652029c23d046d008e0118052847b0184019800b050e265211bc033132508ce2d88034845f00cc4a7421fa1021192108c7530b15017e1ea805f19c20b240b8420387422b5419b848d19c107f62da888483f3057403c41df8c0e182c67041bf84ce224a0dbc6ff06f1036e1a1834501b60d5c3b28dc707f637f20d2c10103ca226a0c4c85101e505de0e38a17169905ae5a6896101e61db20a4cce121fe0e0c3a4413f8536071c5a68961070a310c3b682c10d1208ca079c1c7028e2d3206fc02d01be06dc0a740ed8c5a04fa01ac0c101e600d4076814900c204fe39c831d05a100d60798035006605244cc815b02d604fc0518ec5029e025209fc87d0066056c030814f095213fc3b68183034228f409f87c303b61b4a0a7c443005a053a0b5c44b08c9056e015895f01be1194221814f8a2614d43b687bf0bc2045a0a4c033129e00d40758033132600cc0a78994820f028479b40ff87ba120c67040f381da18b403040ef8e3609e408a40ed806a03ae019899881bf17ec1ea82d681b339243368e3e8183002c03040898112254a01ac03500662654055c00b12bd02a600580a2806b02a401a80610066030405580d906d623c206cce331c920b7471e40ab86b2386c055880481830d6401a859d00c200cc060836909d641744c940c186b200cc1b4851308c902ae2898368806b03046e080c1006a018401980d9015637b42fb886a815709d40558dca81b3376c060c03500c2030422e823e818300cc041c27508c901ae13a8094806b00cc04180351b8201ac6ed8df91b9637b41df87b31be203046fa81fb07e60ac411b839f06a205246fb40c18ad6119c3d64035810600d411f80608107020c05440ab8142374a054c0330845020e0418061006602a406085f50932028479d40a981060184054803300fa00ac86384a8815300b403e40839c66376c0308033010603043f8409581423c82041c03b1d8a250c050828d1e4101f6054859e80c300cc4af403ba24a1522019c5b1006608bc03280210076018403bcfb90cca3ed2032c06501550186010803b1efe008401d806102b63eb2030c02100760be474480331f72097c7bf4041804e0f4404a403b845e002c1928033008240d403281c900fa00ec4268445024e05f40fc83f500c203fc4674061840213ac03b80df010619aa01dc033045e010403e8035064a40d4005827b006608bc01d804100fa00d419290351046202c81680d901e2071c10880610862251c4f840d9806608bc020807d006a167c82b80d900ca0c9481a81bf02ee431c7338e9913963a4a06cc22f2116010203ec543008101863bc87cf04e639ea020c22f01b201f4019829901b208bc0308033064a000c02082f9006a3852020cf8f1c663c84020838c80c308bc06c807d00660a6406c80611062431c0f840d9845e002c01980eb0156049c075822f2102036401982b302fa0bcc20340eb8066036401a822f2102002c13d822f2102036405582b3006600d42cf881120ae03ac73d81fd1c1d03ae2cf905708621a7c70c40d9845e1074019822f210202d418182ff004207cc0c3802d0a26002c10d8457017a12ba05ac02d0a2605ac15e40658392092c07580650e8e19da055c32501d6080c083807c80cb11f41258694807716c401d80618066038a01dc021031208bc055803b1f6a00cc7dc866505a500ee0c4822f0156002c019803b1f863f1c7c086651c2900ee0c4822f015600cc01d8061088a08841854061807601840328dec80c308fc117403b831208bc055803b006601840e480b5053200ac411859f0ef202a46ed8df90ae2374a05ac513040101861178189015600cc05a817d080e018424885fb03ed01860ed83c503f61384030865f01b2068407640b5806608bc0c480ab007600ac07785fb104602d40c78dda81df167c81288690152376c6fa8df91be61ad46e0406581de01946ed40ef87e6077a060c5e304460f041f483b90a8902ae1f180c080fb42ac075820305ee07b43eb403b845e002c010803b00fa16dc7d5407d807600cc01081891efe3ee474480f30bea1b1c18b8fb4807716c401d822f001600cc03e80ab01de1dec6f58fc71d163efc0d285f5027d03be0558189045e01f4060803301de371474c884d083103be0c4822f018200cc0fc806101c6431a030c2d500c20c2a03ec03b045e002c01980ab043e01f47e18fc71d16199412f407d806608bc01d821f015601f47338e99052603ba10fd0ab01d6087c10182c70ab21f5c29b85430a3d03be426890a80fb00cc07180ab03f200ec01986c701de24941fe80d50fba1f7c03e87811bf103be01988cf218d02ae01d80331bb6038c73d822f00163e0405590ab01d6080c21082c70fae150c7c140ab845e002c7c0803302fa)) (q (ReplayFast.packedGroup 6 0x56606f85568233037c1cb40e981be2092070c0df14a5035606f83ca819b037c3fd40b981be1f1a056c0df0f65028606f81d88133037c132408f81be208a043c0df10b901ee06f902480f3037c306404f81be184a026c0df0c81012e146841a80470e747374001800240d200dc003000300c4002831f064a16f4019800103860354829860300d6173c00c804b009e123c22f828311c6236449488f5127214b426a80ad01c1000601983250b7a0c84191804d097a021c0008e6f04260c84191816b1265000619083250b7a00cc0268087097a008c00085a10646006c17782ed05c201ec03c855b013224f203cc321064a16f4019804d010e12f4772808f0046056c483801b05da23b406688db00f60c8c3af82e105de0004207858f144210b407484fd12ee02e428d81188037023c011832100660004191904300f2058400d81770b1e103a026c0230002013404780a100f205740b340a1809a023c011815b0642000419182ef014201ec36081c70ebe05644be404d82c616f401983231cde0c840bc402380660c942de831f009a07940d281890046061c1238209091e117c47f891311f2072c7a34119864a0c7c00085a106461c6c04c8917126e24b449083290d65026638d811909f1008e0f281a50046061a03dc08f0002410c03d809905da07240d2418983ca16440d2417984260c841918f471eaa3d4c1fa81ff11f9006e19083230426023c000801a813316f4000808f208601ec1768099041505de04783250b7a0c8400085a10646410c03c875f0ad2103c25c842d12ee059c4a487d30a36021c38d84f9127905ae1fe83fb1ed1059e19283210002023c11c807902b625240b341638b7a0832011c2c30045056e00082e705d201e2070c2711426038417a81a8826b037c2d484a4822b19f45da84ba81ff15bc09a81271d2903e632886a5082a15fc422867c816f25c4190822d032a041405b80ff01f21b3c1b882ff0c3a05440ef815b022a09020adc68508ee065a09ac5bd1b8a037c0a7836d02b615bc05a866f109a058c09a859f0fbe0d041f4816b0bf6088c0f8416b829e0cf433a4163816a19bc02f8e8d0df626c20afc0df0b3d056e2d7814f874e3a2a08ac15f0229037643d81af036208b42ea86f106de0ce43e0820f07ba037433d4149836217e4315833909a5051e06f86cb0655030686483390182060a0a0c0df224d04fe06f880a81cf039c05a800b1d163714744864d024e2132073c1f1027e039c4d8413f871e18044d887a708f609bc1f240e788f6039a09ac35906c23a7a093c0b500ca26c2084c513005a18b434b82af0752053a07ac1c9040102d60058e8b093e3a341bc859b01ea0c9465b849f0b7a371405a8e890d2e26c205ac0df1d1a147405a40f38b5203ca083c0df0c96076c1e287fa81eb00cc73740f382c6037e2f780de81d706140c381ed0c55037e06f85f11061038e0298e3881bf268c3c380df0c32151a06fc9a31f92268c46b40d780663d5206ac281050a0612060c62b06722d9205bcb690672060c0c382490c5502d61f98190815711f438081e8803701e42b4840f0b1e10bc00d40a186020b9c17682ef015601ec2c586c10db60e9204cc31104520cd204ac9411fa901863b58e8e80af1cd423540539c8a38fc2a68dc0809b01ac0f28841034900ce0298543006500d638882e50f5d00ce0298851018200cc4af803500660134193805700a6086c4da4057806a015c11980f3009a00cc7628ed31c3602647684035806a00cc026805300ae3b2409f8060806b0254019804d03fa00d204ac05700a608cc0798033009a3b24030c06112bd0136060804c81073a440368e92809b00cc4af805300ae01342d88035169a25840bb8303010617f413a851105761a2c1684083809a015c02985b1006a0624041821b012a028479a8e23106e0422041c0570066338c23c813f0e7e00d44778372809b014c019808300ae014c2d8803500c203ac05a8f811f0e38cc7c48357078a1ee4406880f10ca21a402640b580a6015c2d8803500c203ac01980a105f202dc05a821a816f399c2368f350776388a05ac2f9005a144c05a87d1028212ba030c06b19c611e407680610e7e141c346876309622702055c2e70d0d02a60a3818281470fd440f883311ca2242035c1c3048901861e687a50291015e01980570152015c03080331d89018602b80610b6e3e02030c0610a86014a030c05700a600cc030806b0145018602b8f8b00a600cc0be80e301463e3c71980611efe119c201897512860ee405083c11e41018601980df0129015e2d8803312be014c01980571daa17c40c788230156199476c40578066014c041805300ae02842fd80e31c2a0a3446740578b6202dc0198ed300ae00cc029806101aa3b644fb80d681ab00cc76a85eb0cca035206bc90f1d9d035601990c705f23952030c0331d9217ac76a80531c3609540308ecf015700cc13a89b480af02dc019805701563b2a02bc03300a6015c076895e80af02dc0198ed51da6014c76c81790fbe018402b80d480c300cc2f58ed51db219948638e55204a40a470d8061210203d43da40d5804e0f5c4c482d706a2080c0c98340816f00cc4af805301aa27dc43e805301aa00c405b8327064600cc08390c70142035c32b4107864e00cc05088cf01af144c22c84570daa420409a40d58066) (q (ReplayFast.packedGroup 6 0xc94232834b2226062c07f40358136002c01a8fbb081a265201ac441006a002c7c086191f8e053c2dc81990b2a01647e281d507d603fa0a7c62d00163f0c30c8fc70cca3e047df84bf014a0e040a741a58b021aa20cbc00b025d064e2898f9c81a311840684103839243243158102830307fc40b404980921afa040c9ad0b2a07d40ea8a9e801b0034040417f840a081c08040c79eaa28947b040ad82b602b44d483f501fe031a0bac5a7032d05a67a98dd702f23d6a0b1c1b5039a07a426f874c82ab01944ca4039801600e20a5c30703d105260058e8a828f224c258888881f303e42c7800b0229050e0d8827f030105067008dc91c0a381c6fe8269141d04be77c8ded1f963f447e781351f7503de1f985af01ed00ee7148f5b1ea600ec6eb40e381c642fa089c30102a904162d7819281230c0404840fb91d60412035c06b0429012602486e281eb3bb40a1809f00363b0a058c0b101d503c66f1862d1bb902260448f4881c7430426e834c801305fc0ce80090335024e0498e4481b70c5443640bb8b7a136414884e7080102c649380fe813b169c0a3409780663b92044c62d1eb90156116816910f500d677d800b1ded001e003836d0066302430c80331eae0db4003c0350016001c01986f6806b001c58b803500663d4c7a880fb1eb100d600380390066001c58b8f571ea23d6401a8f5513be38a400d902e806b2c5c4cb8f50800f001c3d883b5079e25c4078803521920be40d589830aa100d6003827512bd001e58b80bb00aa1864089803503ce025c003405592e216f409780f500e6038c06d808903da03c4080809d0162104c2198054813b03c405d809d00aa02c609782db01621f7c0af40e381e2038a07ac12f01e9038e0d580dba192257a058c12f05b602ec0a08b1701b612548548073010e411c03980e30161050658b814881eb03d48544089825e17e405d8141011201cc0a58fd904a63f3a044c089030d052e09781410696021c8238b170efa02ec071c0e302c60d2c0439047027e40b40ba8fb102963f2a0bac33d05f629dc16c8fb682c73ebc7e48fd5077e02b20a0c77d025e02ec58b85f90282189c0ba81499f7e3f0c71d8fc51f563eec17d86630b4e06920a0cb17077225c47df8fc31f8a3eac17d86630b4e0502097c0f101762c5c2fc8cb702c60c8c0f68737052e04ba07ac619097903c60f380ef835e060a044cceb0a2a022205dc01b03de03c43a380bb0b2a18140d780ef049a0bfc1f6814881df03c40d781ef0b2a03d2068c1b50ede27cc2ed40898aee03ba003d0c9018217e40038731049612041b6868f0e261d4c37440358bf20db439880070c32079c0f78b1701120cbc5b48339035600d438985050ea603442c7848a834b0efc0a04163949a06740d8862b02ab0964108412f806e1c62089c00712b242ac04440f587da260205dc01b12b217e43a386290c0a1cdc126409b8d2e00cc34d4097a19206aa031c0b10126003c3c48063027d024e72380d51c81024617f82e907450156014820703f100de3148625086e13d2001c69700162654001869701da264a001c0550d2e253c1f9859b0d2e0c9404880b503fe058c03384650006028c85480250ef2125454f872705be07541dc80370c12192486d8e4281231a5c10f405581da1a5c04885af00aa264a048c697046d01560af90570fbe015203fc37b1f050166840836d0c5a002c7f28fbf05aa096c799405587e6025a01cc0331ea5006e0978025003600e4089815d037600e444b812f00360094089815d00020ae414b899121161b2450590ab0386040412181a88073150c00d80010066422c097802509d601542bf850f0abe156c2a5828b00721b2485583b903920a742098f551eba069402c8f4703962a9a01cc0550abe152c145855b0a1e13ac00d8001006604bc0ea81ef03d60a7418084132186092c7ae8f4712d600e43f040558036000409780550b0e14c412e405581261b2400d8055012201fc2a1908b0a3205441d582430356069c0f240938036015404885430002422c299829f0a32072430281ac80ab01fc2a1801b000204bc01290f500aa07bc299815507c101fe00d8001211604bc01285890b1e02ec0498055085a097403f8489145643144bf407f825e43d400d8025048607940ae83f100fd006e845812f004a076400d90f500aa07ac100809b0a6616041e8851881370094097801b00aa2c8487a81ef03b207ac10085330a860f8200dc5430136076407a853308722c841f080f1003622f20d2c1c308d2097204dc1a50036026c2c0858f03b9077e495807a83b3006c590812f004a07640ef85870b1e0a8c4df851707c207bc078823513fd077e0ec81dd9642422c097802504ba26fc2988489049625fc515828521850766590908b025e00942be857f0a1e044c2b4825d0f62122446084b682ab0094097815507b6102c02a41cb905e00e64568f5b00723d820e1c5870a7209720ddc1e5048613ba0d4c87f0f7628aa0d2c12f004a015411886c88037009400d40c9819241641e340df86b20da403e403b81be00ea0cbc0df06bd01f606f807c8327037c4de419181be09520c7c0df0955063606f88e88317037c734417381be05ca0c4c0df137505e606f841082ef037c0dd416b81be06320b3c0df136d052e06f814a82c7037c0ee416181be41720adc0df094d) (ReplayFast.packedGroup 6 0xcdc2e583b903421a9c0364031800a3dfa015cf97098a3bca002c02b000a3bf404f8ed100362332015c02b1c820016002802b1c6600141ab80310056292c4ce83911c1d00160028031064a00f401a803e807b00f44fb800500ca253a01fd035024d00f61ab85a900620c9401e90351f06075c73d403d800a0c9481a812706ae292c018400586ae16a40188325000a40d474a81d70a863e6401ac3fd00790016018837706ae16a401a8005007e075c073403f80620ddc1ab803f13ee03cc4268665141e07fc7c7403f8062002c33a8f831d1a00f60ff822a806b00c44ce8031006a0ddc1938013001616f401e8de11b9207fc0a0403d93ee0c2c079403586ee00cc1ab85a91cde075c06b89f701ea1994079403180263f7c0098f8900560d5c2d48013064a390c81a8e93019607fc2a983fd1032056c24d902912f6019c15a81a3020a0874154842b0dfa078c7f587eb13ee09ac7e6818d011900ae0158023006a004c2d78fdf1e6a00c401685130b7a037c6f94031864e1b5c4ee8fcc8057008c00980331eb5008e2d7802b03b6008c1e28035023e01240188331019a203c3c8902910d200f401f826d0f6a0bc410b842b056e0b3c14a87f904d61dfc04586390d0500c60ed83c50ce6118c23384b305e221dc43c87930ef200fc3da82ab0061012601581db078a008c08f8035122206e40bd80a10f2a1de423184670e4a00fc136803182520b3c87e402b804619bc01a802b09d616bc01883c50d5a20d4087817c806300ac01a804e805700ac01a8f208057115c1e2845b0662203c416834f00460f1422d83310cde20447c1827502fa165a011c0491f160f14011845b0662203c416834f0096008c23e83c508b60cc44088049006a0c9c01584510062144428983071e5203a479340319e5e015c28a80e900e23e6a015c04b00460f1422d8331101a40b40248031064e3e0c22c849508ea11c4009800b02de39ec1a3802b07620ccc21483e70db20692025c049128e0f14011845b0662203c416834f078a008c22d8331101a40b4024803500b2012c22c84950b5e0d0a02cc3c5009216a40b5803506d2013e79085131f05008e02483c5006a008c22b845509d612540b0804f0ee6012a027c3c500460cb40248811101e20b402e845709d6058401a8f2108ae004c67580570a2607a40748f9a804701241e2835906ae016438e80231f42378c0408a49009d008e02c835706a2012422b8023071e004c0fb870b0bfd008e1e2871d004601e4324845508ae00d402580e1006a012c2ac800b12361762011c45709d600d4009832510ee21a482b81190096008c0f4870b0b45008e011845680b30d5c024803500b221dc43490570102115c2758119009623bc011c0230b5e01ea040c87720ae017601a808080b3012401a805d20ae0164040cf2508ae13ac28981191f3101661ab8351078a00d4005845708aa13ac2ac811900b2012a011c0231e4e3cbc33485111e51008e6758513004501761ab8049006a165c22b8455092a017404080cf109d020627588ef06a6012a02ec455092a115c2758f250a260d4c7cc405981c2136a02bc5150325012e7ca85131e4501261e2803503b60124025803f0f2621dc17885270fc609b43da82cf055a07443fa872a809701241e280350882012c178887710f220443bc832d0f6a0d5415580568097012c05780b280970adc1e2804b065a0d5402bc0af0a52015a025c3c510220742024c1db078a00d4198880f10221e448148869007e09b43da82f1059e074415b87f5059900d602480350fcd012641380a5036e3be4512852101fa02d201ac82700260a4c0528eff012e1ed43f188110f72152477e816d1b99008e7ce86691f35004e00980390026002c7c080130016008c2de8dea8047008c07f80130016012430c8fc700963eec2fd80348047420401140358026002c0248fc50c320e240118fc7006a3eac002804b1f760f041dc81751f7e03442ca404b911a3f12024c0230c32002c0098fc7006a3eac19288511f76012402580c10036444c12c8e3b01fe01bc25f87e301023efa025c00b00262652024c013001618647e3866502aa3f0a011c01300160f22009c04b0066004c30c8f61009216bc047877906f23d542fd828d05f2008c78b404b8066004c01a8f510c323d843328f5d00ca01746eb804b01ae0fcc0db8e29118a063c7ac404b8bf6012a012c8dd015a37c2009c5bd0c3202c4009830b00ca108a009c619016237e42d7805900920c9403d88511bda0fcc07b8013077e374c6e09035004a04b407f40b180b216bc1ac816700bb016430c8325044202c4032805c8163168c2fd844480bb21444c9405980b200d430c807710a20a9a02cc0350c3201944cc4049806a3dfc0198f4710a216f47c182211bb500d631686190136053c02c8199092606fc237847302a20f640b881e703da293401a805d137209fc0584035813600d40a78059092611cc237862d033206fc0a883d9066e0d4434b85af0c3205c40f681e7149a012424a8343103240a419285a30c2e0754217843d032a214400580ff0cea2694211894f0e96264c4b5808501721be44c2414f8b7a026a02cc6190c5a13a404d803500b2017e1b6809a80b30654005805f0696065c02c847b0f4e12d40ac90ff07b203fc1ff9081027501663168619013600d402f819709d2)))) (q (q (ReplayFast.packedGroup 6 0x75439084488023006401e801b001203fc00e897f049606844d18031027e40b40af801f005616ec01280111bd9002617c8008803b00c400c8087208e00f400d89a30012007443d81a1003d007600e8046803f007c0538e1d12763be2014c00100e6044c1524019803200c401f803712fe092c5b481b3083d0076000802b0b7618c4029401980020064015803b00020064015803f003a43e40718029006a04841cc40358002013c00c802b007e0074071836d0062030c1238035035e066c0fa803900f640a454f8fd703b638fa01cc001009e011420284c3021a0c3a01ac01d01c600e4526819d0342007e00083990ade268c6f78fc91faa01d471f401d862200d200cc0010032092c5b48bd1083e006c1cc401980020db400c82f9003a0a94039812b022613ec1cd804f000201141de830f006a076c0808247023620a4260401d86da00c400e401986da00c400c801d810e411c000839900360a3a00cc04f00020cf41b68031054a01cc2618113008a015c0d9810b0086007c0fa8923041e164c113801d00320d4407281d70cbe0e1c0958041061d015e00082a5080a05e409581e1073101160008fd6806f029c02b4029a156092c05f8045083d003600089868013001c01491130b4213ec00680c101d6216402e827f0012093416182c5006e045a02ecb690c4500362de802905fe057430e800d0e65016e02d80331811016e00080331ead0166000895e80af387477f81911e01013e0008966802f005c011404d845a0dbc18686be802b08b41b7837113ae1d7400a404b823a229c065401789b221d4148801709ce0f6c1c54049844e03ba006c4fb00524324080817f012200340cd4047800224c201fc01b007b00041cc403b82460e62018c03106da00ec00084a0807716944a0403980020db408a80f90b0e1bbc4d1813a806b0c240f98142806316c460480011ead00ae00089a08047121c07d80d2801708b41b782a100150086116836f054221ec4938809044a18ac2c6813704b9002e0058150802b16343a48ce080270084604400b8b1a04cc12e400595da21ec1168015054243e486485bd000a0024005825d21a6016a005c0bd008e3382002c187008a430a001ce951cba371474b81351d210006001836d0002008c05a80050066004c7ad800b01da27dc0184023800a000401980350006004c51289451eb63d544bc8f5100460ef471483930071002e002803d0066000c009800b1eaa16bc0ff80a312f21de47a881cf149205a2000c03d006600d40018005002600ac0de8f5b1ec216bc0e38b4d03aa00ec7a880231c52000473780cb07fa1dfc1a887dd0bba210c49a403b8c5a228c0b28f5c8057004c01d802b10e100ee0198035000625146eb402b800a16bc01f8033000a004c0058049005600ec013807c809300cc01a8003009225147a8404980be000a01fc0350006004c01f804900ee13a4221814702721d241be8150809300cc00180130c5a3d440b189d4807f0014193835906d200ac019800300263d8441c86651eba02ac0a5403d806600d400189451e8d00e60008dd6806b00cc0158003000a004c7ad8035038e375c04d8f510046088471485431ea900d60158003002600d40548260806b00ac0c282770b320934002803300263d6c34b8f51004638a400d8658806338a40118f5080570db4001400580060db401c4003801600147c08013000a002c7e0800b000a00ac7df864b0b4a18b40058fc300063f1c332856b0e3e05dc42a8b9b0f1d00ae002800b005600c47d58fbf0016004c7e0864b0b4a0c9481a814903fe00d44fb8fbb0cea1b4201ac325206a052400585a51f8e265400d80650ef63f0c33283188063001401881490056004c0058fc11f5638ec1dd8fbe806300ac002801300163f047d58e3b1f7e076c1e281070c76116c43b887908ae01bc3bc8fbb0f6a2894289877a80570714002c031000600d401880b5005600141fe81ff00263bd47d98fb10f46148c0ed81451c72422c7954031806200d40158005007a1a5c01f403d806200d4015800500260c9401f85a3007a17fa01fc01300163a247d98fb103fe0ff452583f905f601ac03b403d8212119201ac03d006200d4576801300160c9458f82f9222616f410f87a7029a11ec1238219113e43fc229811113c500f60018035805600140098325206a00d47d98fb11c723ee40ed8a2506263eb201ac00500263ecc19290350056001417c91131c723eb479581db019100c6019800512f23d42015c031005618b4001817c8057004c7c480310056124c23785af0c5a01ec4bd8f870c9600d41fe8867009a12543a1827c806b00cc7a385bd1cf60be403f402b802600c42d7815f20ae3e1c192803500563a147d1903505f238dc1a78f9a805716bc7c38031002600d40af87df007a3a0c17c802a807b16bc7c38031006a001403d897b010e21540af87df0c5a192c01e80490b9200fc36183f31f320be474a40498c960d441b08337077201b40ea81830efa068419580f0807f125c19f403d8c96021c42d885502be415c01980891cde1b0c04e85c903420d4411d833711e6031a01ac033002600f47a680351e9d00f60c4808710b618b4009803d1f4e3e8c7cd83fd01da05cc7d48de5036608ea01ec15f0fbe004c01a84cb1de500d603d897b010e21541fe871710ce192c02683510d42) (ReplayFast.packedGroup 4 0x2e1b680050b7a2c7c0018015009a00bc3ae800a800f0004001819f0b7a0db402c8073005200841b3400380020c7c0088001000621ec0d0822d06a20db400380ff1d263a4400b84c302a5005e05d89b0800f000400180171262013c00f8003003a07fc43d81a1045a0d441b683fb000e00947218e41027a036c17e4025810a15cc00740078002007c00190f9002e0074017887b045a06841a8836d000e02dc06e82a504b2018a00fc00321f2005c00e802f10f608b40d0835106da16f40e08df11b82007c6f98007016e037412c801a803f201c027401d86da0c7c88b800508c9006e6f88df501aa37da00bc87b034208b41a8836d21f216f401680270d9e006c00b8157009e00040ed8e4102a620f406c401b80021b3c1b68e931d22015441e8060802f013c3bf87dd0f122194034800f1c860bf472040038b7a00ac001859503aa005c027801d003e012c00d401f809e16bc0ef401d800215ba001c0010006096412b895f073204c40d78049087d000e0018017802e0162001c001005616bc039800303160e644d1812e80370004152883d0255005e50d8016801b00a419c80ef13a1002602d800d0012016200cc00104a100262de80088023444c1cc400986da000400c803d0036002407f8007002203641528095086a42ac428808506ca)) (q (ReplayFast.packedGroup 3 0xc0058351066e0ee400888490002013c00684cf07660c3a006c04f00f625ec00a800d1c8100560e9804e8023000402784c31c1e3a4c0ed808280170004027800b0986383c7488e9302a609b40d0895480170004027802b00162064816897b027e133c007c019001b07fc3d0400b887600aa003c00506da01648648031000603040068303009e023c3bc815f0fbe00ac07f818b06da000c2de819f03ea2a7c0ea800704c63f2c33a81731bd9001e01583510b8e0d043e083d50ce90016027805921920db40928031000616f40ce819f045a0014003800b034207d41a8815f011e024c00d878b0ef209b400780ff1d25) (q (ReplayFast.packedGroup 2 0xcc0018f56800b004c001c059000621d424390ab0496008c02880c48007000c18f91130079000e000836d00b200c418f80050056001c00580030206150c88b80290cea057c03d87df20ae25ec709804f01323f340c08fca8017000402787dd2052210c03d84cf001e130a001c001000e0014015836d0062) (ReplayFast.packedGroup 0 0x9000a00cc001902f0001001600280018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32827 : (runProg 6 (evenMask 217) (s32827,get4 s32827 0) p32827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h67 h75 h82 h85 h89 h114 h115 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s32827 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z3616,Z7830,(R u65 Z30 65)⟩,⟨(R u55 Z1167 55),Z5177,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2004,Z5853,Z2004,Z2004⟩,⟨Z2734,Z6848,Z2734,Z2734⟩⟩,⟨⟨(R Z352 u67 67),Z3824,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1451 96),Z5368,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2178,Z6084,Z2178,Z2178⟩,⟨(R Z2970 u50 50),(R Z7110 u85 85),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z634,Z4400,Z634,Z634⟩,⟨(R u96 Z1644 96),Z5558,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2327,Z6322,Z2327,Z2327⟩,⟨Z3124,(R (R (R Z7350 u25 25) u75 75) u89 89),Z3124,Z3124⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4875,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1858,Z5750,Z1858,Z1858⟩,⟨(R u112 Z2474 112),Z6576,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3337,(R (R (R Z7634 u25 25) u85 85) u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3654,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1218 32),Z5218,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z5879,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2780,Z6933,Z2780,Z2780⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3861,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R Z1516 u85 85),Z5416,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2205,Z6138,Z2205,Z2205⟩,⟨Z3005,Z7132,Z3005,Z3005⟩⟩,⟨⟨Z678,Z4572,Z678,Z678⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5597,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2351 48),Z6432,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3166,(R (R (R Z7423 u25 25) u85 85) u89 89),Z3166,Z3166⟩⟩,⟨⟨Z989,Z4929,Z989,Z989⟩,⟨Z1905,Z5778,Z1905,Z1905⟩,⟨(R u113 Z2516 113),Z6636,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3393,(R Z7675 u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z276,Z3708,Z276,Z276⟩,⟨(R Z1333 u18 18),Z5263,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R u55 Z2808 55),(R (R Z6986 u25 25) u89 89),(R u55 Z2808 55),(R u55 Z2808 55)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3881,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1556 96),Z5479,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2241 u75 75),Z6204,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R Z3051 u115 115) u121 121),Z7224,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z723,Z4692,Z723,Z723⟩,⟨(R (R Z1788 u3 3) u33 33),Z5679,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u112 Z2389 112),(R Z6488 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3210,Z7455,Z3210,Z3210⟩⟩,⟨⟨(R u82 Z1028 82),Z5035,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1932,Z5803,Z1932,Z1932⟩,⟨Z2645,(R (R Z6720 u25 25) u89 89),Z2645,Z2645⟩,⟨Z3458,(R (R Z7700 u25 25) u89 89),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z309,Z3769,Z309,Z309⟩,⟨(R (R Z1410 u75 75) u89 89),Z5297,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2146,Z6032,Z2146,Z2146⟩,⟨Z2892,(R Z7060 u75 75),Z2892,Z2892⟩⟩,⟨⟨Z591,Z4152,Z591,Z591⟩,⟨(R u96 Z1600 96),Z5529,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2280 112),(R Z6276 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3092,(R Z7297 u75 75),Z3092,Z3092⟩⟩,⟨⟨Z770,Z4779,Z770,Z770⟩,⟨Z1828,Z5723,Z1828,Z1828⟩,⟨(R u112 Z2432 112),(R (R Z6532 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7587 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1119,Z5100,Z1119,Z1119⟩,⟨Z1971,Z5827,Z1971,Z1971⟩,⟨(R Z2680 u114 114),(R Z6821 u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3522,(R (R Z7720 u25 25) u89 89),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3620,Z159,Z159⟩,⟨(R Z1195 u85 85),Z5184,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2016,Z5861,Z2016,Z2016⟩,⟨Z2750,Z6862,Z2750,Z2750⟩⟩,⟨⟨Z377,Z3829,Z377,Z377⟩,⟨(R u96 Z1458 96),Z5374,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2183,Z6104,Z2183,Z2183⟩,⟨Z2988,(R (R Z7118 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z654,Z4508,Z654,Z654⟩,⟨(R u96 Z1648 96),Z5564,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2333,Z6340,Z2333,Z2333⟩,⟨Z3133,(R Z7354 u75 75),Z3133,Z3133⟩⟩,⟨⟨Z936,Z4888,Z936,Z936⟩,⟨Z1866,Z5755,Z1866,Z1866⟩,⟨(R u112 Z2478 112),Z6584,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3352,(R (R (R Z7638 u25 25) u85 85) u89 89),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3661,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1232 96),Z5224,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z5922,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2785 u114 114),(R (R Z6960 u25 25) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3868,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1521 32),Z5429,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2215,Z6148,Z2215,Z2215⟩,⟨Z3018,Z7147,Z3018,Z3018⟩⟩,⟨⟨Z694,Z4596,Z694,Z694⟩,⟨Z1723,Z5618,Z1723,Z1723⟩,⟨(R u48 Z2361 48),Z6448,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3180,(R Z7433 u85 85),Z3180,Z3180⟩⟩,⟨⟨(R Z1010 u18 18),Z4957,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1912,Z5782,Z1912,Z1912⟩,⟨(R u49 Z2578 49),Z6656,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3399,(R Z7687 u85 85),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z283,Z3716,Z283,Z283⟩,⟨(R u82 Z1351 82),Z5269,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u9 Z2096 9),Z6000,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2840,(R (R Z6991 u25 25) u89 89),Z2840,Z2840⟩⟩,⟨⟨(R u9 Z513 9),Z3980,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1560 96),Z5493,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2249 48),Z6224,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3061,(R (R Z7238 u25 25) u89 89),Z3061,Z3061⟩⟩,⟨⟨Z737,Z4728,Z737,Z737⟩,⟨(R Z1812 u115 115),Z5692,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2404 48),(R (R Z6498 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u55 Z3226 55),(R Z7568 u85 85),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z1040,Z5053,Z1040,Z1040⟩,⟨Z1948,Z5809,Z1948,Z1948⟩,⟨(R Z2649 u50 50),Z6740,(R Z2649 u50 50),(R Z2649 u50 50)⟩,⟨Z3501,(R (R Z7705 u25 25) u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3793,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),Z5305,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2158,Z6052,Z2158,Z2158⟩,⟨(R u49 Z2904 49),Z7073,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R Z614 u75 75),Z4192,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1604 96),Z5537,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2287 112),Z6298,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3103,(R Z7325 u75 75),Z3103,Z3103⟩⟩,⟨⟨Z774,Z4812,Z774,Z774⟩,⟨Z1840,Z5730,Z1840,Z1840⟩,⟨(R u112 Z2436 112),Z6536,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7597,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1137,Z5137,Z1137,Z1137⟩,⟨Z1977,Z5832,Z1977,Z1977⟩,⟨(R u49 Z2687 49),(R (R Z6829 u25 25) u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3531,(R (R Z7725 u25 25) u89 89),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3639,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1199 u119 119),Z5189,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2025,Z5865,Z2025,Z2025⟩,⟨(R Z2757 u50 50),Z6892,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z382,Z3842,Z382,Z382⟩,⟨Z1482,Z5393,Z1482,Z1482⟩,⟨Z2187,Z6118,Z2187,Z2187⟩,⟨(R Z2995 u121 121),(R (R Z7122 u25 25) u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z665 u73 73),Z4524,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1652 96),Z5577,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2338,(R Z6404 u85 85),Z2338,Z2338⟩,⟨(R Z3152 u121 121),(R Z7372 u75 75),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4903,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1873,Z5760,Z1873,Z1873⟩,⟨(R u112 Z2482 112),Z6604,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3375,(R Z7651 u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z247,Z3668,Z247,Z247⟩,⟨(R u96 Z1241 96),Z5231,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z5946,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u55 Z2793 55),Z6965,(R u55 Z2793 55),(R u55 Z2793 55)⟩⟩,⟨⟨Z471,Z3873,Z471,Z471⟩,⟨(R u32 Z1532 32),Z5455,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2227,Z6164,Z2227,Z2227⟩,⟨Z3025,(R Z7173 u75 75),Z3025,Z3025⟩⟩,⟨⟨Z703,Z4620,Z703,Z703⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5642,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2375 112),(R Z6456 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3189,(R (R Z7437 u25 25) u89 89),Z3189,Z3189⟩⟩,⟨⟨(R u82 Z1017 82),Z4994,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1919,Z5786,Z1919,Z1919⟩,⟨(R u55 (R u49 Z2588 49) 55),Z6680,(R u55 (R u49 Z2588 49) 55),(R u55 (R u49 Z2588 49) 55)⟩,⟨Z3436,(R (R Z7691 u25 25) u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z293,Z3759,Z293,Z293⟩,⟨Z1380,Z5281,Z1380,Z1380⟩,⟨Z2110,Z6010,Z2110,Z2110⟩,⟨Z2853,Z7016,Z2853,Z2853⟩⟩,⟨⟨Z522,Z4024,Z522,Z522⟩,⟨(R u32 Z1575 32),Z5502,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2259 48),(R (R (R Z6249 u25 25) u75 75) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3074,(R (R Z7242 u25 25) u89 89),Z3074,Z3074⟩⟩,⟨⟨Z741,Z4742,Z741,Z741⟩,⟨Z1818,Z5706,Z1818,Z1818⟩,⟨(R u48 Z2408 48),(R (R Z6506 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3249,(R (R Z7578 u25 25) u89 89),Z3249,Z3249⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5061,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1954,Z5813,Z1954,Z1954⟩,⟨Z2671,(R Z6771 u75 75),Z2671,Z2671⟩,⟨Z3509,(R (R Z7710 u25 25) u89 89),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z340,Z3800,Z340,Z340⟩,⟨(R u32 Z1430 32),Z5309,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2165,(R (R Z6060 u25 25) u89 89),Z2165,Z2165⟩,⟨Z2947,Z7097,Z2947,Z2947⟩⟩,⟨⟨(R u9 Z619 9),Z4260,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1608 96),Z5547,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2308,(R (R Z6306 u25 25) u89 89),Z2308,Z2308⟩,⟨Z3108,(R (R Z7336 u75 75) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4825,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1846,Z5739,Z1846,Z1846⟩,⟨(R u48 Z2461 48),Z6544,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3318,Z7605,Z3318,Z3318⟩⟩,⟨⟨Z1141,Z5156,Z1141,Z1141⟩,⟨Z1988,Z5837,Z1988,Z1988⟩,⟨(R u55 (R u49 Z2694 49) 55),(R (R Z6833 u25 25) u89 89),(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩,⟨Z3572,(R (R Z7732 u25 25) u89 89),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3645,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1210 32),Z5211,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2029 u119 119),Z5869,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2770,Z6898,Z2770,Z2770⟩⟩,⟨⟨Z403,Z3855,Z403,Z403⟩,⟨Z1508,Z5409,Z1508,Z1508⟩,⟨Z2193,Z6130,Z2193,Z2193⟩,⟨Z2999,(R (R Z7127 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨(R Z670 u73 73),Z4548,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1656 96),Z5582,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2342,Z6416,Z2342,Z2342⟩,⟨(R Z3156 u121 121),Z7414,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4916,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5773,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u112 Z2487 112),Z6622,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3384,(R Z7664 u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z267,Z3677,Z267,Z267⟩,⟨(R u96 Z1247 96),Z5253,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),(R Z5966 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u55 Z2797 55),(R (R Z6982 u25 25) u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z498,Z3877,Z498,Z498⟩,⟨(R u96 Z1546 96),Z5472,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2237 u75 75),(R Z6188 u85 85),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7191 u25 25) u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z718,Z4664,Z718,Z718⟩,⟨(R (R Z1762 u66 66) u114 114),Z5651,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2385 112),(R Z6468 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3202,(R (R Z7442 u25 25) u89 89),Z3202,Z3202⟩⟩,⟨⟨Z1023,Z5020,Z1023,Z1023⟩,⟨Z1924,Z5794,Z1924,Z1924⟩,⟨Z2628,Z6708,Z2628,Z2628⟩,⟨Z3452,(R (R Z7696 u25 25) u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3763,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1404,Z5288,Z1404,Z1404⟩,⟨(R (R Z2135 u73 73) u121 121),Z6024,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2887 u119 119),(R Z7055 u75 75),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z565,Z4096,Z565,Z565⟩,⟨(R u32 Z1580 32),Z5507,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2273 112),(R Z6256 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3080,(R (R Z7247 u25 25) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z748,Z4767,Z748,Z748⟩,⟨Z1822,Z5715,Z1822,Z1822⟩,⟨(R u112 Z2428 112),(R (R Z6522 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3260,(R (R Z7582 u25 25) u89 89),Z3260,Z3260⟩⟩,⟨⟨Z1104,Z5072,Z1104,Z1104⟩,⟨Z1962,Z5823,Z1962,Z1962⟩,⟨(R (R Z2675 u114 114) u115 115),Z6811,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3515,(R (R Z7715 u25 25) u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3817,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1444 96),Z5332,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2170,Z6072,Z2170,Z2170⟩,⟨Z2962,Z7104,Z2962,Z2962⟩⟩,⟨⟨(R u9 Z625 9),Z4344,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1639 32),Z5554,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2313,Z6312,Z2313,Z2313⟩,⟨Z3115,(R (R (R Z7345 u25 25) u75 75) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4857,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1852,Z5746,Z1852,Z1852⟩,⟨(R u48 Z2467 48),Z6560,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3328,Z7616,Z3328,Z3328⟩⟩,⟨⟨Z1160,Z5163,Z1160,Z1160⟩,⟨Z1992,Z5849,Z1992,Z1992⟩,⟨(R u113 Z2712 113),(R (R Z6838 u25 25) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3595,Z7770,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3617,Z7831,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u55 Z1168 55),Z5179,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2007,Z5857,Z2007,Z2007⟩,⟨Z2736,Z6849,Z2736,Z2736⟩⟩,⟨⟨Z353,Z3825,Z353,Z353⟩,⟨(R u96 Z1452 96),Z5371,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2179,Z6092,Z2179,Z2179⟩,⟨(R Z2971 u50 50),(R Z7113 u85 85),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u9 Z637 9),Z4416,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1645 96),Z5561,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2328,Z6324,Z2328,Z2328⟩,⟨Z3126,(R (R (R Z7351 u25 25) u75 75) u89 89),Z3126,Z3126⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4879,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1859,Z5751,Z1859,Z1859⟩,⟨(R u112 Z2475 112),Z6578,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3339,(R (R (R Z7635 u25 25) u85 85) u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3656,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1219 32),Z5220,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),(R Z5906 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2781 u114 114),(R (R Z6935 u25 25) u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3862,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5417,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2208,Z6140,Z2208,Z2208⟩,⟨Z3006,Z7138,Z3006,Z3006⟩⟩,⟨⟨Z679,Z4576,Z679,Z679⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5603,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2352 48),Z6437,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3167,(R Z7428 u85 85),Z3167,Z3167⟩⟩,⟨⟨Z997,Z4932,Z997,Z997⟩,⟨Z1906,Z5779,Z1906,Z1906⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),Z6644,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121)⟩,⟨Z3394,(R Z7680 u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z277,Z3710,Z277,Z277⟩,⟨(R u82 Z1347 82),Z5264,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2084,Z5992,Z2084,Z2084⟩,⟨(R u55 Z2809 55),(R (R Z6987 u25 25) u89 89),(R u55 Z2809 55),(R u55 Z2809 55)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3885,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1557 96),Z5480,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2243 48),Z6208,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3054,Z7226,Z3054,Z3054⟩⟩,⟨⟨Z724,Z4716,Z724,Z724⟩,⟨(R (R Z1789 u3 3) u33 33),Z5681,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨Z2401,(R Z6492 u85 85),Z2401,Z2401⟩,⟨Z3211,Z7468,Z3211,Z3211⟩⟩,⟨⟨(R u82 Z1029 82),Z5041,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1934,Z5805,Z1934,Z1934⟩,⟨Z2646,(R Z6736 u85 85),Z2646,Z2646⟩,⟨Z3460,(R (R Z7702 u25 25) u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z310,Z3771,Z310,Z310⟩,⟨(R Z1411 u75 75),Z5298,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2153,Z6036,Z2153,Z2153⟩,⟨(R u49 Z2895 49),(R Z7061 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z605,Z4164,Z605,Z605⟩,⟨(R u96 Z1601 96),Z5531,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2281 112),(R Z6284 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3099,(R Z7306 u75 75),Z3099,Z3099⟩⟩,⟨⟨(R Z771 u75 75),Z4783,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1833,Z5724,Z1833,Z1833⟩,⟨(R u112 Z2433 112),Z6533,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7588,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1121 u18 18),Z5101,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1972,Z5828,Z1972,Z1972⟩,⟨Z2681,(R Z6826 u85 85),Z2681,Z2681⟩,⟨Z3524,(R (R Z7721 u25 25) u89 89),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3632,Z160,Z160⟩,⟨(R (R Z1196 u85 85) u119 119),Z5185,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2018,Z5862,Z2018,Z2018⟩,⟨Z2754,Z6888,Z2754,Z2754⟩⟩,⟨⟨Z378,Z3830,Z378,Z378⟩,⟨Z1466,Z5377,Z1466,Z1466⟩,⟨Z2184,(R Z6108 u75 75),Z2184,Z2184⟩,⟨Z2991,(R (R Z7119 u25 25) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z659,Z4512,Z659,Z659⟩,⟨(R u96 Z1649 96),Z5565,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2334,Z6344,Z2334,Z2334⟩,⟨Z3139,(R Z7355 u75 75),Z3139,Z3139⟩⟩,⟨⟨Z941,Z4899,Z941,Z941⟩,⟨Z1869,Z5757,Z1869,Z1869⟩,⟨(R u112 Z2479 112),Z6592,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3357,(R (R (R Z7640 u25 25) u85 85) u89 89),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3663,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1235 96),Z5225,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z5930,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2786 u114 114),Z6961,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z459,Z3869,Z459,Z459⟩,⟨(R u32 Z1522 32),Z5430,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2217,Z6150,Z2217,Z2217⟩,⟨Z3020,Z7152,Z3020,Z3020⟩⟩,⟨⟨Z695,Z4600,Z695,Z695⟩,⟨(R (R Z1733 u33 33) u50 50),Z5624,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2362 48),(R (R (R Z6449 u25 25) u85 85) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3181,(R (R Z7434 u25 25) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z1014,Z4965,Z1014,Z1014⟩,⟨Z1913,Z5783,Z1913,Z1913⟩,⟨(R u49 Z2579 49),Z6664,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3432,(R (R Z7688 u25 25) u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z287,Z3724,Z287,Z287⟩,⟨(R u82 Z1353 82),Z5272,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u9 Z2099 9),Z6004,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R u55 Z2841 55),Z6994,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨(R u9 Z515 9),Z3984,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1572,Z5498,Z1572,Z1572⟩,⟨(R u48 Z2253 48),Z6228,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3066,(R (R Z7239 u25 25) u89 89),Z3066,Z3066⟩⟩,⟨⟨Z738,Z4732,Z738,Z738⟩,⟨(R (R Z1814 u67 67) u115 115),Z5695,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),(R (R Z6500 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u55 Z3228 55),(R Z7569 u85 85),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z1044,Z5055,Z1044,Z1044⟩,⟨Z1950,Z5810,Z1950,Z1950⟩,⟨(R Z2650 u50 50),(R (R Z6753 u25 25) u89 89),(R Z2650 u50 50),(R Z2650 u50 50)⟩,⟨Z3503,(R (R Z7706 u25 25) u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z328,Z3794,Z328,Z328⟩,⟨(R u32 Z1420 32),Z5306,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2159,(R Z6054 u85 85),Z2159,Z2159⟩,⟨(R u49 Z2907 49),Z7076,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z616 u75 75),Z4224,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1605 96),Z5540,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,Z6300,Z2295,Z2295⟩,⟨Z3104,(R Z7330 u75 75),Z3104,Z3104⟩⟩,⟨⟨(R Z775 u75 75),Z4816,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1843,Z5731,Z1843,Z1843⟩,⟨(R u112 Z2437 112),Z6540,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7598,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u82 Z1138 82),Z5143,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1978,Z5833,Z1978,Z1978⟩,⟨(R u49 Z2688 49),(R (R Z6830 u25 25) u89 89),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3533,(R (R Z7726 u25 25) u89 89),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3641,Z185,Z185⟩,⟨(R (R Z1200 u85 85) u119 119),Z5191,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z2026 u119 119),Z5866,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2759 u50 50),Z6894,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z383,Z3847,Z383,Z383⟩,⟨Z1486,Z5394,Z1486,Z1486⟩,⟨Z2188,Z6120,Z2188,Z2188⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7123 u25 25) u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z666 u73 73),Z4528,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1653 96),Z5579,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2339,(R (R Z6406 u25 25) u89 89),Z2339,Z2339⟩,⟨(R Z3153 u121 121),(R Z7374 u75 75),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4904,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨(R Z1892 u33 33),Z5764,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u112 Z2483 112),Z6608,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3378,(R Z7659 u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z261,Z3670,Z261,Z261⟩,⟨(R u96 Z1242 96),Z5242,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z5956,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u55 Z2794 55),(R (R (R Z6971 u25 25) u85 85) u89 89),(R u55 Z2794 55),(R u55 Z2794 55)⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨(R u32 Z1533 32),Z5459,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2229,Z6168,Z2229,Z2229⟩,⟨Z3031,(R Z7175 u75 75),Z3031,Z3031⟩⟩,⟨⟨Z704,Z4628,Z704,Z704⟩,⟨Z1749,Z5643,Z1749,Z1749⟩,⟨(R u112 Z2376 112),(R Z6459 u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3190,(R (R Z7438 u25 25) u89 89),Z3190,Z3190⟩⟩,⟨⟨(R u82 Z1018 82),Z5000,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1920,Z5787,Z1920,Z1920⟩,⟨(R u49 Z2589 49),Z6684,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3437,(R (R Z7692 u25 25) u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3760,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1383 u25 25),Z5283,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2130 u121 121),Z6012,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2866,Z7038,Z2866,Z2866⟩⟩,⟨⟨(R u9 Z524 9),Z4028,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1576 32),Z5503,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2260 48),(R (R (R Z6250 u25 25) u75 75) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3075,(R (R Z7243 u25 25) u89 89),Z3075,Z3075⟩⟩,⟨⟨Z742,Z4743,Z742,Z742⟩,⟨Z1819,Z5707,Z1819,Z1819⟩,⟨(R u48 Z2409 48),(R (R Z6508 u25 25) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3250,(R (R Z7579 u25 25) u89 89),Z3250,Z3250⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5062,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1955,Z5814,Z1955,Z1955⟩,⟨Z2672,(R (R Z6782 u25 25) u89 89),Z2672,Z2672⟩,⟨Z3510,(R (R Z7711 u25 25) u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z341,Z3810,Z341,Z341⟩,⟨(R u32 Z1431 32),Z5311,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2167,Z6062,Z2167,Z2167⟩,⟨Z2952,Z7098,Z2952,Z2952⟩⟩,⟨⟨Z621,Z4276,Z621,Z621⟩,⟨(R u32 Z1628 32),Z5548,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2309,(R (R Z6308 u25 25) u89 89),Z2309,Z2309⟩,⟨Z3109,(R (R Z7338 u75 75) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4837,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1847,Z5743,Z1847,Z1847⟩,⟨(R u48 Z2462 48),Z6546,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3320,Z7611,Z3320,Z3320⟩⟩,⟨⟨(R Z1145 u85 85),Z5158,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u55 Z1989 55),Z5842,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u49 Z2698 49),(R (R Z6834 u25 25) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3579,Z7734,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3647,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1212 32),Z5213,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),Z5870,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2774,(R (R Z6906 u25 25) u89 89),Z2774,Z2774⟩⟩,⟨⟨Z404,Z3858,Z404,Z404⟩,⟨(R (R Z1513 u85 85) u89 89),Z5410,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2202,Z6132,Z2202,Z2202⟩,⟨Z3000,Z7128,Z3000,Z3000⟩⟩,⟨⟨Z671,Z4560,Z671,Z671⟩,⟨(R u96 Z1657 96),Z5583,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2343,Z6418,Z2343,Z2343⟩,⟨(R Z3157 u121 121),Z7415,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4920,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1899,Z5774,Z1899,Z1899⟩,⟨(R u49 Z2496 49),Z6624,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3385,(R Z7665 u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3701,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1307,Z5256,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z5972,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u55 Z2804 55),(R (R Z6983 u25 25) u89 89),(R u55 Z2804 55),(R u55 Z2804 55)⟩⟩,⟨⟨Z501,Z3878,Z501,Z501⟩,⟨(R u96 Z1547 96),Z5473,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2238 u75 75),(R (R Z6190 u25 25) u89 89),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7216 u25 25) u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z719,Z4668,Z719,Z719⟩,⟨(R (R Z1763 u66 66) u114 114),Z5652,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2386 112),(R Z6472 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3206,(R (R Z7443 u25 25) u89 89),Z3206,Z3206⟩⟩,⟨⟨Z1024,Z5022,Z1024,Z1024⟩,⟨Z1927,Z5795,Z1927,Z1927⟩,⟨Z2633,Z6710,Z2633,Z2633⟩,⟨Z3454,(R (R Z7697 u25 25) u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3764,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5290,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2136,Z6026,Z2136,Z2136⟩,⟨(R Z2888 u119 119),(R (R Z7056 u75 75) u85 85),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z567,Z4100,Z567,Z567⟩,⟨(R u32 Z1581 32),Z5508,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2274 112),(R Z6260 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3081,Z7263,Z3081,Z3081⟩⟩,⟨⟨Z749,Z4769,Z749,Z749⟩,⟨Z1824,Z5716,Z1824,Z1824⟩,⟨(R u112 Z2429 112),(R (R Z6524 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R Z3261 u119 119),(R (R Z7583 u25 25) u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1105,Z5083,Z1105,Z1105⟩,⟨Z1963,Z5824,Z1963,Z1963⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R (R Z6818 u25 25) u85 85) u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3517,(R (R Z7716 u25 25) u89 89),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3820,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1445 96),Z5336,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2171,Z6074,Z2171,Z2171⟩,⟨Z2965,(R (R (R Z7107 u25 25) u85 85) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z628,Z4384,Z628,Z628⟩,⟨(R u32 Z1640 32),Z5555,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2314,Z6316,Z2314,Z2314⟩,⟨Z3117,(R (R (R Z7346 u25 25) u75 75) u89 89),Z3117,Z3117⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4860,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1854,Z5747,Z1854,Z1854⟩,⟨(R u48 Z2471 48),Z6564,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3331,Z7617,Z3331,Z3331⟩⟩,⟨⟨(R u55 Z1161 55),Z5164,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R u55 Z1993 55),Z5850,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u113 Z2713 113),Z6839,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3613,Z7776,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3618,Z7832,Z141⟩,⟨Z1180,Z5182,Z1180,Z1180⟩,⟨Z2010,Z5858,Z2010,Z2010⟩,⟨Z2748,Z6857,Z2748,Z2748⟩⟩,⟨⟨Z354,Z3827,Z354,Z354⟩,⟨(R u96 Z1456 96),Z5372,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2180,Z6096,Z2180,Z2180⟩,⟨Z2984,(R Z7116 u85 85),Z2984,Z2984⟩⟩,⟨⟨Z652,Z4476,Z652,Z652⟩,⟨(R u96 Z1646 96),Z5562,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2331,Z6328,Z2331,Z2331⟩,⟨Z3130,(R (R (R Z7352 u25 25) u75 75) u89 89),Z3130,Z3130⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4881,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1860,Z5752,Z1860,Z1860⟩,⟨(R u112 Z2476 112),Z6580,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3341,(R (R (R Z7636 u25 25) u85 85) u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3658,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1221 32),Z5221,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z5914,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2782 u114 114),Z6937,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z3863,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5423,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2209,Z6144,Z2209,Z2209⟩,⟨Z3009,Z7139,Z3009,Z3009⟩⟩,⟨⟨Z680,Z4584,Z680,Z680⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5608,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2359 48),Z6440,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3176,(R Z7431 u85 85),Z3176,Z3176⟩⟩,⟨⟨Z999,Z4935,Z999,Z999⟩,⟨Z1907,Z5780,Z1907,Z1907⟩,⟨(R u55 (R u49 Z2576 49) 55),Z6648,(R u55 (R u49 Z2576 49) 55),(R u55 (R u49 Z2576 49) 55)⟩,⟨Z3395,(R Z7681 u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z281,Z3713,Z281,Z281⟩,⟨(R u82 Z1348 82),Z5266,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u9 Z2090 9),Z5994,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u55 Z2810 55),(R (R Z6989 u25 25) u89 89),(R u55 Z2810 55),(R u55 Z2810 55)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3886,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1558 96),Z5484,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2247 48),Z6212,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3055,(R (R (R Z7227 u25 25) u85 85) u89 89),Z3055,Z3055⟩⟩,⟨⟨Z735,Z4720,Z735,Z735⟩,⟨(R (R Z1791 u3 3) u33 33),Z5684,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u48 Z2402 48),(R (R Z6494 u25 25) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u55 Z3222 55),Z7473,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u82 Z1030 82),Z5047,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1943,Z5807,Z1943,Z1943⟩,⟨Z2647,(R (R Z6737 u25 25) u89 89),Z2647,Z2647⟩,⟨Z3467,(R (R Z7703 u25 25) u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z320,Z3773,Z320,Z320⟩,⟨(R (R Z1412 u75 75) u89 89),Z5303,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2154,(R Z6040 u75 75),Z2154,Z2154⟩,⟨(R u49 Z2898 49),Z7069,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z606,Z4168,Z606,Z606⟩,⟨(R u96 Z1602 96),Z5534,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2285 112),(R Z6288 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3100,(R (R (R Z7321 u25 25) u75 75) u89 89),Z3100,Z3100⟩⟩,⟨⟨(R Z772 u75 75),Z4798,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1834,Z5727,Z1834,Z1834⟩,⟨(R u112 Z2434 112),Z6534,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7590,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u82 Z1133 82),Z5107,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1974,Z5830,Z1974,Z1974⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z6827 u85 85),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3525,(R (R Z7722 u25 25) u89 89),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3633,Z161,Z161⟩,⟨(R (R Z1197 u85 85) u119 119),Z5186,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2021,Z5863,Z2021,Z2021⟩,⟨(R Z2755 u50 50),(R Z6889 u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z379,Z3831,Z379,Z379⟩,⟨Z1480,Z5381,Z1480,Z1480⟩,⟨Z2185,Z6110,Z2185,Z2185⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7120 u25 25) u89 89),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z660,Z4516,Z660,Z660⟩,⟨(R u96 Z1650 96),Z5574,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2335,Z6348,Z2335,Z2335⟩,⟨Z3145,(R Z7356 u75 75),Z3145,Z3145⟩⟩,⟨⟨(R Z958 u17 17),Z4900,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1870,Z5758,Z1870,Z1870⟩,⟨(R u112 Z2480 112),Z6596,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3359,(R (R (R Z7641 u25 25) u85 85) u89 89),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3665,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1236 96),Z5227,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z5934,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u55 Z2789 55),Z6962,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨(R u9 Z460 9),Z3870,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1523 32),Z5442,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2223,Z6152,Z2223,Z2223⟩,⟨Z3021,Z7155,Z3021,Z3021⟩⟩,⟨⟨Z697,Z4604,Z697,Z697⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5628,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),(R (R (R Z6450 u25 25) u85 85) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3182,(R (R Z7435 u25 25) u89 89),Z3182,Z3182⟩⟩,⟨⟨(R Z1015 u18 18),Z4971,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1917,Z5784,Z1917,Z1917⟩,⟨(R u55 (R u49 Z2586 49) 55),Z6668,(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩,⟨Z3433,(R (R Z7689 u25 25) u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z288,Z3756,Z288,Z288⟩,⟨(R Z1356 u89 89),Z5276,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u9 Z2102 9),Z6006,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u55 Z2843 55),Z7002,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z518,Z3988,Z518,Z518⟩,⟨(R u32 Z1573 32),Z5499,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2254 48),Z6232,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3067,(R (R Z7240 u25 25) u89 89),Z3067,Z3067⟩⟩,⟨⟨Z739,Z4734,Z739,Z739⟩,⟨(R (R Z1815 u67 67) u115 115),Z5697,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2406 48),(R (R Z6502 u25 25) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u55 Z3229 55),(R Z7573 u85 85),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R Z1064 u17 17),Z5056,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1951,Z5811,Z1951,Z1951⟩,⟨(R Z2651 u50 50),(R (R (R Z6768 u25 25) u75 75) u89 89),(R Z2651 u50 50),(R Z2651 u50 50)⟩,⟨Z3505,(R (R Z7707 u25 25) u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z329,Z3795,Z329,Z329⟩,⟨(R u32 Z1425 32),Z5307,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2162,(R Z6056 u85 85),Z2162,Z2162⟩,⟨(R u49 Z2910 49),Z7079,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z617,Z4232,Z617,Z617⟩,⟨(R u96 Z1606 96),Z5541,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2303,(R Z6302 u85 85),Z2303,Z2303⟩,⟨Z3105,(R Z7331 u75 75),Z3105,Z3105⟩⟩,⟨⟨Z777,Z4818,Z777,Z777⟩,⟨Z1844,Z5733,Z1844,Z1844⟩,⟨(R u48 Z2456 48),Z6541,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7602,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u82 Z1139 82),Z5146,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u55 Z1980 55),Z5834,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z6831 u25 25) u89 89),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3564,(R (R Z7730 u25 25) u89 89),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3642,Z186,Z186⟩,⟨(R u32 Z1206 32),Z5192,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2027 u119 119),Z5867,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2764,Z6895,Z2764,Z2764⟩⟩,⟨⟨Z392,Z3852,Z392,Z392⟩,⟨(R Z1489 u25 25),Z5396,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2189,(R Z6124 u85 85),Z2189,Z2189⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7125 u25 25) u89 89),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z667 u73 73),Z4532,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1654 96),Z5580,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2340,(R (R Z6408 u25 25) u89 89),Z2340,Z2340⟩,⟨(R Z3154 u121 121),(R Z7382 u75 75),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z967,Z4909,Z967,Z967⟩,⟨(R (R Z1894 u5 5) u33 33),Z5765,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2484 112),Z6612,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3380,(R Z7661 u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z262,Z3672,Z262,Z262⟩,⟨(R u96 Z1244 96),Z5248,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z5960,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u55 Z2795 55),(R Z6973 u85 85),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z478,Z3875,Z478,Z478⟩,⟨(R u32 Z1534 32),Z5463,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2232,Z6182,Z2232,Z2232⟩,⟨Z3032,(R (R (R Z7177 u25 25) u75 75) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z706,Z4652,Z706,Z706⟩,⟨(R Z1759 u114 114),Z5646,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2377 112),(R Z6460 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3191,(R (R Z7439 u25 25) u89 89),Z3191,Z3191⟩⟩,⟨⟨(R u82 Z1019 82),Z5001,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1922,Z5788,Z1922,Z1922⟩,⟨(R u49 Z2590 49),Z6688,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3439,(R (R Z7694 u25 25) u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3761,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1385,Z5284,Z1385,Z1385⟩,⟨(R (R Z2133 u73 73) u121 121),Z6020,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2878,(R (R Z7042 u25 25) u89 89),Z2878,Z2878⟩⟩,⟨⟨(R u9 Z525 9),Z4080,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1577 32),Z5505,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z6251 u25 25) u75 75) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3077,(R (R Z7245 u25 25) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z743,Z4750,Z743,Z743⟩,⟨Z1820,Z5712,Z1820,Z1820⟩,⟨(R u48 Z2410 48),(R (R Z6512 u25 25) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3253,(R (R Z7580 u25 25) u89 89),Z3253,Z3253⟩⟩,⟨⟨Z1095,Z5064,Z1095,Z1095⟩,⟨Z1956,Z5815,Z1956,Z1956⟩,⟨Z2673,Z6784,Z2673,Z2673⟩,⟨Z3512,(R (R Z7712 u25 25) u89 89),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z342,Z3813,Z342,Z342⟩,⟨(R u32 Z1432 32),Z5312,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2168,Z6064,Z2168,Z2168⟩,⟨Z2958,Z7100,Z2958,Z2958⟩⟩,⟨⟨Z622,Z4288,Z622,Z622⟩,⟨(R u32 Z1633 32),Z5550,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2310,Z6309,Z2310,Z2310⟩,⟨Z3111,(R (R (R Z7343 u25 25) u75 75) u89 89),Z3111,Z3111⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4848,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1848,Z5744,Z1848,Z1848⟩,⟨(R u48 Z2465 48),Z6548,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3322,Z7612,Z3322,Z3322⟩⟩,⟨⟨Z1148,Z5160,Z1148,Z1148⟩,⟨Z1990,Z5846,Z1990,Z1990⟩,⟨(R u49 Z2699 49),(R (R Z6836 u25 25) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3589,Z7735,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3649,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1215 32),Z5214,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),Z5871,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2775,(R (R (R Z6921 u25 25) u75 75) u89 89),Z2775,Z2775⟩⟩,⟨⟨Z405,Z3859,Z405,Z405⟩,⟨(R (R Z1514 u85 85) u89 89),Z5411,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2203,Z6134,Z2203,Z2203⟩,⟨Z3003,Z7130,Z3003,Z3003⟩⟩,⟨⟨Z676,Z4564,Z676,Z676⟩,⟨(R u96 Z1658 96),Z5585,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2344,Z6420,Z2344,Z2344⟩,⟨Z3158,Z7416,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4923,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1900,Z5776,Z1900,Z1900⟩,⟨(R u49 Z2499 49),Z6628,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3388,(R Z7666 u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3703,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1328 u18 18) u25 25),Z5257,(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,⟨(R u112 Z2074 112),Z5980,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u55 Z2805 55),(R (R Z6984 u25 25) u89 89),(R u55 Z2805 55),(R u55 Z2805 55)⟩⟩,⟨⟨Z504,Z3879,Z504,Z504⟩,⟨(R u96 Z1548 96),Z5476,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2239 u75 75),Z6196,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3048 u121 121),Z7217,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z720,Z4676,Z720,Z720⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R u112 Z2387 112),(R Z6476 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3207,Z7444,Z3207,Z3207⟩⟩,⟨⟨Z1025,Z5028,Z1025,Z1025⟩,⟨Z1930,Z5800,Z1930,Z1930⟩,⟨Z2634,Z6712,Z2634,Z2634⟩,⟨Z3455,(R (R Z7698 u25 25) u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z300,Z3765,Z300,Z300⟩,⟨(R Z1408 u89 89),Z5291,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2144,Z6028,Z2144,Z2144⟩,⟨(R Z2890 u119 119),(R (R (R Z7057 u25 25) u75 75) u89 89),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z588,Z4116,Z588,Z588⟩,⟨(R u32 Z1582 32),Z5524,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2275 112),(R Z6262 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3086,(R Z7294 u75 75),Z3086,Z3086⟩⟩,⟨⟨Z764,Z4774,Z764,Z764⟩,⟨Z1825,Z5720,Z1825,Z1825⟩,⟨(R u112 Z2430 112),(R (R Z6528 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R Z3262 u119 119),(R (R Z7585 u25 25) u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z1116 u18 18),Z5091,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1967,Z5825,Z1967,Z1967⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6819 u85 85),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3519,(R (R Z7717 u25 25) u89 89),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3821,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1446 96),Z5337,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2172,Z6076,Z2172,Z2172⟩,⟨(R Z2967 u50 50),(R Z7108 u85 85),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u9 Z630 9),Z4392,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1642 32),Z5556,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2315,Z6318,Z2315,Z2315⟩,⟨Z3118,(R (R (R Z7347 u25 25) u75 75) u89 89),Z3118,Z3118⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4863,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1856,Z5748,Z1856,Z1856⟩,⟨(R u112 Z2472 112),Z6568,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3333,Z7620,Z3333,Z3333⟩⟩,⟨⟨(R u55 Z1163 55),Z5171,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨(R u55 Z1996 55),Z5851,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 Z2724 113),Z6840,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3614,Z7785,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3619,Z7852,Z158⟩,⟨Z1191,Z5183,Z1191,Z1191⟩,⟨Z2014,Z5859,Z2014,Z2014⟩,⟨Z2749,Z6858,Z2749,Z2749⟩⟩,⟨⟨Z366,Z3828,Z366,Z366⟩,⟨(R u96 Z1457 96),Z5373,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2182,Z6100,Z2182,Z2182⟩,⟨Z2985,(R Z7117 u85 85),Z2985,Z2985⟩⟩,⟨⟨Z653,Z4492,Z653,Z653⟩,⟨(R u96 Z1647 96),Z5563,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2332,Z6332,Z2332,Z2332⟩,⟨Z3131,(R Z7353 u75 75),Z3131,Z3131⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4882,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1865,Z5754,Z1865,Z1865⟩,⟨(R u112 Z2477 112),Z6582,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3351,(R (R (R Z7637 u25 25) u85 85) u89 89),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3660,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1229 96),Z5223,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z5918,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2783 u114 114),Z6940,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z3866,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1520 32),Z5427,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2214,Z6146,Z2214,Z2214⟩,⟨Z3011,Z7146,Z3011,Z3011⟩⟩,⟨⟨Z689,Z4588,Z689,Z689⟩,⟨Z1712,Z5616,Z1712,Z1712⟩,⟨(R u48 Z2360 48),Z6444,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3179,(R Z7432 u85 85),Z3179,Z3179⟩⟩,⟨⟨Z1009,Z4936,Z1009,Z1009⟩,⟨Z1911,Z5781,Z1911,Z1911⟩,⟨(R u49 Z2577 49),Z6652,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3397,(R Z7685 u85 85),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z282,Z3715,Z282,Z282⟩,⟨(R u82 Z1350 82),Z5267,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2095,Z5996,Z2095,Z2095⟩,⟨(R u55 Z2813 55),(R (R Z6990 u25 25) u89 89),(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R Z511 u66 66),Z3976,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1559 96),Z5487,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),Z6216,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3060,(R Z7231 u85 85),Z3060,Z3060⟩⟩,⟨⟨Z736,Z4724,Z736,Z736⟩,⟨Z1796,Z5686,Z1796,Z1796⟩,⟨(R u48 Z2403 48),(R (R Z6496 u25 25) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u55 Z3225 55),(R (R (R Z7567 u25 25) u85 85) u89 89),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u82 Z1031 82),Z5051,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1945,Z5808,Z1945,Z1945⟩,⟨Z2648,Z6738,Z2648,Z2648⟩,⟨Z3500,(R (R Z7704 u25 25) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3774,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1418 32),Z5304,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2156,Z6044,Z2156,Z2156⟩,⟨(R u49 Z2901 49),(R (R Z7071 u25 25) u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z612 u75 75),Z4184,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1603 96),Z5536,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2286 112),(R Z6292 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3101,(R Z7323 u75 75),Z3101,Z3101⟩⟩,⟨⟨(R Z773 u75 75),Z4804,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1838,Z5728,Z1838,Z1838⟩,⟨(R u112 Z2435 112),Z6535,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7594,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u82 Z1134 82),Z5114,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1976,Z5831,Z1976,Z1976⟩,⟨(R u49 Z2686 49),(R Z6828 u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3528,(R (R Z7724 u25 25) u89 89),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3635,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5187,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2024 u119 119),Z5864,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2756 u50 50),(R (R Z6890 u25 25) u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z380,Z3832,Z380,Z380⟩,⟨Z1481,Z5389,Z1481,Z1481⟩,⟨Z2186,Z6112,Z2186,Z2186⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7121 u25 25) u89 89),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z664,Z4520,Z664,Z664⟩,⟨(R u96 Z1651 96),Z5576,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2337,(R Z6402 u85 85),Z2337,Z2337⟩,⟨Z3146,(R Z7371 u75 75),Z3146,Z3146⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4902,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1871,Z5759,Z1871,Z1871⟩,⟨(R u112 Z2481 112),Z6600,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3372,(R (R (R Z7642 u25 25) u85 85) u89 89),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3666,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1238 96),Z5230,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z5942,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u55 Z2792 55),Z6964,(R u55 Z2792 55),(R u55 Z2792 55)⟩⟩,⟨⟨(R u9 Z466 9),Z3871,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1531 32),Z5453,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2226,Z6160,Z2226,Z2226⟩,⟨Z3023,Z7166,Z3023,Z3023⟩⟩,⟨⟨Z702,Z4616,Z702,Z702⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5631,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),(R (R (R Z6452 u25 25) u85 85) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3184,(R (R Z7436 u25 25) u89 89),Z3184,Z3184⟩⟩,⟨⟨(R u82 Z1016 82),Z4992,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1918,Z5785,Z1918,Z1918⟩,⟨(R u55 (R u49 Z2587 49) 55),Z6672,(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩,⟨Z3434,(R (R Z7690 u25 25) u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z289,Z3758,Z289,Z289⟩,⟨Z1360,Z5280,Z1360,Z1360⟩,⟨(R Z2104 u33 33),Z6008,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u55 Z2847 55),Z7003,(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨Z519,Z4004,Z519,Z519⟩,⟨(R u32 Z1574 32),Z5501,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2255 48),(R (R Z6248 u75 75) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3068,(R (R Z7241 u25 25) u89 89),Z3068,Z3068⟩⟩,⟨⟨Z740,Z4737,Z740,Z740⟩,⟨(R (R Z1817 u67 67) u115 115),Z5704,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2407 48),(R (R Z6504 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3234,(R Z7576 u85 85),Z3234,Z3234⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5058,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1953,Z5812,Z1953,Z1953⟩,⟨(R Z2652 u50 50),(R Z6770 u75 75),(R Z2652 u50 50),(R Z2652 u50 50)⟩,⟨Z3506,(R (R Z7709 u25 25) u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z330,Z3799,Z330,Z330⟩,⟨(R u32 Z1426 32),Z5308,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2164,(R (R Z6058 u25 25) u89 89),Z2164,Z2164⟩,⟨Z2946,(R (R Z7096 u25 25) u89 89),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨(R u96 Z1607 96),Z5543,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2306,(R Z6304 u85 85),Z2306,Z2306⟩,⟨Z3106,(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),Z3106,Z3106⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4822,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1845,Z5734,Z1845,Z1845⟩,⟨(R u48 Z2457 48),Z6543,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7603,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u82 Z1140 82),Z5147,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1981,Z5836,Z1981,Z1981⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R Z6832 u25 25) u89 89),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3566,(R (R Z7731 u25 25) u89 89),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3644,Z187,Z187⟩,⟨(R u32 Z1209 32),Z5203,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2028 u119 119),Z5868,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2769,Z6896,Z2769,Z2769⟩⟩,⟨⟨Z401,Z3854,Z401,Z401⟩,⟨Z1502,Z5408,Z1502,Z1502⟩,⟨Z2192,(R (R Z6126 u25 25) u89 89),Z2192,Z2192⟩,⟨(R Z2998 u114 114),(R (R Z7126 u25 25) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z669 u73 73),Z4536,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1655 96),Z5581,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2341,Z6412,Z2341,Z2341⟩,⟨Z3155,(R (R Z7412 u25 25) u89 89),Z3155,Z3155⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4912,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5767,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2485 112),Z6620,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3382,(R Z7662 u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z263,Z3675,Z263,Z263⟩,⟨(R u96 Z1245 96),Z5250,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z5964,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u55 Z2796 55),(R Z6980 u85 85),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z497,Z3876,Z497,Z497⟩,⟨(R u32 Z1535 32),Z5464,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2236,Z6184,Z2236,Z2236⟩,⟨Z3035,Z7189,Z3035,Z3035⟩⟩,⟨⟨Z716,Z4656,Z716,Z716⟩,⟨(R (R Z1761 u66 66) u114 114),Z5649,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2378 112),(R Z6464 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3193,(R (R Z7441 u25 25) u89 89),Z3193,Z3193⟩⟩,⟨⟨Z1022,Z5007,Z1022,Z1022⟩,⟨Z1923,Z5792,Z1923,Z1923⟩,⟨(R u49 Z2591 49),Z6704,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3451,(R (R Z7695 u25 25) u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3762,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1395,Z5287,Z1395,Z1395⟩,⟨(R (R Z2134 u73 73) u121 121),Z6022,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2879,Z7044,Z2879,Z2879⟩⟩,⟨⟨Z531,Z4084,Z531,Z531⟩,⟨(R u32 Z1578 32),Z5506,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z6252 u25 25) u75 75) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3078,(R (R Z7246 u25 25) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z747,Z4751,Z747,Z747⟩,⟨Z1821,Z5714,Z1821,Z1821⟩,⟨(R u48 Z2411 48),(R (R Z6516 u25 25) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R Z3258 u119 119),(R (R Z7581 u25 25) u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z1099,Z5068,Z1099,Z1099⟩,⟨Z1957,Z5816,Z1957,Z1957⟩,⟨Z2674,(R (R Z6807 u25 25) u89 89),Z2674,Z2674⟩,⟨Z3514,(R (R Z7713 u25 25) u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z346,Z3816,Z346,Z346⟩,⟨(R u96 Z1440 96),Z5330,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2169,Z6068,Z2169,Z2169⟩,⟨Z2959,Z7101,Z2959,Z2959⟩⟩,⟨⟨(R u9 Z624 9),Z4308,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1634 32),Z5551,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2312,Z6311,Z2312,Z2312⟩,⟨Z3112,(R (R (R Z7344 u25 25) u75 75) u89 89),Z3112,Z3112⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4854,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1850,Z5745,Z1850,Z1850⟩,⟨(R u48 Z2466 48),Z6552,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3326,Z7615,Z3326,Z3326⟩⟩,⟨⟨(R u55 Z1152 55),Z5161,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨(R u55 Z1991 55),Z5848,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u49 Z2700 49),(R (R Z6837 u25 25) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3593,Z7748,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3651,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z5217,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),Z5872,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2776,(R Z6923 u75 75),Z2776,Z2776⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3860,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R Z1515 u89 89),Z5414,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2204,Z6136,Z2204,Z2204⟩,⟨Z3004,Z7131,Z3004,Z3004⟩⟩,⟨⟨Z677,Z4568,Z677,Z677⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5586,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨Z3163,Z7422,Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4927,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1901,Z5777,Z1901,Z1901⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z6632,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3390,(R Z7672 u85 85),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3704,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1329 u18 18) u25 25),Z5260,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R u112 Z2076 112),(R Z5984 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u55 Z2807 55),(R (R Z6985 u25 25) u89 89),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3880,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1549 96),Z5478,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2240 u75 75),Z6200,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7220,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z721,Z4688,Z721,Z721⟩,⟨(R Z1786 u33 33),Z5671,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u112 Z2388 112),(R Z6484 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3208,Z7447,Z3208,Z3208⟩⟩,⟨⟨(R u82 Z1027 82),Z5034,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1931,Z5801,Z1931,Z1931⟩,⟨Z2636,(R Z6719 u85 85),Z2636,Z2636⟩,⟨Z3456,(R (R Z7699 u25 25) u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z308,Z3767,Z308,Z308⟩,⟨(R (R Z1409 u75 75) u89 89),Z5293,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2145,Z6029,Z2145,Z2145⟩,⟨(R Z2891 u119 119),(R Z7059 u75 75),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z590,Z4148,Z590,Z590⟩,⟨(R u96 Z1599 96),Z5526,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2279 112),(R Z6272 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3087,(R (R (R Z7296 u25 25) u75 75) u89 89),Z3087,Z3087⟩⟩,⟨⟨Z766,Z4775,Z766,Z766⟩,⟨Z1827,Z5721,Z1827,Z1827⟩,⟨(R u112 Z2431 112),(R (R Z6530 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3264,(R (R Z7586 u25 25) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R Z1117 u18 18),Z5093,(R Z1117 u18 18),(R Z1117 u18 18)⟩,⟨Z1969,Z5826,Z1969,Z1969⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6820 u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3521,(R (R Z7718 u25 25) u89 89),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3823,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1450 96),Z5362,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2177,Z6080,Z2177,Z2177⟩,⟨(R Z2968 u50 50),(R Z7109 u85 85),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u9 Z631 9),Z4396,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1643 96),Z5557,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2326,Z6320,Z2326,Z2326⟩,⟨Z3121,(R (R (R Z7348 u25 25) u75 75) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u82 Z920 82),Z4867,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1857,Z5749,Z1857,Z1857⟩,⟨(R u112 Z2473 112),Z6572,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3335,(R (R (R Z7633 u25 25) u85 85) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u55 Z1164 55),Z5176,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R u55 Z1997 55),Z5852,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R (R Z2731 u85 85) u119 119),Z6841,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3615,Z7811,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32827 ok32827)
