import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s14167 : Store4 := (node (node (node (node (node (lf 2113546) (lf 113263121064130) (lf 1085498367650955440) (lf 137448483930126)) (node (lf 97316511015049) (lf 114912858300559) (lf 139105067180221) (lf 137452242026566)) (node (lf 1384489) (lf 14564384981) (lf 3178821) (lf 1384489)) (node (lf 16711622825) (lf 1990885) (lf 3506557) (lf 16711622825))) (node (node (lf 92919001391241) (lf 128107132035209) (lf 9298276040562678857908) (lf 129752707727386)) (node (lf 963870386017198226) (lf 7583965201) (lf 3227907) (lf 135255903092846)) (node (lf 16040452239) (lf 121510733373595) (lf 3195219) (lf 16040452239)) (node (lf 8389107771) (lf 136905372803273) (lf 78074452492296) (lf 8389107771))) (node (node (lf 42334217707533) (lf 12175256455500821782538) (lf 2039929) (lf 129755928952906)) (node (lf 10404224882845128286218) (lf 22683533398) (lf 3490065) (lf 10404224882845128286218)) (node (lf 3959873589) (lf 8389369885) (lf 3342691) (lf 3959873589)) (node (lf 12819325111) (lf 68726792478797) (lf 137448081276936) (lf 12819325111))) (node (node (lf 9961448981879765196810) (lf 130306155323595) (lf 69827243499579) (lf 137455329034356)) (node (lf 1302559) (lf 65426780905495) (lf 3326245) (lf 1302559)) (node (lf 12416639127) (lf 14967070879) (lf 3162487) (lf 12416639127)) (node (lf 1515697) (lf 140203907735759) (lf 129751768203276) (lf 1515697)))) (node (node (node (lf 13020315780) (lf 5973286983) (lf 16846348531) (lf 1228822)) (node (lf 936845489248239752) (lf 122609439694991) (lf 69827243729007) (lf 134153975529546)) (node (lf 15637815465) (lf 16711885001) (lf 3342661) (lf 15637815465)) (node (lf 8254906427) (lf 16443580645) (lf 954870333855924252) (lf 8254906427))) (node (node (lf 900803498022609028) (lf 1044953874296258696) (lf 1684415537855774774) (lf 137449289236506)) (node (lf 1261056277933662230) (lf 14027448465) (lf 3318163) (lf 137455463252086)) (node (lf 3288703017) (lf 138003676356763) (lf 3342675) (lf 3288703017)) (node (lf 12685107373) (lf 1080992018976014504) (lf 111059801817096) (lf 12685107373))) (node (node (lf 112710479126669) (lf 120410416455883) (lf 136905775554793) (lf 137452510462026)) (node (lf 120407194820755) (lf 761941) (lf 3326231) (lf 120407194820755)) (node (lf 1482805) (lf 14832853149) (lf 3506539) (lf 1482805)) (node (lf 12819292335) (lf 68726792233005) (lf 82472767504396) (lf 12819292335))) (node (node (lf 113811198713999) (lf 130305886871693) (lf 140204578660539) (lf 130851950936086)) (node (lf 105014032031887) (lf 135804653068487) (lf 3162419) (lf 105014032031887)) (node (lf 16577388695) (lf 17114587343) (lf 3309943) (lf 16577388695)) (node (lf 5704884297) (lf 139654084812974) (lf 137448349712396) (lf 5704884297)))) (node (node (node (lf 1188972293469110281) (lf 57729259986953) (lf 1675407238955171892) (lf 129752439291926)) (node (lf 47832447049751) (lf 131405532684431) (lf 140204578693311) (lf 134155988795496)) (node (lf 1044936280432255112) (lf 1794139) (lf 3293511) (lf 1044936280432255112)) (node (lf 138001528610971) (lf 62129453998121) (lf 1135020368882270286) (lf 138001528610971))) (node (node (lf 1006739467) (lf 58829979623499) (lf 136905775308983) (lf 1933420)) (node (lf 118759605084310) (lf 16174948553) (lf 3547567) (lf 9224434997425697816650)) (node (lf 11879702697) (lf 1126021967399051418) (lf 3408225) (lf 11879702697)) (node (lf 12685058205) (lf 8255283307) (lf 134149546344456) (lf 12685058205))) (node (node (lf 918820095555379332) (lf 119860593516738) (lf 136905641107641) (lf 137454523727976)) (node (lf 981886983818403986) (lf 16376332501) (lf 3391773) (lf 981886983818403986)) (node (lf 12617973941) (lf 6376087639) (lf 3244399) (lf 12617973941)) (node (lf 17114325167) (lf 1135039063399366828) (lf 130851279847436) (lf 17114325167))) (node (node (lf 113261375783055) (lf 1062970472298815628) (lf 1144052310303523002) (lf 9002920917566147346454)) (node (lf 999903581552427150) (lf 999917878962077846) (lf 3326259) (lf 999903581552427150)) (node (lf 8120639541) (lf 1827037) (lf 3187075) (lf 8120639541)) (node (lf 21743960140) (lf 62129856946281) (lf 134149948997646) (lf 21743960140)))) (node (node (node (lf 92918464454789) (lf 114912455614601) (lf 9298276040563618513076) (lf 137449020801046)) (node (lf 118209782161559) (lf 8781650092566125265038) (lf 3162371) (lf 134156257230956)) (node (lf 1433647) (lf 6107521051) (lf 3293515) (lf 1433647)) (node (lf 137451705688218) (lf 136905372803301) (lf 7822347327737772490804) (lf 137451705688218))) (node (node (lf 5033287691) (lf 50033081278475) (lf 1144050661371822262) (lf 2048122)) (node (lf 32437673615371) (lf 6107619413) (lf 3326217) (lf 32437673615371)) (node (lf 11879686289) (lf 6241869901) (lf 3195235) (lf 11879686289)) (node (lf 4228341815) (lf 8255266891) (lf 127552476479496) (lf 4228341815))) (node (node (lf 25839664226315) (lf 5167996941) (lf 2056315) (lf 134156391448686)) (node (lf 103914386186381) (lf 5973401623) (lf 3178789) (lf 103914386186381)) (node (lf 3825655831) (lf 8523603999) (lf 3506545) (lf 3825655831)) (node (lf 1564857) (lf 1957999) (lf 84671790792716) (lf 1564857))) (node (node (lf 10035389090457605750796) (lf 61028197556239) (lf 14020088513050138345532) (lf 129755660517446)) (node (lf 12282355881) (lf 1777753) (lf 3350935) (lf 12282355881)) (node (lf 16711622839) (lf 1810641) (lf 3342715) (lf 16711622839)) (node (lf 179225630408775) (lf 132507192107185) (lf 129751902421006) (lf 179225630408775))))) (node (node (node (node (lf 1204357) (lf 117661167575234) (lf 1085497268139327664) (lf 7453376396575170412558)) (node (lf 114908697059465) (lf 122609439695047) (lf 139104664527037) (lf 127556905664586)) (node (lf 7046766601) (lf 14564384969) (lf 3195205) (lf 7046766601)) (node (lf 16711622809) (lf 1876163) (lf 3383707) (lf 16711622809))) (node (node (lf 110512261177481) (lf 128107668906121) (lf 69826975031351) (lf 130852219371546)) (node (lf 963870386419859607) (lf 14027448525) (lf 3252619) (lf 137454926381166)) (node (lf 1071961176731410574) (lf 138003542139035) (lf 3227987) (lf 1071961176731410574)) (node (lf 4094074925) (lf 136905372803241) (lf 78074452492296) (lf 4094074925))) (node (node (lf 9887797121270329483274) (lf 12175328513094859710474) (lf 66528440393833) (lf 130855440597066)) (node (lf 10404369013426501148682) (lf 1744981) (lf 3211543) (lf 10404369013426501148682)) (node (lf 20535754804) (lf 14832853205) (lf 3178857) (lf 20535754804)) (node (lf 12819325103) (lf 68726792478765) (lf 9003074032256896827400) (lf 12819325103))) (node (node (lf 9961593097067841052682) (lf 114912724082829) (lf 67627146502203) (lf 137455463252086)) (node (lf 17044242358287) (lf 135804250415303) (lf 3424553) (lf 17044242358287)) (node (lf 16577405111) (lf 14967038159) (lf 3211639) (lf 16577405111)) (node (lf 104466222612656) (lf 140203907735727) (lf 130851279847436) (lf 104466222612656)))) (node (node (node (lf 9463472261) (lf 7047028807) (lf 2007157) (lf 108861718052886)) (node (lf 10403111059) (lf 131405532717199) (lf 140204578889967) (lf 135253487173706)) (node (lf 12416524425) (lf 14564270233) (lf 3162439) (lf 12416524425)) (node (lf 8254873627) (lf 16443613413) (lf 963877533110681628) (lf 8254873627))) (node (node (lf 900812294115631236) (lf 1663051) (lf 136905775538359) (lf 1622086)) (node (lf 1261056277933662216) (lf 14027432137) (lf 3326211) (lf 9224434995226674561094)) (node (lf 3288702993) (lf 138003407790235) (lf 3359067) (lf 3288702993)) (node (lf 12685107357) (lf 1117020815994978472) (lf 127552476479496) (lf 12685107357))) (node (node (lf 112710479093893) (lf 981897982156300482) (lf 136905775554777) (lf 129757942218856)) (node (lf 120409073901723) (lf 7852499029) (lf 3424537) (lf 120409073901723)) (node (lf 466997) (lf 16980353237) (lf 3178861) (lf 466997)) (node (lf 12819292319) (lf 13429788193594314408012) (lf 84671790792716) (lf 12819292319))) (node (node (lf 113811198828687) (lf 130306155323533) (lf 1144052860663513306) (lf 134150485868566)) (node (lf 122606218076303) (lf 135804653068439) (lf 3195187) (lf 122606218076303)) (node (lf 1107989974287310998) (lf 14966972575) (lf 3375481) (lf 1107989974287310998)) (node (lf 178126521466952) (lf 131957436039342) (lf 1163278) (lf 178126521466952)))) (node (node (node (lf 1188989886728896521) (lf 7047094345) (lf 139104933028083) (lf 130851950936086)) (node (lf 1252030385236410391) (lf 131406606491791) (lf 140204310388959) (lf 135255500439656)) (node (lf 1417261) (lf 6376087627) (lf 3342663) (lf 1417261)) (node (lf 104466222637210) (lf 66527500509225) (lf 1135023667417153620) (lf 104466222637210))) (node (node (lf 1812045835) (lf 50032947060747) (lf 140204310421719) (lf 1949806)) (node (lf 118759605084296) (lf 14027399313) (lf 3178761) (lf 9003083075740035301450)) (node (lf 11879702673) (lf 1126020867820175514) (lf 3490145) (lf 11879702673)) (node (lf 16980091061) (lf 7315742795) (lf 135249057988616) (lf 16980091061))) (node (node (lf 918828891648401540) (lf 1679437) (lf 1121531563521802424) (lf 130857722298476)) (node (lf 981886983952621714) (lf 16376365269) (lf 3490077) (lf 981886983952621714)) (node (lf 16376070325) (lf 6376087631) (lf 3285391) (lf 16376070325)) (node (lf 17114325151) (lf 1080994217999302828) (lf 134149814779916) (lf 17114325151))) (node (node (lf 113261375897743) (lf 1695823) (lf 2072701) (lf 108861986488346)) (node (lf 19596148776) (lf 1108007568621101206) (lf 3522871) (lf 19596148776)) (node (lf 12416639157) (lf 1827033) (lf 3219847) (lf 12416639157)) (node (lf 1630279) (lf 62129856913457) (lf 137448483930126) (lf 1630279)))) (node (node (node (lf 110510650499205) (lf 128107668906183) (lf 9298276040563618382004) (lf 1261594)) (node (lf 118209782145171) (lf 5436465225) (lf 3187075) (lf 135255768875116)) (node (lf 61027123585039) (lf 8255135771) (lf 3342667) (lf 61027123585039)) (node (lf 1548349) (lf 132506789388457) (lf 8043735281518988918842) (lf 1548349))) (node (node (lf 5033385995) (lf 58829174300683) (lf 1117028513516011702) (lf 111063962566726)) (node (lf 50029859659787) (lf 185823505596500) (lf 3244301) (lf 50029859659787)) (node (lf 11879653521) (lf 8389369941) (lf 3228003) (lf 11879653521)) (node (lf 4228341791) (lf 13355992209000642732106) (lf 129751499767816) (lf 4228341791))) (node (node (lf 43431850270731) (lf 59928551710733) (lf 68727732002875) (lf 135255903092846)) (node (lf 121506572230797) (lf 7986667591) (lf 3195173) (lf 121506572230797)) (node (lf 4228309015) (lf 14967070935) (lf 3178869) (lf 4228309015)) (node (lf 1564849) (lf 13503584177088541573198) (lf 108861046964236) (lf 1564849))) (node (node (lf 10035389090457605734408) (lf 61028197523471) (lf 139105067245805) (lf 130855172161606)) (node (lf 1425576) (lf 5973401673) (lf 3375425) (lf 1425576)) (node (lf 12416622761) (lf 1777873) (lf 3391869) (lf 12416622761)) (node (lf 179226167279687) (lf 132507057856689) (lf 130851414065166) (lf 179226167279687))))) (node (node (node (node (lf 1597573) (lf 117661570228418) (lf 16577896691) (lf 9002902898769591320590)) (node (lf 936845489248256140) (lf 131405532717255) (lf 1139544861982818492) (lf 129755928952906)) (node (lf 10920940896786848227336) (lf 16711885015) (lf 3260741) (lf 10920940896786848227336)) (node (lf 1531963) (lf 16242213058) (lf 900827138327379996) (lf 1531963))) (node (node (lf 110512261243017) (lf 1044953874766045382) (lf 1684415537923154006) (lf 134150754304026)) (node (lf 963870386419851410) (lf 14027448521) (lf 3260675) (lf 135256305746036)) (node (lf 3288719377) (lf 138003676356811) (lf 3277139) (lf 3288719377)) (node (lf 8389107741) (lf 132506789159081) (lf 82472499068936) (lf 8389107741))) (node (node (lf 86321394720901) (lf 12175328519691929477130) (lf 13872496543862660726840) (lf 134153975529546)) (node (lf 120407194837147) (lf 729173) (lf 3277079) (lf 120407194837147)) (node (lf 20535787572) (lf 14832853197) (lf 3211625) (lf 20535787572)) (node (lf 12819325087) (lf 59930564993069) (lf 9003083039456151584776) (lf 12819325087))) (node (node (lf 9961593105864873598986) (lf 130306960629963) (lf 13946297033705294348346) (lf 111060741341206)) (node (lf 10551960982613777399822) (lf 119311441649815) (lf 3391789) (lf 10551960982613777399822)) (node (lf 12819292311) (lf 17114587351) (lf 3252619) (lf 12819292311)) (node (lf 1630403) (lf 132507191861423) (lf 134149814779916) (lf 1630403)))) (node (node (node (lf 9396355205) (lf 4899528713) (lf 68727597867061) (lf 111060741341206)) (node (lf 10335994003) (lf 131406606491847) (lf 140204578889951) (lf 137452510462026)) (node (lf 15637881001) (lf 16711884953) (lf 3211591) (lf 15637881001)) (node (lf 11585104751533025091610) (lf 134156258181349) (lf 1135014318951071772) (lf 11585104751533025091610))) (node (node (lf 900812294652502148) (lf 50033081294923) (lf 140204444672215) (lf 1654858)) (node (lf 119307280507017) (lf 16174948557) (lf 3350935) (lf 9224471024023693590598)) (node (lf 7583703085) (lf 1126021967399051466) (lf 3318163) (lf 7583703085)) (node (lf 16980091067) (lf 1117024664621220008) (lf 129751499767816) (lf 16980091067))) (node (node (lf 112711552966797) (lf 113263389532354) (lf 136905775456473) (lf 130857453863016)) (node (lf 837756402579759250) (lf 958549) (lf 3244315) (lf 837756402579759250)) (node (lf 499765) (lf 16980353229) (lf 3244397) (lf 499765)) (node (lf 17114325175) (lf 13429734148749316948012) (lf 1146892) (lf 17114325175))) (node (node (lf 95668115996815) (lf 130306960629901) (lf 1144052860663513274) (lf 135249997512726)) (node (lf 999903581552459926) (lf 135804116066455) (lf 3277107) (lf 999903581552459926)) (node (lf 3825655849) (lf 17114587295) (lf 3449251) (lf 3825655849)) (node (lf 21743894600) (lf 139654017433774) (lf 129751902421006) (lf 21743894600)))) (node (node (node (lf 1188989886728962057) (lf 7047028745) (lf 139104664330421) (lf 134150485868566)) (node (lf 1252047979033116695) (lf 8781650092566125297862) (lf 1148555359906676926) (lf 137454523727976)) (node (lf 7315234829) (lf 6376087579) (lf 3162443) (lf 7315234829)) (node (lf 137451705696443) (lf 1621361844068098088) (lf 1135024766928781398) (lf 137451705696443))) (node (node (lf 5033271307) (lf 58829040082955) (lf 135805995245751) (lf 1998964)) (node (lf 1269787) (lf 16174948497) (lf 3211529) (lf 9224471026222716846154)) (node (lf 16174686383) (lf 1126021967331803290) (lf 3514795) (lf 16174686383)) (node (lf 12684992669) (lf 8255299691) (lf 82472499068936) (lf 12684992669))) (node (node (lf 918828892453707908) (lf 5436448843) (lf 1121531562716496056) (lf 134156257230956)) (node (lf 10478164998020038606860) (lf 1761367) (lf 3490079) (lf 10478164998020038606860)) (node (lf 16376103093) (lf 6376054863) (lf 3408241) (lf 16376103093)) (node (lf 1441185969646010416) (lf 1135039063399170220) (lf 137448349712396) (lf 1441185969646010416))) (node (node (lf 1187857) (lf 61028197556295) (lf 14020088513050675347548) (lf 111063962566726)) (node (lf 19596214312) (lf 1108004270018969750) (lf 3359035) (lf 19596214312)) (node (lf 12416639145) (lf 1827025) (lf 3244411) (lf 12416639145)) (node (lf 47834058006599) (lf 13577312605488510795824) (lf 108861181181966) (lf 47834058006599)))) (node (node (node (lf 92919001325701) (lf 119310502125705) (lf 9150688575524852891828) (lf 111061009776666)) (node (lf 819742003801809042) (lf 5436465169) (lf 3195139) (lf 137454792163436)) (node (lf 11879702671) (lf 104576584825608357357895706) (lf 3457357) (lf 11879702671)) (node (lf 4094124085) (lf 136904835899561) (lf 76974940848136) (lf 4094124085))) (node (node (lf 1155085) (lf 58829979607051) (lf 1144050661371592886) (lf 134153707094086)) (node (lf 50031738740763) (lf 22683500628) (lf 3244303) (lf 50031738740763)) (node (lf 16174686377) (lf 6241820701) (lf 3260771) (lf 16174686377)) (node (lf 8523341883) (lf 1941613) (lf 134149546344456) (lf 8523341883))) (node (node (lf 25840603750411) (lf 7315496973) (lf 69827243630683) (lf 137454926381166)) (node (lf 120958896808090) (lf 5839052823) (lf 3260709) (lf 120958896808090)) (node (lf 7986405399) (lf 14967070927) (lf 3277173) (lf 7986405399)) (node (lf 1548473) (lf 13503521126143666798638) (lf 111060070252556) (lf 1548473))) (node (node (lf 79724190736521) (lf 114912858300615) (lf 139105067245789) (lf 134153707094086)) (node (lf 1491112) (lf 5973385289) (lf 3408193) (lf 1491112)) (node (lf 16711622837) (lf 122060556402896) (lf 3416479) (lf 16711622837)) (node (lf 179226167328839) (lf 1085498367919587504) (lf 134149948997646) (lf 179226167328839))))) (node (node (node (node (lf 1597587) (lf 1646665) (lf 16846332147) (lf 84672461881366)) (node (lf 936845489248256136) (lf 113813078204559) (lf 2089087) (lf 130855440597066)) (node (lf 11879653513) (lf 16711885013) (lf 3293509) (lf 11879653513)) (node (lf 4094124059) (lf 15906709733) (lf 927848736091652124) (lf 4094124059))) (node (node (lf 756688309946753156) (lf 1044949476249747592) (lf 1684412239320891446) (lf 135250265948186)) (node (lf 1253401) (lf 16174948559) (lf 3293443) (lf 137455329034356)) (node (lf 7583703087) (lf 122610245001371) (lf 3293523) (lf 7583703087)) (node (lf 12685107381) (lf 1117024664621449416) (lf 1114120) (lf 12685107381))) (node (node (lf 112709673787525) (lf 12175328519692063694858) (lf 13872496542763149099064) (lf 135253487173706)) (node (lf 120407060603027) (lf 7852466261) (lf 3293463) (lf 120407060603027)) (node (lf 20535787574) (lf 16980353243) (lf 3309929) (lf 20535787574)) (node (lf 17114325179) (lf 62129722466349) (lf 78074720927756) (lf 17114325179))) (node (node (lf 96217938927759) (lf 121509793849485) (lf 13946306040904549089338) (lf 129752439291926)) (node (lf 87421577519247) (lf 135804250415255) (lf 3506477) (lf 87421577519247)) (node (lf 16577454263) (lf 14967038111) (lf 3277175) (lf 16577454263)) (node (lf 1663171) (lf 139654084813006) (lf 135249326424076) (lf 1663171)))) (node (node (node (lf 1122313) (lf 44535120453641) (lf 1675405039931916340) (lf 127553416003606)) (node (lf 1237015) (lf 122609439662223) (lf 140204578824415) (lf 129757942218856)) (node (lf 15637749897) (lf 9150562459341049888920) (lf 3260743) (lf 15637749897)) (node (lf 138001394393243) (lf 1908841) (lf 1135017070347386952) (lf 138001394393243))) (node (node (lf 900812294652559497) (lf 43435877294091) (lf 140204444672183) (lf 1900648)) (node (lf 101165338640520) (lf 14027432081) (lf 3514795) (lf 8781695125257353756746)) (node (lf 7583703057) (lf 999920078253801626) (lf 3375457) (lf 7583703057)) (node (lf 12685058221) (lf 7449976939) (lf 130851011411976) (lf 12685058221))) (node (node (lf 774704907479523460) (lf 119860459299010) (lf 136905641238745) (lf 135255500439656)) (node (lf 981871590655615122) (lf 14765719765) (lf 3277083) (lf 981871590655615122)) (node (lf 958517) (lf 14832738461) (lf 3211631) (lf 958517)) (node (lf 12819226783) (lf 1135039063399366860) (lf 129751768203276) (lf 12819226783))) (node (node (lf 113260302041231) (lf 990906280989769868) (lf 1135045111048782010) (lf 137449020801046)) (node (lf 999903581552459918) (lf 1108007568621101254) (lf 3309875) (lf 999903581552459918)) (node (lf 8120639543) (lf 1585318752055656528) (lf 3539321) (lf 8120639543)) (node (lf 21743960136) (lf 1974385) (lf 130851414065166) (lf 21743960136)))) (node (node (node (lf 84122371432581) (lf 128107132035271) (lf 9298276040563618513108) (lf 135249997512726)) (node (lf 87421443301523) (lf 8191291231262545068174) (lf 1148553160883421374) (lf 130857722298476)) (node (lf 11068532865974057410572) (lf 8255135819) (lf 3244363) (lf 11068532865974057410572)) (node (lf 137451571470490) (lf 1621357445551554600) (lf 6641539521041959993372) (lf 137451571470490))) (node (node (lf 1812062219) (lf 58829979639883) (lf 1144050661371822294) (lf 2015350)) (node (lf 50031738724379) (lf 8855378520966094717072) (lf 3293449) (lf 50031738724379)) (node (lf 11879686313) (lf 6241869909) (lf 3162467) (lf 11879686313)) (node (lf 16980091037) (lf 7449960523) (lf 111059801817096) (lf 16980091037))) (node (node (lf 1171471) (lf 7315497035) (lf 1121530463204868280) (lf 137454792163436)) (node (lf 1279072875734867980) (lf 5973401671) (lf 3522847) (lf 1279072875734867980)) (node (lf 1499191) (lf 8523604047) (lf 3482023) (lf 1499191)) (node (lf 1564861) (lf 1135037413527748780) (lf 82472767504396) (lf 1564861))) (node (node (lf 9346855575561) (lf 43435743043599) (lf 14020088513050675216444) (lf 127556637229126)) (node (lf 19596214316) (lf 1108007568553853078) (lf 3506491) (lf 19596214316)) (node (lf 12416639129) (lf 1810649) (lf 3277179) (lf 12416639129)) (node (lf 1468220762757857351) (lf 132507192107241) (lf 111060204470286) (lf 1468220762757857351)))) (node (node (node (lf 110512261111941) (lf 128106595147913) (lf 9298262528114529304756) (lf 127553684439066)) (node (lf 963857191877664914) (lf 5436448841) (lf 3219847) (lf 134156391448686)) (node (lf 12819226767) (lf 138003542139083) (lf 3162451) (lf 12819226767)) (node (lf 4094124077) (lf 128108474212521) (lf 9076428662987640897544) (lf 4094124077))) (node (node (lf 24740957921293) (lf 12175328519692063703115) (lf 1144050111280234678) (lf 127556905664586)) (node (lf 50031738707979) (lf 22683533396) (lf 3440913) (lf 50031738707979)) (node (lf 16174686353) (lf 8389369933) (lf 3309923) (lf 16174686353)) (node (lf 8523341855) (lf 62129722712109) (lf 135249057988616) (lf 8523341855))) (node (node (lf 43432789794827) (lf 100344827939109294114947084) (lf 69827243630651) (lf 135256305746036)) (node (lf 120958896808076) (lf 7986667543) (lf 3309861) (lf 120958896808076)) (node (lf 11437512784544570728470) (lf 17114587355) (lf 3309941) (lf 11437512784544570728470)) (node (lf 1548465) (lf 13503584176538449985582) (lf 127552744914956) (lf 1548465))) (node (node (lf 114908697059469) (lf 131405666967755) (lf 139105067245757) (lf 135253218738246)) (node (lf 1491118) (lf 5973286937) (lf 3440961) (lf 1491118)) (node (lf 12416524441) (lf 2900074) (lf 3473789) (lf 12416524441)) (node (lf 118211393167559) (lf 1085498367919390896) (lf 135249460641806) (lf 118211393167559))))))
set_option maxRecDepth 524288 in
private def p14167 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbb4102413980aa014409c8086821b04340b180fc82ab065c0eb819882a705540ee81528f57002c05680288f530c44139824e8f4f094c3d2c2730499157e20882bf0dca157a35fc6bf03dd1e8e16685428f4307941c2474b8dea14bc3a5402980fa00a229dc2330d8d145e35c85170db61b8411f82730f26081226cc00b0a75103620684d901e9154618c82be8a8315442a0479f859a07ba3cec6db0f3713b40a14391872203ca3ccc2df0a791e5e36c80f68f2b09c41264027804e0e7c014454d82ba15323c9c2d505811e163c281448f230e2c1c2478f85b60b023c6c101022603ca3c5c4df01e51e2601b84a68af71d6c0f7436f8af60dba3c3c3170581010e01880428f0b1b7415f47838db203ca3c0c01303f212e4289477f84d209323bec20b0ef707e43bcc7530a151c76105871c8eef05e422a4775826a0ffa3b9c123026203f2077c1cf01dd0096012817f01651dc616d81fc8edf04641ee476d840e080a3b5c0e9023e01ca3b4c15701f91d9e0ae8146882b101c20a846e8ecb0b6c0fd4763854e08023b0c2150a691d7e09f80708ebb0af43adc20705aa080a242c6cf0ea2145c12141ad88e211ac0d684848eb306cc242445382f2114a38fc1ed0e3e03ca3abc20b03d91d560ae86d48487081c12147538d9207b23a8c49b03d91d3e06c80cc8e9b121c214474b87e20e5a3a4c10901f513ce20384f28e8f057439e47458aaa09d40fe4743898602522a2c6e1058113de2a2856889ab135427b47418aaa07ea39fc31105811cf60a781428e7708440fd473982ae1cde08080fc8e6b15141bf46eb8dd60af2398c0e700d91b2e07f80fb01d2160e0ba816a8323063c0c881e28ae709dc3614571841a07ea2b6c2a70ad9090e12182008adb04f42014565820603ca2aec2470ab70b541398204897f0c64100820304e60b5412386fb0a59049e09384be8aaf040407d44bb824203ea23ec2bd0dba050a03bc40708fa11ba021c0770d9e12ec02145538d9607b22a6c6f50ac6109a2a4c18509f1090e13982428a8b1b9415e4543857a1b9c0f8425b84b6090a29ac25703d9109624384248a5b0c6416044f988520b04243831108e1135629a84d4800313e400044f189f213c2264c4f9099112e627c84b8898f14b426344b78a5a12da28ec5570a3914ae2c1852a8a7f154c2ae44cf8aa6133a298c5650a9912ee2b284ba8a5f15cc2a244b58ae612d227fc5710ab5138e2b88542877715241dd437f8a7e0dfa1b7c53106dd12ae297836e800312ac0004297876a1cc2128c35d052d09360f3824c84070794101420183ca0802127c1e704a1092e0f3824a83ab079c1274105820a075427f856d09c513ee27d81d48aeb039c037453b80fa014a293c08b01ce034a211c37f0daa14fc29d852d0aca149c2ba842305811cce1dc83b10d091cc61d7869c8d6f0b6c398455186fe1adc2a844a384ae128a2a0c3b50a81136e35e84da8e630c5c377472f876a1224233472d80161c82395c6bd09d51c6e17081fc80cb00dc03244438886109a2b3c5530acd15de2a9857689b30dfc38d84d88d770ebc36d45398aca1542270c53909c1119e23386bb0ae9153e04580e7014914f629e82c08a8312241ef44bd8ae6153a250c54106fd108e211846680cb038c0328001094212f2394c3770362037a1b2c35f092d08a61b282ee844f089c1bd8228852f0a8c14b470d855614361a2837c8183000428680c08ab31564260c5350981160620284f387120e12269c5810a6a134a26bc405070912c625884d6899715b426544bf89fe0752055c70d03a901ee055807b099615b425f415f8ade057c25884f28e4f10a427585638ae6158a392c1f10d7f1c7c07a456b89ea15aa2aac6bf06fd13962aa84e48a6f14040f844218a6e0dfa20dc4210702106a391c00b00111c8604580088afb1b24285457b8afa15ea38fc4df0a0f14b4283471d83da14061bf85010e3715c429b45258582129600085250aa61292268c0e7019d12ce2b884b2840b079410240d789a2035a38cc1ab0e2f07040f14715880e0e12389c2b108050a5e124829689fb13f40ea471187e20f72387c1e5001113461b784d10afa14c2386c4fd0a6715f427244af895e14cc1b7470b84920cba261c57309851c2618484548a47030c29184cd8aca1332383c40907091c161c383848e070d34242470183a2122c09146ff8382064a37ec3b30c611bee28b85228df3159425e46f7891610fa27ac58309e915562be85548953149c20884a90abd152e2b8854a8deb14e41bf44c58aa61312288c52d0a21143625084cc893f127c28681fc8de7129400046f185b61bbe0fe86ed85821bae28685730a41145e2b285168dd307c424dc5010936126624c800089c30ebc1bf44ad895a1382373c6c90a3d1b1600086c501ed1b9629685268a7b14f41bf46e386fe0afc29ec53d0dc3154c29246df8582051c36ec5270a5a13ba36ac37f0daa051a36dc53d06fd1b662b884d88daf053c0a244a38766128a36ac53d09db154c27644a18aca1282369c07d00e11b3636682468a3314b428c46d184ae0912251c2450a2e128c367c4a100011b3635d85168d971454364c5710a011b1e1bf853f094f12a425380008d8b13642b884988d8707f4360c50d093e127624e80008d7f14e435ec5730a191aee25186b98a760dfa35bc5650a75) (q (ReplayFast.packedGroup 6 0x15e21e1c2bf0dc6157c28f83c30f2d114e29482be804f01f4229886d004e025c056806f051220a2013c003004d114e03e800303aa21cc2294841894e2102430c56510c207b243ec2dd107d21ee2b283bf877e0e5a43cc20d059a219240cc07d0006206243bc20d03f121d61668805863200ec402481980522064015437986e20de414a4873869201421e6c31b076a1b8a1c8c391079921c61c583890fa7122c3e987f490df0b740fe44e1820212ea06ec2dd03fa037435e84e10c9521b6134838c90d70b3431e483985ba20e224fc2dd093e1f82434c2cd0c69126e24d881a894b12943f04867841621960f7857d10b9218e10586d90d92138c079875710c30f1c1cb485d85ba07ea06ec6ef03fa0c4428581d50d92094c3ab404d81ba013442e485f81ba012442ec34903a909b6136837c83ff1fbc08780fb01fa06640ff475d8eba07ba097c013025e0e5a42dc82906fa09f4126450187661402198c24f049a0d6c1a2833090b30a0c41441af876e1d1202ac1b1035e01540ef81b1035e021c0274857896e137a3f3c7e1041a1f9a42ac4db03f1213e1c0884e8dbb1b7415e4701841a1afa1cec38101fa03fc084839d0e0210e202ac055055e013a414c2631051160e07f858301f51eb608780fc8927070424941d783ae077c0ee816b022203f23cdc21d040512c612787f70f590c2e0b0830b01f9124e0e180fe8857122c23543ff821603f21c1c38707060e041b98493087e10ac21b43e582ee02c2153c051036a014a0ffc1ff096207fc1d682a707ca0ffa2b7c0f50f3613720e8c1d1092912c609a83ac837f06fc258856e8f6b142427fc4ad09e2115a1eac6d909fe03d407b84110202044c23980fb0f6a0f52429c14f08ad1ee63dc81ee87271b6436484ff01ea07bc1c9840e90a3141c372881f83e2207c15f484f891610e2426c3190489212e26f84ef08af115c07a43c984a6075418882bf0abe147c1e487969093053c15e84a90a3e1b6436480f7079207c222bc1010ed2050a0c0c18108ad0da6245882285330da414c4847841a07ba422c1ef105f081c417820290870b6c39a42e584360b94101484189be03d211fc257047d20fe41e85290a5920f601d80008fa30a1413fc24f0fa20932053c27f04c6093200ac0a7002920ee3bf880b04e620e618886ee906b07f43d4c2730e7e093a375c20b0dd514ee0f7857d03f50aee0f885030a0a1af437081fd0f520aea29bc5370a761b8a417c2d50e691db63b681ee8ffb20bc0a142d3843e080a119c1f104660afa168c2d306ee0b421e0c14f10720f040f885090a0a12b429f87fd01ed0f061e283c101ee20d420848398db6128429b853f095a10441e480f6906f0ee43004231846208d440248358a7e1372419c3b304ae14da418c44d075920be0ab843a8ab315640a148239016208a3ddc4ef0622141c3dd81d490470e0441181d4905b055c243843e9057062c18d86de9053099c1be4827829e209a3eac2dd0fa9209e0c5831b0f090c0e181824e904b18041d885f89047099c0d647bf849a1efc12748218dc614dc40fc31104a60752409c2cd0be11f5615e85210a3e1af436481f10f4e07f23dfc31104a61f5213cc3b704f106ee1d781ba8e971efc10244bf807612fa2b9c1c102d50fd601c8572866b0ebc3a5412b8256204a097c12f066900a6005802885430a841fa4477868211da37bc4090ded15b6204856c85ef0da417b40f183a603c20ccc3050331207616686eb8eca0b6c375481b842a07ba40cc17f016115660a785f0866b0a8403c855907e90cce19a83710665205e0b480fe902b07840ef81509027010408b481185da080a254c14f09520af2407c2730d990fd609783f4901b1224214480b84d2075237dc6fb048920261d986c680ef0d1403b48078402081410382d50fd1201625282be90070d6c178474184161d02400c03700011ffe0b487c8854b080c15282048ffb0f0c20847fb835e05423c8c4050f211fe620484708fef0754151824e8e23101c23d846e84f309e436644d18006134226ac3af084106ee35c85390e2103960dd818d09aa039224fc49f0a411fd624583e686b3112420c41bf86b206fc0724477834a11da3efc10b0fb600ba3ebc2a90fad05ee0bd87de8fe70c6c16047f1819a0d2406f47ef843e08021f0c27b041607e217bc1e503ce0f84153829485eb0bdc1b982f481e30db407847ed86360afa3f5c2cd0fd30af43f3c6e703dd1c4e143824c88071c4c3b184028fcb11ec23647e3851609323f0c2dd05791f7e0b980fc8fbb059407f47db82ee03f23ecc20d0ef51df612e877c8faf04cc03480848fab0b343de47d387da04d420147d184020814181c35b06051f3e12c81ec86cf0d9c07747cd842a07b23e5c24d07a2098420042b1856210023e4c12101fd1f1e1b484948f8b08340f6430b82fe0272012c30b00491f0e10581ee8f83043c07d47bf849a0804181c3030e191bee37d82c0885705e43bb845708561e4209bc1370352078a3dec7b903e11eee12981f08f731b9c15f47b785ba1bba3dac2a707ca04d420047b384160e5c0fc85110a8d1ec61eb83d1055a10023d7c09503fa132428947ad86c60df22b6c48b086d13661f483ed0ada03ea0e2c1c506c2032c076445380fa002c26c8051036a03720ccc43108a5065e182845483070c340c180b282c7) (ReplayFast.packedGroup 6 0x814152820704e60a1c124837d03da0cd41ed821d061209740818487010e10dc2cf465b8fa20c4432e83b106fe1b9416082df07021f4432d874b04fa0df4171844b0c1e10ec39bc1cd0f8d032638f824f03aa09cc14382530e6e0ebc26a81bb0d761b2408c85eb098a07b410386c70406017407f82d501911cde12782850c651c7e013862a8e271c4c317404384ba010a389c3890c69086e10d82e30405010e08a804286071c4c143820106060812368c03b06320ecc36846ed80762132373c2dd0f451ace16e86e68d5f1acc1c486ae8dcf0dfc28886e510de0b0411c86c684a3094430446d3816a023232ac3af0d0d07ee05a81fa8b330b3439a43d587aa1662325c20b10b918861c3838b0d211876372884a8aaf1a3c1c48698804f188432580270c3a009c31886090716022c31a861b0aae1b9c2a8464b8c4218bc1c386308c3b082c16e80c70c3a08f43a0461d8d822172306c61d011618322a8c2cd0aa118a601d88088c4f082c3414625891611b2013c0270c59188631085af0c49188601386210c591896013861f0c4720cc317838910d118861d982570e39187e34185d387121a222e5c36b01d917261c585e48b870b343f041f5859a1952097c2cd0ba5025e0a7884a804f04bc04b802703ea17322d6c25d0ead16ae0a7863489c316bc31a409786fe009c2e6884b029e18d41c4838b0c5e18c42e1820b04ba0ebc2f5809709c218ca2abc2cd0f8507d601984a6825f04bc1c582510aae1822097c12f071207d42d6862483eb022c0fa855790d21f520fac5ab0c2904be2ab81d50622093413980270f6e18bc09785cb0efa1882097c027011607d409785c906fe097430f45578c5e186c129808b0aae182230fc5070ead18660ab87c885c30b840ae87ae8c270ebc36346118656093a307c381089610da303c17302a1171601b86c68b87082c01b88010ea2144c1ccc2530f4a07e21c8c4a10f3a12b40ab873701e90aee07f817501f5098e16e85110dca1ea44374075827601a202bc74309d50136105885d0a1e1b8416e87a9018e0c441c881d4804f013401381d50622098c02b8075006e000429481d5062221a415f40758af2170c16683870f72082c03a4263871201341268273004e0aec01b849d0d7a098c0fc42bb809a09340ea82730712015c03a820b03f214441c5837f025e0946045861a825f18441d8812e80af0134126827310720752026c04d10da009c15d826904a6170c01b80010a1207c41668037000214a4289826900ae07cc363883505aa0b6c32a865f075e0ec432c86610732122c12888228b8715e42d5808b0b5b16bc31045ab8b5e18422bcc6150116189215dc25305ba21a415d455784161de442e404d809a082c2bc4263841618ba0fdc08f011907de2898529106903763d481f6809b009c026826304d2094c0f687510a06141c01b86bd06fe21740fd81f905b609cc06e83b10c4207d6045861081bb093c06e812f8c0e0cac30c40dd811618a443886268193055c04a404d8712013401340c785ba1bb442e404d84a601341058269019209cc06380dd0c9903261278311018e1edc13d864c818f192c32683af0942200403ac60f0116187a026c1ed0ea2140c01b86bd10ba07e413d80298c26022c3114027809a17ac013838900ea031c12780c9040e00a40fa40c9862209a412981ed0a06141428386bd0dc20dfc42e82c105aa0b6c064812f064a151614b869681930c4412981ed0a0a1b8416082d507620ebc09783250d45025e0f685030a5e0efc38f402980fa1b4c014806f0192073c1b0809701d9031e1c4825304e6031c298c77b03eb083410585aa818f0e2403a827304a6031c3bd412f84d20e0409788290cce14c434d412f87020ebc33485570d41031e144827304d2081c10588290f56193406e860e80eb098c134803d051601d40fa825303da140c28286e10a1212b429784b50d92093c18883d908420b0416d8545018e16b4081812e8b5b0e2432540c7818e15e61c4862e8a8b16b41d885c110e216fa0fac20d04160e242d54027809a09a412985eb004e21b42bc87f5049e1efc188878103ea07b4283837f0cb20ebc32a41f5841a07d42e185c50a8a1aea3fac26904a609cc3c0c7d90b7616c42d7c2cd078115e6134825305161efc2bc820d03da140c28386bd03f60b5416d837f0caa0ec41ccc65f0cc21fd41cc856c8af30a2c3df85b08aaf20a4298c44b0a610e46129877a80eb0a2c09086d280d303ec07f8175022101361c8838b0bd60e242bc804d00ea16b2026c24d04e60a2c026820d03f2142c35e86d90d921bd40f683af078a1594326404d8b56082c126828b009a16bc0348557066915e603e804c872317ac013839080eb0934139804d0c9601d410881030f0114c60b4843a87230754188839110d21ee21c8c1d506220934139828b0722083410585ab070e16b21c8c3910cb20ebc1bf851110ee16c21c8c14f059a0f0a154c2cd109106d61bf86b90842141c29886d9072207b209cc5210dbe130c05cc0b90129031e081887a810f000c0ea824d009a0aa4043813903be031c42f405382d203f2026c0030af2014c02881b5009921ce0c583b108451e5e0878768804f000c01385eb00fa15e443680c9049e0a244148223021e00aa064c249019201ba2bcc00303aa031c02840278bd6009c046455f89e2))) (q (ReplayFast.packedGroup 6 0x1494012c4cd09da0242001c027000e0e142048025011e039404680870436000c0cc87d1025e15120ccc027000e0e14202840903320b342a580010aba18e41da83b90c85066633083b90c89000e043821b004e001c1c28405004a023c0468283000604bc07281f51041000e1168027000e0e14202827d000613840cc4003804e001c1c28405045a09f4047841d000616a4322839505a5000e0138007070a1014001441d81ca19040fa85368507021c10d8025011e02340138007070a1014007841d0d8e0a0c097c12f04020814127824d05d21c32141c30301ca07d42f6880700620a0c38985ce89c300e42f5441d8c5a08b418b8027000e0e1420288690dc509f629180010c8a0b342a54087810e08b41da83b9097e18b2116c027000e10741c2412f84fa0a0c1be826506420752043c025010e17540138007070a102420285d1011e023436386d301ca1974116837f0a0e04bc18b803909c217c2116c37f0a0e000c097c645059a2112001c37f062e00d411684e1025e000c2d845d58fa2009c0038385080a15743634523862e000429145d18cc215e60a78390810f009c0038385080a1024072800f0af217441da83b90c5a0c0c3e880870c9a1964166849a8ba3039432b86510cc2085416681ef0936141437082bf062208f43248303101617cc01885d48af3009c0038385080a15e2043c6530bde00c42e88269010d1b4e43488208cbb19040fa8653045a1d2a2bcc62f06fe141c434881a8abb18b44348039100e0a442f541998b52087c169810f075603f422481988a47149428d855c80070a3c29180db000500a62d58578804b0094014461d90021802306c2cd104d15e630e82be8a2f0b54407820480531b4c2308027000e0e1420285170cde15e416688210fa20ed401445178cde18342bc83b9062e138616686e288c3009c0038706804b022c012434b876a19ba121c3b30a12146c12142cf8892014420c834b059d015602a815087d700dc071872f0de5095e1ea863481cb03943bc8027000e095c135838509c20f56203863884af03940dd8779004e001c1c2862d04ae101c3e8876d0cb1095e05a83eb050a197418d887281cb1de4072825105be0aa431a40e5804e001c1c28779080e09440ae82df01ca0ebc36d8567101a18e2072c027000e0e1420380e50ef2094416f815d04ae19741d8875506fe1b6c372856706270b04230842884af1f4431640e58ef2094416f83b304ae145c189837f07aa00e425084f1099205743b3879d012a053407247798c6e009c0038385080a13823b6c2cd0ed9145e18b825784ae0ecc28b476d829e0aa427f82d50a121db239bc31b0316145601b80e30a2a1bca397c4c5012909ae18d826a8e2720a404346ed8db6159c4064443859a110a35dc44908711866202805089ab0a141f544bf8fa218ca21dc3b10d451076204863880a3112420e4003851e000c291805087d70cc4102409b813603f2121c2570076090a1c6c43b086e1cdc102436b88d6071c24b42ed852204841f541638c32051a077c03b0d8d009601288170146058c1b580ee854b0ecc346427f88e609b60a4841e84d7062c397409788821062013c027012e18aa11cc679070e19da051c163004a01ac40b4097812e0944051803b0472028c37681bb8766095c25f40a381460b3431681bb10021662051c6bb014618c20f5c16107fd028e051862c837714a428482bf03d60af2051c5af0fa218cc38983af077a0e3c051838d054a040407d8119037609cc13f4239859a08e212ec18b084506d612e8115036900960b482ed004a2042051c3af09a9009607e8025014508660ff838c81b709ac136405180fa2064028821901b51dbe25684f110a518861db84a08aaf18842ab475d876e1a7a3abc03b0d111c7e3ab86848cab0ecc32a43d584ae0f52376c6310d770e2c31a428f85d20a3c10243d58a0e1464121c24303d908ce195880a82a70b340a786ba81930d1c197409781920e2c38f815310d218d404b822d8a0e1b9411940db81b60df20a9c6ed01921c7c00084990dd2094c294838b05a2009c2a582bf045a18f41c58153070e053c1ea4757876e1a5a064c0c90c611d4e174828d04091d2e1db837e8e870cac0ea471f8c5a1bb40648631071618ee2d5863a8ddb0324318838b10d115061da85408d770e4c24c465b876618b22ccc3030bd507ae16a831104060754103825303d515ee32d8325063e216a27bc73f03a90e5616a8598847300042a541ff83fe0b4a064c0c90766095c38f84f70af617ac3118257077a0e3c1c683b3004618cc1f883950d72145c080853904721dbc07d40238522048425d802300eb01d4038462384ae0ecc24240238522048425d8071004608022bdc623019102460618091028d145626780c2897f1bb425f8515040e1d4a27bc0390909110e16f815d09ee110a26ac4d50e6a1b242bd465b849e21640ea452385c61e6a1e5c0e30a460afa064c3cb019118ee428884a8a9714a4284875c87970b3401382a905aa025c283885103de081c101863a872b0ebc19a882f054b0b0c26a854b09c61b641f88335072a03d40f4844102920a941e5459f83161a02152c4730835087633e83890ced0326389862d011e02341de838f071a1c7c064832b06420c9c18883810cb60ebc1f884d50d761ae436486e10a720b0416a82df0406) (q (ReplayFast.packedGroup 6 0x6da028c08f03ca014405e816309e608120dbc7ef05a6087c087836307560c141794163817a014404781550606058c2ff40bd811e014405e8051036e086635288750d150816354841d0d1506de028808f060617fa0b1c7370cc502f6400854b059a197a047c08f017a0b7c41f8674817b023c16f815d105602f4340815583ce13ca05ec08f072a19f2047c0510cfd021e26185210581014605e80870812023c22483890076014205ec0870812023c05e81e50e0a201441e82cd04861a6205ec08f10d62012043c08f010e079420e8875016f16043304051900a0b0c0288149094e02dc41f4087811e0c6401d822b10ea021c2a2880505861a041c4818b073102de16a84ef0ff9021e356818b010d023e0aa808f016e08b42e984090f4102de0aa8675011f0e3c047816307120e1c181821b073a055c1818219017a152c1668303016d02f627888010ab102de2bd85570bfa179402185bc811f079c279838f02c60e1c131821d011e02dc0a782390bea00dc1e486e8816f053c2048167040a02dc1288238816f061405a8311017a02dc12781d508de0a241a6870301da1d640db859684a3053c1e14205829e1e143dd86d682c7079c383415582c6055434680b509aa1a020b1c15502c60e24143838904ba0a141008205073e0b541284263859a08720b1c15504c60a1c20287a103160c6c0b182c30a8a0e620b1c18b0fda0c4c294860309e2058a143c3cb03161fb4189852909e2051c0ab87c90bed098e13181e709ad098e12e82850f4208041028435086603f41d283e684bb21ac0c587ed062614a4278814702ae1f24306860482ab0554351815504ba0e1c1c482630d6a16bc3584263870e0e2405a82d1052e098c2e2860084c70a1c198826285a31ab42d786aa82ab09741c7815505a2183435742d1871219ec18182d1059a1a7a168c3130bf5055612e8389071e02d41ac833302aa0b44166861e85a3062c18d82d10b350f2e166864486b30e241e5830303160c6c1ac83cc879721ac1e6425d84ba1a8c12e868703ce135c306869e8627062c18d80370795097631c825d059a0b0c18d818b076a0c4c3228399880a01442bb814908e605142af846486270b3418982d50732098c1c6818b063614542fe400983ce00221ccc1e709ae21aa1acc51510250c4e1da827f863614f212ec3cd04ba1a3416a868104c618742a54263850e081212ec3cd0d1a0f3439a82bd0a52148c181861c84a31da4415423b880a0d62104c47b07ad06761fb83a6817f14441cc405f817e017c12840bf8aba067416d80bf107e18b205fc27f004e001c05f87150c6902fe2ae819d05b602fc154863083f718cc1d78630837f094c27b40bf84fe009c12e88690aba067416d80270846150c25682530c6a053c25480f708e602fa0dec1db0325067613f8027000e1c1c31b41718a521424166881e817f044c1eb405f8aba118411b845d05ba09fc0b8864702ba017c1668645037e101c325850f09da1b842b380be80bf11740fd855d08c208dc0b8864705ba127c43287e1094a219c10485210a52130c2b184f10baa017a0b8c45d0aba0b740fd827f08b21f540268263059a0b142778569047605743b38429084e050c0de8171088e0674189423b800e193c279865e846f0b7411b823b047a1eda11bc6c3046e14920dfc0070c7e13cc322405f82ba10a42138143012a05c402f81bf088d11862ae82dd03f609fc22c86b30e6a1b6c1bf82c9058a1b8428882c110de21741a9829b063b0c7429584aa88bf11b42b1874c817f15243b340bb8cea18a433c405785ba057412b8139017e02ec02b876682730b7409c82c088bb118413f43138ad6063213fc27f0c71059e0b3811f01fd09fe13f825108ba157416e845f0c6218dc0ae83b106fe1bd436a86e50ac60c4a22fc027000e0e14202845e88bb157413f825105ba118c22e82510b9e1742231c0070f22117e2ae82dd08c60ee42d4445d8c6e057422e82dd004e1d042a6837f088218bc28883f708bd17562e1876f0a51174616e86b306fe1444372886f058209cc188824f0c86191c0ae836a88bf0e9c103885c88bb117429085290ac613c4214845f028d16a631a85a90c59173e1da86328b530b343ea446390d21cd222ec2df0582118c22e8727028d09fe13f863888471424294881e84ff157418d8027000e183413f83b50c6a135c31b863305b60b04415852902ae20042d4427f8636062c211860d004e18d431b840504fe1b8a2bbc4050892105a13fc2c30db612842bb84ff04fe11922d4c7c90bd51576001862a8a8b1a041dc86748a471a041da867a8a2f0b7418b82750ddd138613a86b6899b11ec1e7438d880a11241c644c583a6125a20ec3b9025d106e18c83b70dc50e5616f82cd0dba1d1a12bc2df02ba1bcc29284c509da025405e876681cb120c20d400384ae000c013822d01ca18cc31b863502ba0b7c12e863906d70ed437640e5845a039401386350c6209ac12e87d10c7218b42f582cf877200e4291426b80460fdc176425d800e1c5212bc25d04a2000c01380070c6e12fc1c2822d04d6095a141c3b7025d0976001863704a2009c0038385050618b431c831907720972141c40704fb18d4116c2cd0ede152a0fac47b06d61c420ccc47b083d04be1bf86e50a5a0c6401d851681231014167408d8e661a72043c6cf0de6) (ReplayFast.packedGroup 6 0x5f423d840700f6072c04f846c805b101c1c5847b082e061c1e882ad008207940248007033205f402a802d00f611b40e6809f885e05aa03dc1a70382032414180fa80ab0ab423d8407014a027c186805508da01940d38139068a0fec1fc81bd06f901560be81cd085e09743bb810907ee125a024c305007e01942168228807f0d14060402d8332101c1c5847b082e05f40c383d10082012401f802c809307940f382ad08f6101c02a804908da01ec1ae8315052a0fe40c8407b80e601bc099824480930ab40f3834504de001c17b835f08d201bc197804901990156032871105ee069c0e3807300de04cc0f1403f83ca0bd41828803085a0192016c187071611ec1e882ad080e105c03d802d007e0fdc227850d03e900b60c3838b08f60f441568407033200b409e840102f603fc1f1846c805b101c1c5847b082e061c1e882ad0082079406d8005005a015206dc309044900b6015802d010a0c3406d4055808200140f38187071611ec1e882ad080e105c0cc817d03c20d1402a826e83c30e2c23d8407082e0c4c0cc407b830e0e2c23d83d1055a101c20b819902fa01ec1b981e1087e115203dc38b08f60f442038417033205f41fd807b00ca1c44248821683c30dcc0f04315868a0d7438541bd865206f203dc35f00f611b2189c17d00ca1c440e381a7102a078a0dec1bd0801042623d840702120ca41af846d05e7069c37f410987160dcc0328711091a04e43bb83fb02120ea2082c00b0e1d02fe105871d017e0dfa03ec07d02090a361c5828c843b0b3430a418f831e11b20f0c48d091e11540f0840081ab087406a42e786ea0dec17842d9806a1b1a0ccc407071606620c1c18301410196203806482f7069c249813102f6078a06fc1ab01bd026e04d820285a3047c3ee42c984161d92059c09d05ce02ca162c0e105aa029215ac1e303221d3a158c3b506fd04e60d3813885531c6c3958766854b084442a8564853b215c009428d87a60f5c2418282839f1f740b281cf01390a1e2b8857d0f890a16288850703f21e9c0f640ed83a603b2141c13d02ea078a0d2c48b07d103561a081a501a909e601d80330bb904de0e0813684db0d5c14d84ae84c704f41d282b084bb0e8438440ed86da03b212dc4d10e41095e33c81150bb5094633b867907e219ea122c1a70386078a121c3f707cd08ee2aa87648473053c338421d89a611da085c0e7013d041e083810b03c5086618082ee811b1ccc152808c814f029c18f837c842f069c0f1420987720c5c37d420581ce153c0bbc09f02ee02ca0e4c3b70d9906ee32a871e836f1554437419d875e0dfa0c3c38b041105ce16e852482c700d41d9825a82bf0b34380415b8d8207e20acc20d0ea1054e204842a828b057c222413181fa04c407f4141820e047407d4085856a021209cc1730e2d049623d871108da0d7c1a1832e810f021c04a410580da172c0384085827e0212064c1c9026a078a063c387033903061ad837c817b00d412c82448177069c303407b834e0542030c5010a69015e10b8763074d01361c4823a807f0e242bb40258622034a007c00f004a015c10580c7063218b2012c00f009a015a007c03f00c218b401d81bb004a003c03d80b704ae1a6a03dc2570431003e012862d083a003c10280bb05be057401183eb0c01009631681bb004a06140f2800f0182041405e85f910020a0c294807b0d2d02f620480b5050602f424587530ff2032423641058c5a06ec0078023050602f434b40c1837610740f2869d0f2221d435340bd83ca1e44116869e81770a0c35140b9827a100a05bc40707161e82049c22d0d1101ee3838409016a122c238846d06220d1c160832f05aa0dd414683830fa5018e0d4819280c300fc007806300c200940c2818b0cee19fc34082df02ba110c29680bb0cfa148423d840708bd018e031803710021cdc294851b00c20c6401285510da20614340867d0cf209e4204847b0c4a19ea032c47b08d5018e03085f5004a062c3408409001e19dc0c2803b007e054c33e80630cf602ec310841b071611ec25684f1058609b422b40638812048424587e509b1018601f8674804b0c6401d883f0d9e0094379403f807e18ac2cc803704ae18da020c38b0e2900fe31581e700ae166401b8041007e1e4401b86310c2612fa01fc03709321b6436786f9058a0b24071806302ae03fc07e81190202019403080f301ea0a740a681410a2a030418a803f01ad018e01b86f309da16ac0a14057801e18ba020c49d0986126436c86cf0df22004284852901c6126c3748253057e0af40f7831105b20a7c125827300ca018c08c812501f603fc080815701e603d40498041029601ea028c21f0755003e007805100ae18da007c05110fa18b402882dd001e0e241c380b70c6a21e415485ba816f0e2402887ad02ae18d416686e7094a094c05e400f83ce01441c78707001e160405b8879017102de2de820d0d4e0c6c063400f83ce1c1c02882dd071e003c3d68157105602dc05cc2dd059a170c2528529029e132425684f101ea03dc05c8145025205640ad8187020902e605c8146817b07541888138811f06dc1c480bc80a3023c0f2805105be05744158163043a20fc279868c843b0b7c0ae882b07d60554181860082c7014404781630606095c116875682c70b7c0ae83eb045a17f205ec1ff070e)))) (q (q (ReplayFast.packedGroup 6 0x39c0b480c5061602ca02ac05500f1048e1a4832c819702b4017402582660092050c169102e014c0988265014100963db802505c103061ad832d06ee0bba02bc20d00ad0116073852704b606ac0228195038601b2052c7ad02f21f0408787df07560eb404183870ee90276073809d014a02b400b819b05dd02ee0b4881700a602ec098801d039e039c09140bb82d2014c00e809c802b05a400a8052808f079c3908575008e0932030c1350342093202bc28506fd009e02b83910dea10840a684b50a5e1b64364862f00c21d840484023804e0ee431c8023042609f2013c023025e0dfc30d80db01760dfc372822b004e18e431b825f0c7217ac304878705ca0b5404540bb83d20e4203cc527060d018610a806102060edc3a586210dea12dc28380db095a14bc3e687cf0aca03041cb825503460fcc08b84e7098201e4009402380ae02ec10b863704fa18bc2f582150046018431986310e96188406b838b0a0e1b9425686390f9a15940ff820304a6044c13183d28177015c01c84a70486137c277854708ae053424c84b30002142436383b9076e0ecc04886910d1e02dc34a4091820608542b287cd00260e5c06584e50541015e11580270b4d01561968349019900b610d810d080a0e3422480910872015c0a881b1017600b4027834301a100d61358054804f009c01a40bd8e46173201ac03507721e841ea827c806b0794001872302fe00d418280bd0b9905fe0f280030e4605fc01ac03504ed05fe116817e817b0c5c12c80bd0eb608220bfc241061a188c12085e080a30b4c3d6843100a1009e18f8027020a05fc184827682ff05fc01a831c863f0ee418f854b0dfa035c31c431f89fe16ac1c586fc863b09040bf4313806a179a186c0b70bc90c2601a8622855f0abc138405181e20142183c16b01d2034a182c68d048217a205ec2590aa602f217fc0310bb10bee32d864085f30ed43634177826205dc07e42f7876e0ee4351404987160122040c08100d90bc60028688857b0b6c29e429f84ea0c6401d86cc846f08dc3594277820a17320f7c0050bf107a610985aa8307141c37281f103de0af40c182be804b0384012418386a20ce417d829f063905d613b8039042e00040c183f50a3607a40ba42ed863200ec0e4c27503910b160ab82c485d3081c00940a7880e029a0e3c20d038d0b8e0f681f1040e0b0c18742df85ba1eba159c031000101ee0f387070dee213c182807b03aa099c258415b8f4e056a156c37f05531b9428882db10690a6e10682848523088c418400b8016017c0044033806600dc2e341b5875e06d213fc215066909be16d874484cb049408842618b560e4212fc2df0f0d097608e8748848b0b6c0d74243829e02e6253884a80ab015417680b90975090612c8484847f0e6c0d2423d80721b1a063c273040e031a028c10f00a108d613a81b684630b6c292420384060b543c34229841a0182112c2cd042f14dc11886e9047a1ef2109c1e509e508161618004814302741b380a0802b0284080801483ff03ec07e811902ae15042ad836a83eb0b6c2b841e1841a20720edc04f02a2019a0ecc5550ae1074e0f38580839b05a43d640c7818e090c2208424838f0a140ce41c5834e06520e0c1950fe2034a0bbc11103b21dca09ac281026902260bb80a4803304ec1578047003202220dec59f0ce500b6174802c83670cdc18e41ad8642093a05cc3a501710686132826106f9066e1b1806e8333030426d873a82ff05fc2e485e0830700e413b815a82ff17841c385df029e05fc39e84e9059a0e4a0bfc739059a17841c385df02fe084c0a780f509ba13b436b853f09be141c0f8840f08220684206845b067e11e42bf851d04be08d4253417f829e03d426f85070f3d05f616d827e81c70b6c0fb409581c60b7404a416f841a1e7a0a2c40f037205bc0a2417b84ee08340ad4175857209020aec00b001100fe18282af007d04fe0f282f081530bfc054413d8042027200dc01b0566022209cc381035904de3fb81d504ca0df209ac28906f904ce0c282a8824b05fc3ed410b81fe0aec03481db02d5042616f815d012903c61c3838903fd03b6191837c81b700e425340d78586001443440d58832107c183877681970f1c09540c582d20292060c10301e9029e092800481230e24048408b8116081204fc3b3047d01ee19280a680ef022c085406787121862032c175026d01561488200809f11242028389082e06cc30c4049870a104c1e7402d85c60df2015c14f0c79001e237835f08d9001623d838b080e105c0cc817d0ff6101c1c5847b082e06640be83bd081611640c383d1055a01040f381e5009200b402a82f706da074c002846f00ee09bc1be832f007a0be4184844b016a03141b283f903c6066c00380d50b1e164c2c88595067a0d5414d80d6800f16242c6858b0b0a161c19d847506aa0a6c1b74005805a061c02081e700aa074c1b6838b08f60f440278407082e0ab40f28049000e00140cc817d034e078c1fd83f9027a04fc06d84c5005610bc0c1405588f6101c2368065068a0d84065832e809f00b423d8407009e11b40e28064809f00b4020838b08f60f442038417033205f417b80ed01e2013c0c881350ebd013e0cc802d080e0e2c23d841701e2061c1e882ad0082079c03b826f000a03b423780c500aa013c03380fe80ab) (q (ReplayFast.packedGroup 6 0x35c014404f8c62169c0e386328093005c006804903f6079c02080d70c75012e106815b02b101260f3804900820982024c42104c21b2431885cd02aa16b431740478616064201fc0e70d95003602f800c805b0b6c13a8313048d00ae40b805306160474088402182ce0974086804f03c500360068035004200ac30d862d05ee04ba015c00d006a00ac0b3828f092a008431682f7004e09f41c4802c8057008400680230c590086181800c8033040c13f400d8c56006400680210c3600ac3e487ff02ae182416e882b10fa1a32015c02b063618b401d81c90c6500ae34682ed0d45008600c800d0c3618b40108636804b008414f86a080430c6401d82308033003401080190c1208dc31640198ffe0062010c025001a0084015862c804304843e08020805718cc31c84e10c6d0096006802502421f240ab802b0ffe182416e862d0c720c5c04386df01c2061403980d3019a0a4c091402b807e009600680250032182431680490c710096006802b008e18b401280498a2e18ca012c6a30d5209d401240478cca19b433784e10cd100fe09082bb0f920034015803e8033059c073807902d2014c00c80c5020e04f4175806f052a0de4151832d054e037a022c11d010100ae073800d0112022c29380df019e03640a8402182420aec25d87c900560504010803f834205ac2b9829303960152010c0e7026601b4060802100ed00ae25d812100d2042c09d8730803f079c3c8400d8012005c00f800d0c6618e41da86db0c361b8418d87ed0fe60b5443484050db613b40c58147105a119a00fc00d003e002400b867b0012005c29186810ce619fc244831b037a119a00fc009002e18cc31b80f9001a186c0be8638803b10ec34b401b8c6204542e6400d8012005c0068632803302ec03c40178516048400c87e2801b18ac0f3800d0e46007400b807900361dfc405879104e60c44065817e8037079c0068723003a03e436d86e1044e005c0b3807907b2006c1398075023a0ff41278311064e0c8437182c1092a0b5416e821d080a10dc225882906fa01fc15b401d83ce0034391801700f200743bf880b03a609cc18887b7043a02ca00ec1e7001a1c8c00b8079021a0a5c36d86e1003609cc12783110dc60b0416182dd03b6087200dc6f50d7a06dc43b85b4802f003400b801b003e0c440b2801c803f079c391800903ae042c08f819501a2034c025806b0495006e00b82f5001a006c315401d87b2148c33f87990c15006e00d877f101609cc0c0401b83ce1c8c14b80ad0622006c13986f50d7a06dc30b81f50b49006e3b5829703ce1c8c004824b04a6012c06880cf032a03ac0ee8829015e1084364857905c607b4227820d0b61005e00681e70e460024022831100361dfc139862b01f2005a00dc1e700120114391804704e618ac1888297002f1b6c37086f50d7a0b0416d88770b6500360f3803f001a006c0d18017003a1e4401583d90a460e4200ec3d90a46095c37a84a1097a12b4079810101fa03ec08c801d04e609441ee401d849a05841bd80830556039200bc01700360bd4006803f03460f642918061013a0c4437182c310d60274190813504920a0400481e7028201c4200801f003a0124187406187b2148c21086c9094212b417a824f049a018418882530dc621ac1ec81410342047c05881e3024a114417140b187160774241816b0f961e3407e4017807e068c00d83d90a46095c25084ad01e6040400b807181fa03ec08f806b02d607740e04017849a05841bd8083055600bc1f283ff016100361ec8009002e04dc00640178012039c0bc81a30282005a01fc3d903ce006c0d1813700e200fc0cd879104e6032c0bf831102f20754070806b04a603fc07d815702020b7c10e85ab0e49066e139809d03030c443db834b015900fe038801b03ce093c126831104a606043c8803f057e0b0416e821c8303093c1888165815a03e61da863880e30f6400d81a3026e079c14b807104e60a2414080f902ce12540b2813504e2075418881b70dc60dfc10e86e509ae0b0416a860e82cb0c840bc81d500d60d3c07f80d102ae061436a40f985020a5c07c827103aa0c4405640f986420272038c3d9049e09340b08311064e0dec1738083055601c40e881650fbe02c401780f9087e10f4202818082cb0a5c056c37f0dca02b209bc165070e065c0308289026a0c8409b4061835a093c1938060832f1f0408f87ad021e088c05283ab089a05aa0b2c10f0f5a03a43e0811f0eea0584035817903820c840ee8135052205aa0b0c1ad0f2903a61bd8221010603961f2802e81670afc372834b06fd02b63c7819a80eb01d407d409d82f203a4035858280370f6400480e702f20c441938321034602ec04e816102ca07040ef80170036018405680b300ee0b5410c819701ca0b04065c51f0dc21b6c1da88690b561a541c986a6807f147c364886903e1006e1908311052e06ac09a837f015a1b943c98076802f0c843e0810f019615d412681ab0036005c1c38077007e0eaa065c1350fae088c06541ab8aea0abc12641a3801a00220d0c6cb00e5021e16e808683370dfc37282c105ba185a00cc071003203ea0bfc2bf0f6e08720bcc0d3019e06ac0a8c493032904ce0698719019d022e060832d06e6022a06fc0e70a4e037c06740b38e520714066408986e20ddc177808880f3) (ReplayFast.packedGroup 6 0x67c0c4816d09fa14cc1e081168033006400ac20d029e057c0b782cd10f207843f581030a12141416b84f10a7e1b5c0a2873c8023000c00780110b7a083402f80210d321dfc4058273062221a43788847002a1a92010c00300be083435383b1055a1a9400a8869108d005628185050d7a12d437080dd05aa0b7400a866a802316f42f280310095003e0068003001e0cac3fb87430c2207cc2d780210466099c2dd801103c21a6a010c74304a6053c00c815900621b9c0af81e10202179c02985d68033167415981708023079c3838369053204e2007c00d00061d0c129861104e61f642de400d8bd6003400180110c3600dc37984cf0f1213bc4008529004205d4346800f00be006433240218c3620042898175080e186c2db802303ea003c02f86870d16199424581690d76028200ec68902f616f2006c00d0c35004630d8003002200dc37984cf0f1213bc40085290a26079c006801d0716135c010804100be07d400c86a8804709ec43b40219002144c00781f50cd9007601b86f3099e1e2440085290a26007427780370c62017c0fa8043033a006431b85cd0c7218cc0b4807a803b003c304401180061e2427784df100214a428980370de6133c007805f0b6a00642e088530b7a05542dc80a1059216fa006c0370b5602e2001c62b0bd6003400180110c5a008c01c8225094e000426f84ef0a96115c161814900ce0b3c353401983160c6c3f98019028d0046001800d045a004400e862c8023079434686a70046009c3c8808c8007000c008805105a603c408787ad043e023c04d8099005e0ea40ae80848023000c3e8800d0c66004431c4019858a030a008c27d0b4e00440e9863680230ed424482b103fe1ae43638391096e131c080853902960534008827300b60ba4100401187be0f6c02e80590236049c08480110026132c05440038fa200343198019000605742e68639076a00c436340198fa218cc3e8801902ae18e431783b50dea0dfc25083910daa12d42978507095a052c0a681890b4e085408180210f9a15940098397025604b40554021820608541bf84a10842141c25684e310c100761dc8026803305dc07f400d80be006431585eb0c5a09f400680b70c61006631587d10c6609f405b82130c6200a431785cd020a00642d3400d876608f2004c6a9076a1a82003c297003900160068007000a02dc01a830303ca00842048705012608b43ae8026800f00140048021000a028c0068303006a06ec013827d0c12001c007861a80430014011800500130c0c316400580be0012003c16704ba043401081e308fe00fa002c62b000a009400680d7042d001600680250012001409087c909760aec0ab8101000e186c015840902ce1ffc0d2848b07ee0fe414183ed0222120403e815308da09e4188831500ca05cc14682390add00ae00684bb0f92055c1ec83bd08b200ac344868b029e1cf416d879d09d611f41dd86bd0ac60b2c16381fd0eca09b4214402b880e029c1c5847b00ca0bcc1e883f701a9001e00284bb0f9204840068025000e10240b381a509160a0c240818e800f0014004802c800b0094004800d0076059c02280050c36003c332816900a604c408080070d12053c0af86bf0b6e082c0e68682800f029c23d8193008e0122002c045000a00ac0038626808b0b0c16682f080571fa443282d5008a1992002c5b7041a0014344814f0f6a1e7a002c5b7000a11ec161803f0fce00ac3324049814e0e2c03187b0808f120405381a70099001e0a0816708120e1c086810f0f5a07340c881e3032e1204074846f000e03b2022c0e7018900fe161825d021a01340c88149082a13fc188845280770094004800d0d160b6c01d80450b6e011c02285b705b6029c1c580050586150c3f486eb04a6081c01f868280770b6c05a80450b6e00ec023c689029e0b3423e86eb02ae1eb4341403b808a16dc16d8459080e0e2c002847b0586060c37584ef0ad200ec341404585b608340f0853b040a1a2201fc187099a02943e087ad0352032201dc7970286109c0a48096804b0024006802502421f2425d8157020200ec3ff81a5091613641f6804907460a4c2b6813f060200842d5856e807700fc30d804500760c6407783b304621a6a022c4bb02021f240ab8121008a1f0426c84870d0a1a2c34182db10c61584214404589760404342868b0b6e0b6c0fa8045050e142c1e28782807f00fc01684bb0f92048415d806d027604cc18886fd057a18da016c03f02420aec3e484bb00da04ec099831100e609cc3788646804b00240068025005a186c3168319007607242518696805b06ec316837f0dca00b4030837f0a3208d413a8667013e06bc15c8832805b05a407380c502620b5439f8046804b00240dd802d0c36009431640458b6e1a2c16d81d8805b00240dd800d009e18b4016804500aa0186359866880ab08d4122866c808b050407381eb05a20ad2016c37f0dca146411b802d05b2178a016c275005a018418880e7008a011a027c0b5001206ec006845900aa013a023c0e7008e149a030c66702c6175a016c02d05810156319826f0c6d013e0dd85b70d160b6c15e884306fe08ec28882fd041e07f41a981b28057039c015403f824200fa024c23f0e0d00a63188633036a18ba00bc2db09f100263158009002e0034024815d03ce013c40580410622))) (q (q (ReplayFast.packedGroup 4 0x9cc12987d8800f000c0ba8011000e18b2004c2db0ee2031c3b24007801e000c003800903ce005400e85810c5e0dfc28884b7002500761568636802b079c15685bf0b0202fc2dc40098006003c3638007803a00c40f38007001200542c0802100461dfc405827306221bc431b4023804618e2010c5e705b608340fa80198a16143c36486e1037e07b200ac3d903ce00543c8829b0a8e008200ac0310032009435486930762040c00a869b02260e2c3bf826907a609cc1f787b2804b0aa416d8547107600860108023876218c2010c69d0d2a040c10883bf002900662f485df0bce0ec410882a901c60b6c3b284df0a8e12e40cc850b029a1b24048400983ce170400c859d07620b6c41d85ba800f079c003838b09ae00843bf880b04e60c443788008804317a41da85e2803b00040f380e3009600662e085bf07621e442dd4011802218b2009c1030422004c02d81f88023003c00180110019005615285650206084402d829c80230554308874304e6094c298400f80060044001800f001a02d400a803901b613bc00c814f047a1b5c39e86c510820ee40dc8129033e05b40c684f509f5006601c801c802b1a2400a85b6801f000c00780118b4600542fe400f8022003c0018019007a0b3400a85c102e2053c25684f101ee03d436b873d0252) (ReplayFast.packedGroup 3 0x2e417c85ab0c720554317400d8006003400780390c59003e363817505f500360038003001e0032008c6370c6a1604317400f83ce003c018805f0179003e0f3800101c607dc16e86090e5a003c08080530c6d00360018007001a129c27784df10a6127426180010a5215a402f815d001e040407e81570c3602540a38609030a062c02986350c7218dc2038016801b002c006400f894e006c3c5400d80660bfa003c00d000e003c00180110b4220dc1bf85070a221b1c1068877045e07b2008c5a3042e0b0c11481ee801b001c007800d000600442d185f7041a015c412801f0bfe0b6c00c87648023168c2fb86110e86)) (q (ReplayFast.packedGroup 1 0x13bc2b4851310a6004c00880090c5d004e26f84ef10a6000428981e70c6a0b243c88636801f001c007800b8062002c2e6400f800618cc000851307c2) (ReplayFast.packedGroup 0 0x142f58001000605d43164001800e003c00680030016079c253800109be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14167 : (runProg 6 (evenMask 217) (s14167,get4 s14167 0) p14167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h50 h51 h57 h67 h69 h74 h82 h83 h85 h89 h98 h105 h115 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6185 u10 10) u21 21) u74 74) u85 85)
  have u80 := (R (R (R (R Z6186 u10 10) u21 21) u74 74) u85 85)
  have u64 := (R (R (R (R Z6187 u10 10) u21 21) u74 74) u85 85)
  have u128 := (R (R (R (R Z6188 u10 10) u21 21) u74 74) u85 85)
  have u18 := (R (R (R (R (R Z7203 u10 10) u21 21) u74 74) u82 82) u85 85)
  have u25 := (R (R (R (R (R Z7227 u10 10) u21 21) u74 74) u85 85) u89 89)
  have u34 := (R (R (R (R (R Z7228 u10 10) u21 21) u74 74) u85 85) u98 98)
  have u41 := (R (R (R (R (R Z7231 u10 10) u21 21) u74 74) u85 85) u105 105)
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s14167 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R Z1814 u67 67) u115 115),(R Z2891 u128 128),(R (R Z7117 u21 21) u85 85)⟩,⟨Z385,Z2007,Z3193,(R (R Z7659 u21 21) u85 85)⟩,⟨Z989,(R u112 Z2269 112),Z3632,Z989⟩,⟨(R u96 Z1457 96),(R u113 Z2508 113),Z3878,(R u96 Z1457 96)⟩⟩,⟨⟨Z184,Z1863,Z2998,(R (R Z7197 u10 10) u74 74)⟩,⟨(R Z562 u67 67),(R u48 Z2050 48),Z3321,(R (R Z7683 u21 21) u85 85)⟩,⟨(R u83 Z1193 83),Z2330,Z3699,(R u83 Z1193 83)⟩,⟨(R u32 Z1523 32),Z2671,(R (R Z6731 u10 10) u74 74),(R u32 Z1523 32)⟩⟩,⟨⟨Z263,(R Z1893 u33 33),Z3052,(R (R Z7267 u10 10) u74 74)⟩,⟨(R Z639 u9 9),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z3397,(R Z639 u9 9)⟩,⟨(R u25 Z1255 25),(R u48 Z2364 48),Z3774,(R u25 Z1255 25)⟩,⟨(R u96 Z1599 96),Z2742,(R (R Z6828 u21 21) u85 85),(R u96 Z1599 96)⟩⟩,⟨⟨(R Z321 u3 3),Z1953,Z3121,(R (R Z7291 u10 10) u74 74)⟩,⟨Z724,Z2209,Z3496,Z724⟩,⟨(R u83 Z1394 83),(R u112 Z2431 112),Z3850,(R u83 Z1394 83)⟩,⟨(R u96 Z1652 96),Z2821,(R (R Z6977 u21 21) u85 85),(R u96 Z1652 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R u34 Z1820 34),(R u113 Z2930 113),(R (R (R (R Z7176 u10 10) u21 21) u74 74) u85 85)⟩,⟨(R Z405 u80 80),Z2018,Z3222,(R (R Z7664 u21 21) u85 85)⟩,⟨(R u83 Z1022 83),(R u112 Z2285 112),Z3641,(R u83 Z1022 83)⟩,⟨(R u25 Z1479 25),(R u113 Z2550 113),Z4164,(R u25 Z1479 25)⟩⟩,⟨⟨(R Z189 u67 67),(R Z1868 u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z7201 u10 10) u74 74)⟩,⟨(R (R Z588 u10 10) u16 16),(R u112 Z2065 112),Z3326,(R (R Z7687 u21 21) u85 85)⟩,⟨(R u32 Z1212 32),Z2337,Z3706,(R u32 Z1212 32)⟩,⟨(R u96 Z1547 96),(R Z2677 u115 115),(R (R Z6756 u10 10) u74 74),(R u96 Z1547 96)⟩⟩,⟨⟨Z288,Z1899,Z3080,(R (R Z7271 u10 10) u74 74)⟩,⟨Z657,(R u41 (R u34 Z2141 34) 41),Z3430,Z657⟩,⟨Z1307,(R u112 Z2378 112),Z3808,Z1307⟩,⟨(R u96 Z1603 96),Z2754,(R (R Z6901 u10 10) u74 74),(R u96 Z1603 96)⟩⟩,⟨⟨Z336,Z1960,Z3147,(R (R Z7339 u21 21) u85 85)⟩,⟨Z764,Z2232,Z3553,Z764⟩,⟨(R u83 Z1406 83),(R u112 Z2435 112),Z3856,(R u83 Z1406 83)⟩,⟨(R u34 Z1723 34),(R (R Z2835 u115 115) u117 117),(R (R Z6981 u21 21) u85 85),(R u34 Z1723 34)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z1828,(R (R Z2971 u50 50) u57 57),(R (R Z7183 u10 10) u74 74)⟩,⟨Z531,Z2022,Z3253,(R (R Z7675 u21 21) u85 85)⟩,⟨(R Z1041 u82 82),Z2295,Z3649,(R Z1041 u82 82)⟩,⟨Z1508,Z2647,Z4644,Z1508⟩⟩,⟨⟨(R u1 Z195 1),Z1879,Z3035,(R (R (R (R Z7233 u10 10) u21 21) u74 74) u85 85)⟩,⟨(R (R Z614 u74 74) u80 80),(R u112 Z2073 112),Z3339,Z7811⟩,⟨(R u96 Z1232 96),(R Z2344 u105 105),Z3759,(R u96 Z1232 96)⟩,⟨(R u96 Z1557 96),(R u49 Z2686 49),(R (R Z6761 u10 10) u74 74),(R u96 Z1557 96)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1923 u69 69) u117 117),Z3094,(R (R Z7282 u10 10) u74 74)⟩,⟨(R Z669 u69 69),(R (R (R Z2186 u74 74) u98 98) u105 105),Z3452,(R Z669 u69 69)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R u48 Z2402 48),Z3821,(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u96 Z1607 96),(R Z2782 u117 117),(R (R Z6913 u10 10) u74 74),(R u96 Z1607 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z1976 u98 98),(R Z3157 u117 117),Z7374⟩,⟨(R Z775 u80 80),(R Z2237 u105 105),Z3561,(R Z775 u80 80)⟩,⟨(R u32 Z1426 32),(R u112 Z2472 112),Z3866,(R u32 Z1426 32)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z2841,(R (R Z7050 u10 10) u74 74),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨Z179,Z1851,Z2994,(R (R Z7187 u10 10) u74 74)⟩,⟨Z548,Z2028,Z3317,(R (R Z7679 u21 21) u85 85)⟩,⟨Z1148,(R u41 Z2313 41),Z3668,Z1148⟩,⟨(R (R Z1518 u85 85) u89 89),Z2665,Z5625,(R (R Z1518 u85 85) u89 89)⟩⟩,⟨⟨(R u1 Z207 1),Z1886,(R Z3047 u115 115),(R (R (R (R Z7237 u10 10) u21 21) u74 74) u85 85)⟩,⟨Z632,(R u41 Z2084 41),Z3359,Z632⟩,⟨(R u96 Z1241 96),(R u48 Z2350 48),Z3767,(R u96 Z1241 96)⟩,⟨(R u32 Z1573 32),(R u49 Z2698 49),(R (R Z6823 u21 21) u85 85),(R u32 Z1573 32)⟩⟩,⟨⟨Z303,(R u34 Z1931 34),Z3105,(R (R Z7287 u10 10) u74 74)⟩,⟨Z705,(R u41 Z2193 41),Z3488,Z705⟩,⟨(R u25 Z1363 25),(R u48 Z2411 48),Z3831,(R u25 Z1363 25)⟩,⟨(R u96 Z1644 96),Z2787,(R (R Z6934 u21 21) u85 85),(R u96 Z1644 96)⟩⟩,⟨⟨(R Z377 u16 16),Z1993,(R Z3182 u64 64),(R (R Z7655 u21 21) u85 85)⟩,⟨(R u83 Z967 83),Z2242,Z3613,(R u83 Z967 83)⟩,⟨(R u96 Z1446 96),(R u112 Z2478 112),Z3872,(R u96 Z1446 96)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z2870,(R (R Z7113 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1815 u67 67) u115 115),(R Z2892 u128 128),Z7137⟩,⟨Z386,Z2014,Z3202,(R (R Z7661 u21 21) u85 85)⟩,⟨(R u18 Z1005 18),(R u112 Z2273 112),Z3633,(R u18 Z1005 18)⟩,⟨(R u96 Z1458 96),(R u113 Z2509 113),Z3881,(R u96 Z1458 96)⟩⟩,⟨⟨Z186,Z1864,Z3018,(R (R Z7198 u10 10) u74 74)⟩,⟨(R Z563 u67 67),(R u112 Z2058 112),Z3322,(R (R Z7684 u21 21) u85 85)⟩,⟨(R Z1198 u85 85),Z2331,Z3701,(R Z1198 u85 85)⟩,⟨(R u32 Z1530 32),Z2672,(R (R Z6736 u21 21) u85 85),(R u32 Z1530 32)⟩⟩,⟨⟨(R Z270 u2 2),(R Z1894 u33 33),Z3054,(R (R Z7268 u10 10) u74 74)⟩,⟨(R Z644 u9 9),Z2136,Z3424,(R Z644 u9 9)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u112 Z2375 112),Z3793,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1600 96),Z2743,Z6875,(R u96 Z1600 96)⟩⟩,⟨⟨(R Z322 u3 3),Z1954,Z3125,(R (R Z7292 u10 10) u74 74)⟩,⟨Z735,Z2223,Z3510,Z735⟩,⟨(R u83 Z1395 83),(R u112 Z2432 112),Z3852,(R u83 Z1395 83)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2822,(R (R Z6978 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u34 Z1821 34),Z2946,(R (R Z7179 u10 10) u74 74)⟩,⟨(R u65 Z443 65),Z2019,Z3248,(R (R Z7665 u21 21) u85 85)⟩,⟨(R u83 Z1023 83),(R u112 Z2286 112),Z3642,(R u83 Z1023 83)⟩,⟨(R u25 Z1485 25),(R u113 Z2553 113),Z4168,(R u25 Z1485 25)⟩⟩,⟨⟨(R Z190 u67 67),Z1871,Z3029,(R (R (R (R Z7229 u10 10) u21 21) u74 74) u85 85)⟩,⟨(R (R Z591 u10 10) u16 16),(R u112 Z2067 112),Z3327,Z7790⟩,⟨(R u32 Z1215 32),Z2341,Z3733,(R u32 Z1215 32)⟩,⟨(R u96 Z1548 96),(R Z2678 u115 115),(R (R Z6758 u10 10) u74 74),(R u96 Z1548 96)⟩⟩,⟨⟨Z291,(R Z1919 u69 69),Z3081,(R (R Z7278 u10 10) u74 74)⟩,⟨Z660,(R u41 Z2142 41),Z3434,Z660⟩,⟨(R u25 (R u18 Z1309 18) 25),(R u112 Z2386 112),Z3810,(R u25 (R u18 Z1309 18) 25)⟩,⟨(R u96 Z1604 96),(R Z2755 u50 50),(R (R Z6902 u10 10) u74 74),(R u96 Z1604 96)⟩⟩,⟨⟨Z346,Z1966,(R Z3152 u117 117),(R (R Z7340 u21 21) u85 85)⟩,⟨Z765,Z2234,Z3555,Z765⟩,⟨(R Z1409 u89 89),(R u112 Z2436 112),Z3858,(R Z1409 u89 89)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),(R (R Z2836 u115 115) u117 117),(R (R (R (R Z7041 u10 10) u21 21) u74 74) u85 85),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u34 Z1830 34),Z2973,(R (R Z7184 u10 10) u74 74)⟩,⟨(R (R Z533 u3 3) u9 9),Z2023,Z3254,(R (R Z7676 u21 21) u85 85)⟩,⟨Z1095,(R u41 Z2306 41),Z3651,Z1095⟩,⟨(R (R Z1513 u85 85) u89 89),Z2648,Z4668,(R (R Z1513 u85 85) u89 89)⟩⟩,⟨⟨(R u1 Z199 1),Z1880,Z3037,(R (R (R (R Z7234 u10 10) u21 21) u74 74) u85 85)⟩,⟨(R (R Z617 u74 74) u80 80),(R u112 Z2074 112),Z3351,Z7812⟩,⟨(R u96 Z1235 96),(R Z2346 u105 105),Z3762,(R u96 Z1235 96)⟩,⟨(R u96 Z1558 96),(R u49 Z2687 49),(R (R Z6762 u10 10) u74 74),(R u96 Z1558 96)⟩⟩,⟨⟨(R Z296 u69 69),Z1924,(R Z3101 u128 128),(R (R Z7283 u10 10) u74 74)⟩,⟨(R Z670 u69 69),(R (R (R Z2187 u74 74) u98 98) u105 105),Z3456,(R Z670 u69 69)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R u48 Z2403 48),Z3823,(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u96 Z1608 96),(R Z2783 u117 117),(R (R Z6914 u10 10) u74 74),(R u96 Z1608 96)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1977,Z3158,(R (R Z7425 u21 21) u85 85)⟩,⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),(R Z2238 u105 105),Z3579,(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1440 96),(R u112 Z2473 112),Z3868,(R u96 Z1440 96)⟩,⟨Z1765,Z2847,(R (R Z7052 u10 10) u74 74),Z1765⟩⟩⟩,⟨⟨⟨Z180,Z1852,Z2995,(R (R (R (R Z7190 u10 10) u21 21) u74 74) u85 85)⟩,⟨Z554,(R u48 Z2035 48),Z3318,(R (R Z7680 u21 21) u85 85)⟩,⟨Z1168,(R u41 Z2314 41),Z3670,Z1168⟩,⟨Z1519,Z2667,Z5733,Z1519⟩⟩,⟨⟨(R u1 Z212 1),Z1887,(R Z3049 u115 115),(R (R Z7257 u10 10) u74 74)⟩,⟨Z633,(R u41 (R (R Z2105 u9 9) u33 33) 41),Z3375,Z633⟩,⟨(R u96 Z1244 96),(R u48 Z2360 48),Z3769,(R u96 Z1244 96)⟩,⟨(R u32 Z1575 32),(R Z2705 u21 21),(R (R Z6824 u21 21) u85 85),(R u32 Z1575 32)⟩⟩,⟨⟨Z304,Z1934,Z3114,(R (R Z7288 u10 10) u74 74)⟩,⟨Z706,(R u41 Z2203 41),Z3489,Z706⟩,⟨(R u25 Z1372 25),(R u112 Z2428 112),Z3842,(R u25 Z1372 25)⟩,⟨(R u96 Z1645 96),(R Z2808 u51 51),(R (R Z6973 u21 21) u85 85),(R u96 Z1645 96)⟩⟩,⟨⟨(R Z379 u16 16),Z1996,Z3189,(R (R Z7656 u21 21) u85 85)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u48 Z2247 48),Z3614,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1450 96),(R u112 Z2481 112),Z3874,(R u96 Z1450 96)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z2879,(R (R Z7114 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1817 u67 67) u115 115),(R u113 Z2921 113),Z7142⟩,⟨(R Z403 u80 80),Z2015,(R Z3210 u128 128),(R (R Z7662 u21 21) u85 85)⟩,⟨(R Z1014 u19 19),(R u112 Z2274 112),Z3637,(R Z1014 u19 19)⟩,⟨Z1466,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z4152,Z1466⟩⟩,⟨⟨Z187,(R Z1865 u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z7199 u10 10) u74 74)⟩,⟨(R Z564 u67 67),(R u112 Z2061 112),Z3323,(R (R Z7685 u21 21) u85 85)⟩,⟨(R u32 Z1209 32),Z2335,Z3703,(R u32 Z1209 32)⟩,⟨(R u32 Z1535 32),Z2673,(R (R Z6748 u10 10) u74 74),(R u32 Z1535 32)⟩⟩,⟨⟨Z284,(R Z1896 u33 33),(R Z3077 u64 64),(R (R Z7269 u10 10) u74 74)⟩,⟨Z648,(R u41 (R u34 Z2138 34) 41),Z3427,Z648⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R u112 Z2376 112),Z3794,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1601 96),Z2744,Z6878,(R u96 Z1601 96)⟩⟩,⟨⟨(R Z326 u3 3),Z1958,(R Z3130 u57 57),(R (R Z7335 u21 21) u85 85)⟩,⟨(R Z748 u16 16),Z2224,Z3528,(R Z748 u16 16)⟩,⟨(R u83 Z1403 83),(R u112 Z2433 112),Z3854,(R u83 Z1403 83)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z2823,(R (R Z6979 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R u34 Z1822 34),Z2959,(R (R Z7180 u10 10) u74 74)⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z2020,Z3249,(R (R Z7666 u21 21) u85 85)⟩,⟨(R u83 Z1024 83),(R u112 Z2287 112),Z3644,(R u83 Z1024 83)⟩,⟨(R Z1490 u21 21),(R (R Z2574 u82 82) u98 98),Z4184,(R Z1490 u21 21)⟩⟩,⟨⟨(R Z191 u67 67),Z1873,Z3031,(R (R (R (R Z7230 u10 10) u21 21) u74 74) u85 85)⟩,⟨Z600,(R u112 Z2070 112),Z3328,Z7795⟩,⟨(R u32 Z1216 32),(R Z2342 u105 105),Z3756,(R u32 Z1216 32)⟩,⟨(R u96 Z1549 96),(R Z2679 u115 115),(R (R Z6759 u10 10) u74 74),(R u96 Z1549 96)⟩⟩,⟨⟨Z293,(R (R Z1920 u69 69) u117 117),Z3086,(R (R Z7279 u10 10) u74 74)⟩,⟨(R Z665 u69 69),(R u41 (R u34 Z2144 34) 41),Z3445,(R Z665 u69 69)⟩,⟨(R u25 (R u18 Z1312 18) 25),(R u112 Z2388 112),Z3813,(R u25 (R u18 Z1312 18) 25)⟩,⟨(R u96 Z1605 96),(R Z2757 u50 50),(R (R (R (R Z6905 u10 10) u21 21) u74 74) u85 85),(R u96 Z1605 96)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1970,(R Z3153 u117 117),(R (R Z7341 u21 21) u85 85)⟩,⟨(R Z773 u80 80),Z2235,Z3559,(R Z773 u80 80)⟩,⟨(R u32 Z1418 32),(R u112 Z2437 112),Z3861,(R u32 Z1418 32)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R Z2839 u115 115) u117 117),(R (R Z7048 u10 10) u74 74),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u34 Z1834 34),Z2991,(R (R Z7185 u10 10) u74 74)⟩,⟨(R (R Z538 u3 3) u9 9),Z2024,(R Z3261 u128 128),(R (R Z7677 u21 21) u85 85)⟩,⟨(R u18 Z1114 18),(R u41 Z2308 41),Z3661,(R u18 Z1114 18)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z2650 u50 50) u51 51),Z4688,(R (R Z1514 u85 85) u89 89)⟩⟩,⟨⟨(R u1 Z201 1),Z1881,Z3041,(R (R (R (R Z7235 u10 10) u21 21) u74 74) u85 85)⟩,⟨Z618,(R u112 Z2076 112),Z3352,Z7816⟩,⟨(R u96 Z1236 96),(R Z2347 u105 105),Z3763,(R u96 Z1236 96)⟩,⟨(R u96 Z1559 96),(R u49 Z2692 49),(R (R Z6767 u21 21) u85 85),(R u96 Z1559 96)⟩⟩,⟨⟨(R Z298 u69 69),(R u34 Z1925 34),(R Z3103 u128 128),(R (R Z7284 u10 10) u74 74)⟩,⟨(R Z695 u16 16),Z2189,Z3465,(R Z695 u16 16)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R u48 Z2406 48),Z3827,(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R Z2784 u117 117),(R (R Z6916 u10 10) u74 74),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩⟩,⟨⟨Z353,Z1989,(R Z3179 u64 64),(R (R Z7652 u21 21) u85 85)⟩,⟨(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),(R Z2239 u105 105),Z3589,(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1444 96),(R u112 Z2474 112),Z3869,(R u96 Z1444 96)⟩,⟨Z1770,(R Z2864 u64 64),(R (R Z7109 u21 21) u85 85),Z1770⟩⟩⟩,⟨⟨⟨Z181,Z1853,Z2996,(R (R Z7194 u10 10) u74 74)⟩,⟨(R Z559 u67 67),(R u48 Z2039 48),Z3319,(R (R Z7681 u21 21) u85 85)⟩,⟨(R u83 Z1180 83),Z2319,Z3675,(R u83 Z1180 83)⟩,⟨(R u32 Z1520 32),Z2669,(R (R Z6719 u21 21) u85 85),(R u32 Z1520 32)⟩⟩,⟨⟨Z247,Z1891,(R Z3050 u115 115),(R (R Z7262 u10 10) u74 74)⟩,⟨Z634,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z3385,Z634⟩,⟨(R u96 Z1245 96),(R u48 Z2361 48),Z3771,(R u96 Z1245 96)⟩,⟨(R u32 Z1576 32),Z2734,(R (R Z6826 u21 21) u85 85),(R u32 Z1576 32)⟩⟩,⟨⟨Z314,(R u34 Z1943 34),Z3119,(R (R Z7289 u10 10) u74 74)⟩,⟨(R (R Z720 u74 74) u80 80),(R u41 Z2204 41),Z3493,(R (R Z720 u74 74) u80 80)⟩,⟨(R u25 Z1376 25),(R u112 Z2429 112),Z3847,(R u25 Z1376 25)⟩,⟨(R u96 Z1648 96),(R Z2810 u51 51),(R (R Z6974 u21 21) u85 85),(R u96 Z1648 96)⟩⟩,⟨⟨Z380,Z2004,Z3190,(R (R Z7657 u21 21) u85 85)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u48 Z2253 48),Z3615,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1452 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3875,(R u96 Z1452 96)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z2888 u128 128),(R (R Z7115 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1818,(R u113 Z2924 113),(R (R Z7173 u10 10) u74 74)⟩,⟨(R Z404 u80 80),Z2016,Z3211,(R (R Z7663 u21 21) u85 85)⟩,⟨(R u83 Z1021 83),(R u112 Z2280 112),Z3639,(R u83 Z1021 83)⟩,⟨(R u25 Z1472 25),(R u113 Z2549 113),Z4160,(R u25 Z1472 25)⟩⟩,⟨⟨(R Z188 u67 67),(R Z1867 u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z7200 u10 10) u74 74)⟩,⟨Z565,(R u112 Z2064 112),Z3325,(R (R Z7686 u21 21) u85 85)⟩,⟨(R u32 Z1210 32),Z2336,Z3704,(R u32 Z1210 32)⟩,⟨(R u96 Z1546 96),(R Z2675 u115 115),(R (R (R (R Z6752 u10 10) u21 21) u74 74) u85 85),(R u96 Z1546 96)⟩⟩,⟨⟨Z286,(R Z1897 u33 33),(R Z3078 u64 64),(R (R Z7270 u10 10) u74 74)⟩,⟨Z651,(R u41 Z2139 41),Z3428,Z651⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u112 Z2377 112),Z3799,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1602 96),Z2750,(R (R Z6889 u21 21) u85 85),(R u96 Z1602 96)⟩⟩,⟨⟨Z334,Z1959,(R Z3131 u57 57),(R (R Z7338 u21 21) u85 85)⟩,⟨Z761,Z2225,Z3533,Z761⟩,⟨(R u83 Z1404 83),(R u112 Z2434 112),Z3855,(R u83 Z1404 83)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z2834 u115 115) u117 117),(R (R Z6980 u21 21) u85 85),(R u113 (R u65 Z1704 65) 113)⟩⟩⟩,⟨⟨⟨Z141,Z1825,(R (R Z2970 u50 50) u57 57),(R (R Z7182 u10 10) u74 74)⟩,⟨Z512,Z2021,Z3251,(R (R Z7673 u21 21) u85 85)⟩,⟨(R u83 Z1025 83),Z2292,Z3647,(R u83 Z1025 83)⟩,⟨Z1502,Z2628,Z4584,Z1502⟩⟩,⟨⟨(R Z192 u67 67),Z1875,Z3032,(R (R (R (R Z7232 u10 10) u21 21) u74 74) u85 85)⟩,⟨(R (R Z612 u74 74) u80 80),(R u112 Z2071 112),Z3337,Z7804⟩,⟨(R u32 Z1221 32),(R Z2343 u105 105),Z3758,(R u32 Z1221 32)⟩,⟨(R u96 Z1556 96),(R u49 Z2682 49),(R (R Z6760 u10 10) u74 74),(R u96 Z1556 96)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z1922 u69 69) u117 117),Z3092,(R (R Z7281 u10 10) u74 74)⟩,⟨(R Z666 u69 69),(R (R (R Z2184 u74 74) u98 98) u105 105),Z3446,(R Z666 u69 69)⟩,⟨(R u25 (R u18 Z1316 18) 25),(R u112 Z2389 112),Z3820,(R u25 (R u18 Z1316 18) 25)⟩,⟨(R u96 Z1606 96),(R Z2781 u117 117),(R (R Z6912 u10 10) u74 74),(R u96 Z1606 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1972 u98 98),(R Z3156 u117 117),(R (R Z7342 u21 21) u85 85)⟩,⟨(R Z774 u80 80),(R Z2236 u105 105),Z3560,(R Z774 u80 80)⟩,⟨(R u32 Z1420 32),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3864,(R u32 Z1420 32)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z2840,(R (R Z7049 u10 10) u74 74),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨Z178,Z1850,Z2993,(R (R Z7186 u10 10) u74 74)⟩,⟨Z539,Z2025,(R Z3262 u128 128),(R (R Z7678 u21 21) u85 85)⟩,⟨(R Z1119 u21 21),(R u41 Z2312 41),Z3665,(R Z1119 u21 21)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z2651 u50 50) u51 51),Z5060,(R (R Z1517 u85 85) u89 89)⟩⟩,⟨⟨(R u1 Z205 1),Z1885,(R Z3046 u115 115),(R (R (R (R Z7236 u10 10) u21 21) u74 74) u85 85)⟩,⟨Z628,Z2079,Z3357,Z628⟩,⟨(R u96 Z1238 96),(R u48 Z2349 48),Z3765,(R u96 Z1238 96)⟩,⟨(R u96 Z1561 96),(R u49 Z2693 49),(R (R Z6821 u21 21) u85 85),(R u96 Z1561 96)⟩⟩,⟨⟨Z300,(R u34 Z1930 34),(R Z3104 u128 128),(R (R Z7286 u10 10) u74 74)⟩,⟨(R (R Z697 u10 10) u16 16),(R u41 Z2191 41),Z3467,(R (R Z697 u10 10) u16 16)⟩,⟨Z1360,(R u48 Z2409 48),Z3830,Z1360⟩,⟨(R u96 Z1643 96),(R Z2785 u117 117),(R (R Z6920 u21 21) u85 85),(R u96 Z1643 96)⟩⟩,⟨⟨Z354,Z1990,(R Z3181 u64 64),(R (R Z7654 u21 21) u85 85)⟩,⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),(R Z2241 u105 105),Z3595,(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1445 96),(R u112 Z2477 112),Z3870,(R u96 Z1445 96)⟩,⟨(R (R Z1787 u3 3) u33 33),Z2867,(R (R Z7110 u21 21) u85 85),(R (R Z1787 u3 3) u33 33)⟩⟩⟩,⟨⟨⟨Z183,Z1854,Z2997,(R (R Z7196 u10 10) u74 74)⟩,⟨(R Z560 u67 67),(R u48 Z2041 48),Z3320,(R (R Z7682 u21 21) u85 85)⟩,⟨(R u83 Z1191 83),Z2329,Z3697,(R u83 Z1191 83)⟩,⟨(R u32 Z1521 32),Z2670,Z6729,(R u32 Z1521 32)⟩⟩,⟨⟨Z261,(R Z1892 u33 33),(R Z3051 u115 115),(R (R Z7266 u10 10) u74 74)⟩,⟨Z638,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z3394,Z638⟩,⟨(R u96 Z1247 96),(R u48 Z2362 48),Z3773,(R u96 Z1247 96)⟩,⟨(R u32 Z1582 32),Z2738,(R (R Z6827 u21 21) u85 85),(R u32 Z1582 32)⟩⟩,⟨⟨Z315,Z1948,Z3120,(R (R Z7290 u10 10) u74 74)⟩,⟨(R (R Z723 u74 74) u80 80),(R u41 Z2205 41),Z3495,(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1385 u19 19),(R u112 Z2430 112),Z3848,(R Z1385 u19 19)⟩,⟨(R u96 Z1649 96),(R Z2813 u51 51),(R (R Z6976 u21 21) u85 85),(R u96 Z1649 96)⟩⟩,⟨⟨Z383,Z2006,Z3191,(R (R Z7658 u21 21) u85 85)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u48 Z2260 48),Z3616,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1456 96),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3877,(R u96 Z1456 96)⟩,⟨Z1796,(R Z2890 u128 128),(R (R Z7116 u21 21) u85 85),Z1796⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14167 ok14167)
