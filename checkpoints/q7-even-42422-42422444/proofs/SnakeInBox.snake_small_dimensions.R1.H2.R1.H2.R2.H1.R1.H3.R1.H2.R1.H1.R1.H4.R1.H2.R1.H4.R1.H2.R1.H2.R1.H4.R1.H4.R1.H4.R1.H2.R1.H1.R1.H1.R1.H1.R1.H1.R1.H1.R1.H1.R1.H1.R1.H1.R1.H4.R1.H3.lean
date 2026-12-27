import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s23114 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 9003074035555431710734) (lf 141841429446666) (lf 141841429446666)) (node (lf 8120639513) (lf 135255768875116) (lf 8120639513) (lf 8120639513)) (lf 69826975031351) (lf 1144016568389754938)) (node (node (lf 113811198828687) (lf 1099008059235991572) (lf 113811198828687) (lf 113811198828687)) (lf 1468220762355195970) (lf 3326211) (lf 13557047370)) (node (node (lf 120407194837147) (lf 10335322138) (lf 120407194837147) (lf 120407194837147)) (lf 14698602643) (lf 3506497) (lf 8707754990291166740488)) (node (node (lf 11068532865974057410572) (lf 1098989367538040868) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 15369576617) (lf 3539321) (lf 675618013994729486))) (node (node (node (lf 92919001325701) (lf 84666958954516) (lf 92919001325701) (lf 92919001325701)) (node (lf 137451571470490) (lf 1126010965704917042) (lf 137451571470490) (lf 137451571470490)) (lf 13872528070710125068344) (lf 6641584554839210524696)) (node (node (lf 46731190542357) (lf 909809593067274262) (lf 46731190542357) (lf 46731190542357)) (lf 13490512009) (lf 3178773) (lf 8781289765007005958152)) (node (node (lf 86441664369572614550798350) (lf 1071941381092048922) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 65427317907527) (lf 3457353) (lf 78074720927756)) (node (node (lf 1071961176664227982) (lf 134151559610406) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 68726792478797) (lf 139648916504643) (lf 9529753614))) (node (node (node (lf 42333143932939) (lf 91264028819476) (lf 42333143932939) (lf 42333143932939)) (node (lf 4228341791) (lf 1108019656671526980) (lf 4228341791) (lf 4228341791)) (lf 2072701) (lf 7822257255745224917044)) (node (node (lf 118208171548823) (lf 137449020801046) (lf 118208171548823) (lf 118208171548823)) (lf 14631403723) (lf 3359007) (lf 84671522357256)) (node (node (lf 417827) (lf 1071947978161569828) (lf 417827) (lf 417827)) (lf 14698504347) (lf 3473761) (lf 9395798028)) (node (node (lf 1482805) (lf 9076870032243798425638) (lf 1482805) (lf 1482805)) (lf 13503584177088541573198) (lf 774708756708950046) (lf 9529868302))) (node (node (node (lf 918828892453732493) (lf 111055640870932) (lf 918828892453732493) (lf 918828892453732493)) (lf 1564849) (lf 140204511707326) (lf 9529729038)) (node (node (lf 101715094462601) (lf 9076897045045469675542) (lf 101715094462601) (lf 101715094462601)) (lf 43435743043599) (lf 3457327) (lf 111059801817096)) (node (node (lf 26940786663461) (lf 129749620244516) (lf 26940786663461) (lf 26940786663461)) (lf 6376054863) (lf 3482023) (lf 747675606019375118)) (node (node (lf 65424633159703) (lf 16375513156) (lf 65424633159703) (lf 65424633159703)) (lf 2007283) (lf 1144009971319988270) (lf 891790796243107854)))) (node (node (node (node (lf 10872832132) (lf 9224443971639603740686) (lf 10872832132) (lf 10872832132)) (node (lf 16711622837) (lf 137454926381166) (lf 16711622837) (lf 16711622837)) (lf 140204444672243) (lf 1135019267223158860)) (node (node (lf 113261375897743) (lf 693636808403271702) (lf 113261375897743) (lf 113261375897743)) (lf 14362935495) (lf 3547567) (lf 16509747233)) (node (node (lf 981886983818403986) (lf 130852219371546) (lf 981886983818403986) (lf 981886983818403986)) (lf 119861130461330) (lf 3195205) (lf 9076707886164538376200)) (node (node (lf 129754989961356) (lf 1099008059235991588) (lf 129754989961356) (lf 129754989961356)) (lf 136355549839528) (lf 3277179) (lf 8781325797102559870990))) (node (node (node (lf 110512261243017) (lf 1098962979258581012) (lf 110512261243017) (lf 110512261243017)) (node (lf 8389107757) (lf 1126034055449444402) (lf 8389107757) (lf 8389107757)) (lf 69827377979483) (lf 8855247886883911794712)) (node (node (lf 1243039678521868309) (lf 1125982378402283542) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 58829174317131) (lf 3326229) (lf 74769206771720)) (node (node (lf 105014032031887) (lf 8707773014585280905242) (lf 105014032031887) (lf 105014032031887)) (lf 14430036119) (lf 3260747) (lf 9076473701182937939980)) (node (node (lf 11879702701) (lf 909818389160411174) (lf 11879702701) (lf 11879702701)) (lf 68727060930605) (lf 918823943845543952) (lf 909805195020763150))) (node (node (node (lf 42334217805837) (lf 1098969576328445972) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819325103) (lf 9076897071433748742214) (lf 12819325103) (lf 12819325103)) (lf 14020102025498824900668) (lf 8043735278220454035508)) (node (node (lf 819742003801809042) (lf 1071939182068645910) (lf 819742003801809042) (lf 819742003801809042)) (lf 42336231399437) (lf 3227941) (lf 9002704737087451774984)) (node (node (lf 1315079681179164706) (lf 409636) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 1794261) (lf 3162467) (lf 130851279847436)) (node (node (lf 64324987412501) (lf 557106) (lf 64324987412501) (lf 64324987412501)) (lf 132507191861423) (lf 1144001175226966046) (lf 129751902421006))) (node (node (node (lf 25840603766799) (lf 111055641018388) (lf 25840603766799) (lf 25840603766799)) (lf 104466222612656) (lf 1056889) (lf 1056788)) (node (node (lf 1269787) (lf 84666959036442) (lf 1269787) (lf 1269787)) (lf 131405532717255) (lf 3309875) (lf 135249057988616)) (node (node (lf 97318121824393) (lf 111055641018404) (lf 97318121824393) (lf 97318121824393)) (lf 194620672196642) (lf 3309941) (lf 891790796242714638)) (node (node (lf 135802102669479) (lf 129755660517446) (lf 135802102669479) (lf 135802102669479)) (lf 2007157) (lf 927840490224205876) (lf 1107963581578117134)))) (node (node (node (node (lf 22541666230281) (lf 747680004065902612) (lf 22541666230281) (lf 22541666230281)) (node (lf 67624059232307) (lf 129749620391986) (lf 67624059232307) (lf 67624059232307)) (lf 140204310192311) (lf 1144046255204073539)) (node (node (lf 82209907429036952849072140) (lf 8707556839604143472662) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 48933166964805) (lf 3293449) (lf 1107996567665557578)) (node (node (lf 10478020867438799962124) (lf 84666959151130) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1744981) (lf 3162439) (lf 9076861008551869251592)) (node (node (lf 97318524477583) (lf 1126030756914511908) (lf 97318524477583) (lf 97318524477583)) (lf 7449976939) (lf 3416479) (lf 693632410356760590))) (node (node (node (lf 900812294652559497) (lf 3355738132) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12685107357) (lf 1098989367538040900) (lf 12685107357) (lf 12685107357)) (lf 69827243630651) (lf 9297969747952281223198)) (node (node (lf 30238650343447) (lf 10066739222) (lf 30238650343447) (lf 30238650343447)) (lf 58829174300683) (lf 3293463) (lf 74771354255368)) (node (node (lf 104464276209806) (lf 9224434971037418749978) (lf 104464276209806) (lf 104464276209806)) (lf 5973385241) (lf 3391829) (lf 9002704739286475030540)) (node (node (lf 11879686289) (lf 1107976775717650470) (lf 11879686289) (lf 11879686289)) (lf 13429734148749316948012) (lf 810731500307120152) (lf 1107963581577854990))) (node (node (node (lf 86321394720901) (lf 13556596756) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819292319) (lf 9224480033421971603530) (lf 12819292319) (lf 12819292319)) (lf 1139548161054703804) (lf 9371900851529957670964)) (node (node (lf 1253401) (lf 1125982378402545686) (lf 1253401) (lf 1253401)) (lf 12249124497688531386380) (lf 3211559) (lf 1062924286098178056)) (node (node (lf 1324087979945549858) (lf 15838576676) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 1745101) (lf 3309923) (lf 909804095509250060)) (node (node (lf 16376103093) (lf 15972810802) (lf 16376103093) (lf 16376103093)) (lf 131957436039342) (lf 900814494413422636) (lf 137448483930126))) (node (node (node (lf 43433863536651) (lf 137447141310484) (lf 43433863536651) (lf 43433863536651)) (lf 46734412161093) (lf 3195139) (lf 10335035418)) (node (node (lf 32437539397643) (lf 1107970178647621658) (lf 32437539397643) (lf 32437539397643)) (lf 130855776895118) (lf 3359035) (lf 1071931485487251464)) (node (node (lf 11342766217) (lf 135247849619492) (lf 11342766217) (lf 11342766217)) (lf 16242213026) (lf 3277175) (lf 1098956382188765198)) (node (node (lf 1107989974287311014) (lf 137452242026566) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1675407239156768820) (lf 1116991674574110772) (lf 9002902898769591320590)))) (node (node (node (node (lf 1188989886728896521) (lf 1071939182068416532) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 138001394393243) (lf 1098987168514752562) (lf 138001394393243) (lf 138001394393243)) (lf 1144050661371592886) (lf 9371657637358869921808)) (node (node (lf 96766755176584) (lf 747680004066017302) (lf 96766755176584) (lf 96766755176584)) (lf 99135164195684672269221896) (lf 3326221) (lf 5534662808028219293704)) (node (node (lf 12684861595) (lf 1098962979258777626) (lf 12684861595) (lf 12684861595)) (lf 1531272257522401300) (lf 3293511) (lf 9076897037348888281096)) (node (node (lf 131403384938639) (lf 108862791794726) (lf 131403384938639) (lf 131403384938639)) (lf 7449960523) (lf 3359103) (lf 8707556835206096961550))) (node (node (node (lf 1812062219) (lf 129749620129812) (lf 1812062219) (lf 1812062219)) (node (lf 12684992669) (lf 1099008059235991620) (lf 12684992669) (lf 12684992669)) (lf 13946306040904549089338) (lf 7379517383576880857140)) (node (node (lf 1252030385236410391) (lf 129752439291926) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 99740291233317385788735498) (lf 3277083) (lf 7453160220494521352200)) (node (node (lf 270361) (lf 9224480007033692536858) (lf 270361) (lf 270361)) (lf 1794251) (lf 3539287) (lf 1062926485121433612)) (node (node (lf 11289668611578937106466) (lf 9076707902657212792870) (lf 11289668611578937106466) (lf 11289668611578937106466)) (lf 1080994217999302828) (lf 837759151358033948) (lf 7453232281387094294542))) (node (node (node (lf 112710479093893) (lf 16509747220) (lf 112710479093893) (lf 112710479093893)) (node (lf 17114325151) (lf 9076897093423981297774) (lf 17114325151) (lf 17114325151)) (lf 115457138711701987074490430) (lf 9127075848)) (node (node (lf 31337759301641) (lf 9224281846451064619030) (lf 31337759301641) (lf 31337759301641)) (lf 129756131049612) (lf 3326247) (lf 747672308289945608)) (node (node (lf 95668787273890) (lf 16778215460) (lf 95668787273890) (lf 95668787273890)) (lf 1679517) (lf 3211631) (lf 9076870017950147264524)) (node (node (lf 34638307680279) (lf 13288128580) (lf 34638307680279) (lf 34638307680279)) (lf 16175194349) (lf 963864889196724268) (lf 1071934784022134798))) (node (node (node (lf 9961593105863934074890) (lf 1126008766681628692) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 1630279) (lf 3260675) (lf 409633)) (node (node (lf 50031738707979) (lf 7453232287984164061210) (lf 50031738707979) (lf 50031738707979)) (lf 14698602709) (lf 3375425) (lf 1098953083654275080)) (node (node (lf 59926672416805) (lf 1071965570347876388) (lf 59926672416805) (lf 59926672416805)) (lf 16175112393) (lf 3424633) (lf 675618011847245838)) (node (node (lf 3825655861) (lf 135253487173706) (lf 3825655861) (lf 3825655861)) (lf 9150688575524852891828) (lf 918836589504331834) (lf 9002920913168100835342))))) (node (node (node (node (node (lf 1204357) (lf 9076861011850404134926) (lf 1204357) (lf 1204357)) (node (lf 12416639145) (lf 137454792163436) (lf 12416639145) (lf 12416639145)) (lf 1684415537923153974) (lf 1144024264971190339)) (node (node (lf 95668115996815) (lf 1108015258624950292) (lf 95668115996815) (lf 95668115996815)) (lf 1468220762757849154) (lf 3350935) (lf 15838576673)) (node (node (lf 120407194820755) (lf 108861986488346) (lf 120407194820755) (lf 120407194820755)) (lf 16309215379) (lf 3522881) (lf 9002902895471056437256)) (node (node (lf 103365905588364) (lf 1107996566926999588) (lf 103365905588364) (lf 103365905588364)) (lf 16712081609) (lf 3187075) (lf 7305586271203111387150))) (node (node (node (lf 110511187370117) (lf 909811792090447892) (lf 110511187370117) (lf 110511187370117)) (node (lf 137451705688218) (lf 1099008059235991602) (lf 137451705688218) (lf 137451705688218)) (lf 16712130805) (lf 6715425574329711493144)) (node (node (lf 46732801155093) (lf 1062931982679572502) (lf 46732801155093) (lf 46732801155093)) (lf 13490503816) (lf 3195157) (lf 9002650693891923230728)) (node (node (lf 86441664369572614550765582) (lf 1098962979258925082) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 65426780905495) (lf 3162443) (lf 9395404812)) (node (node (lf 3288719401) (lf 135251071254566) (lf 3288719401) (lf 3288719401)) (lf 68726792478765) (lf 734172510832263184) (lf 78068681310222))) (node (node (node (lf 42334217674763) (lf 909818389160312852) (lf 42334217674763) (lf 42334217674763)) (node (lf 8523341879) (lf 1126034055449444420) (lf 8523341879) (lf 8523341879)) (lf 68727732084845) (lf 7822320306140008218676)) (node (node (lf 118209782161559) (lf 82467935895574) (lf 118209782161559) (lf 118209782161559)) (lf 14631420107) (lf 3440927) (lf 7453178234893030866952)) (node (node (lf 1368227) (lf 1098969576328445988) (lf 1368227) (lf 1368227)) (lf 16846119115) (lf 3490145) (lf 108861046964236)) (node (node (lf 33538661834789) (lf 9224443984833743274022) (lf 33538661834789) (lf 33538661834789)) (lf 13503521126143666798638) (lf 810737553727979550) (lf 9530015758))) (node (node (node (lf 918828892453707908) (lf 129749620244500) (lf 918828892453707908) (lf 918828892453707908)) (lf 1548473) (lf 140204243271870) (lf 1062927584633036814)) (node (node (lf 10268885128) (lf 9224470997635414523926) (lf 10268885128) (lf 10268885128)) (lf 61028197556239) (lf 3162419) (lf 129751499767816)) (node (node (lf 31338833174565) (lf 130849266090020) (lf 31338833174565) (lf 31338833174565)) (lf 8523604055) (lf 3506545) (lf 9529622542)) (node (node (lf 93696104730989123407855654) (lf 16509747268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16846348531) (lf 837768497676632116) (lf 1062927584633323534)))) (node (node (node (node (lf 9463472261) (lf 9076897040647423164430) (lf 9463472261) (lf 9463472261)) (node (lf 12416524441) (lf 135256305746036) (lf 12416524441) (lf 12416524441)) (lf 136905775538359) (lf 1144026466477916236)) (node (node (lf 1187857) (lf 6125012669280108625942) (lf 1187857) (lf 1187857)) (lf 14362984647) (lf 3178761) (lf 16778215457)) (node (node (lf 981886983952621714) (lf 134150754304026) (lf 981886983952621714) (lf 981886983952621714)) (lf 133055269994642) (lf 3260741) (lf 9224281838754483224584)) (node (node (lf 1433647) (lf 1108015258624950308) (lf 1433647) (lf 1433647)) (lf 131956697792680) (lf 3309947) (lf 9002686725987477143566))) (node (node (node (lf 900803498022609028) (lf 1125984577425457172) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8389107741) (lf 1126035154961088562) (lf 8389107741) (lf 8389107741)) (lf 69827377979451) (lf 6715425577628246376478)) (node (node (lf 1243039680132481045) (lf 91269531746326) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 43435877294091) (lf 3162391) (lf 747672307484491784)) (node (node (lf 855771350710796430) (lf 9002920919765170602010) (lf 855771350710796430) (lf 855771350710796430)) (lf 16577650839) (lf 3293515) (lf 693631310845132812)) (node (node (lf 11879702697) (lf 1062940778772709414) (lf 11879702697) (lf 11879702697)) (lf 68726792233005) (lf 981874338628845584) (lf 1062927584633061390))) (node (node (node (lf 9887797112474236461066) (lf 409620) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12819325087) (lf 9076870052035007725642) (lf 12819325087) (lf 12819325087)) (lf 16980599021) (lf 8855392017465150701620)) (node (node (lf 963857191877664914) (lf 1107967979624480790) (lf 963857191877664914) (lf 963857191877664914)) (lf 59928551710733) (lf 3260709) (lf 9127100424)) (node (node (lf 1315079681447600162) (lf 557092) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 1794253) (lf 3195235) (lf 134149814779916)) (node (node (lf 64324987297813) (lf 13288128562) (lf 64324987297813) (lf 64324987297813)) (lf 140203773255855) (lf 1144006672785104936) (lf 130851414065166))) (node (node (node (lf 43433863553039) (lf 129749620391956) (lf 43433863553039) (lf 43433863553039)) (lf 565315) (lf 1056881) (lf 4563673108)) (node (node (lf 17044376608779) (lf 909811792090529818) (lf 17044376608779) (lf 17044376608779)) (lf 113813078204559) (lf 3326259) (lf 137448081276936)) (node (node (lf 11879653543) (lf 129749620391972) (lf 11879653543) (lf 11879653543)) (lf 1990885) (lf 3342709) (lf 909805195020632078)) (node (node (lf 105015642742935) (lf 130855172161606) (lf 105015642742935) (lf 105015642742935)) (lf 68727597867093) (lf 954862087988478004) (lf 1125977980356034574)))) (node (node (node (node (lf 40134926016521) (lf 10066509844) (lf 40134926016521) (lf 40134926016521)) (node (lf 67624193450035) (lf 130849266237490) (lf 67624193450035) (lf 67624193450035)) (lf 1144050661371822294) (lf 1144052852273938499)) (node (node (lf 79724190736521) (lf 8781343815899115896854) (lf 79724190736521) (lf 79724190736521)) (lf 40136939708425) (lf 3326217) (lf 76974940848136)) (node (node (lf 10478020867438799912972) (lf 909811792090644506) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 48933972254741) (lf 3211591) (lf 9224434961141814099976)) (node (node (lf 131403519221927) (lf 1126035154961088548) (lf 131403519221927) (lf 131403519221927)) (lf 8255283307) (lf 3441021) (lf 6125012664882062114830))) (node (node (node (lf 1006739467) (lf 4563697684) (lf 1006739467) (lf 1006739467)) (node (lf 12685058221) (lf 1107996566926999620) (lf 12685058221) (lf 12685058221)) (lf 13946306041455445885018) (lf 6863008537417445982238)) (node (node (lf 47830836387863) (lf 10066886678) (lf 47830836387863) (lf 47830836387863)) (lf 99740291233317385855918146) (lf 3326231) (lf 909801896485748744)) (node (node (lf 104464276177038) (lf 9003083049351756234778) (lf 104464276177038) (lf 104464276177038)) (lf 8120901657) (lf 3473749) (lf 9224065668171392303116)) (node (node (lf 16174686381) (lf 1125991174495567910) (lf 16174686381) (lf 16174686381)) (lf 13429788191944845393964) (lf 711654507528044572) (lf 1125977980355772430))) (node (node (node (lf 112709673787525) (lf 15838576660) (lf 112709673787525) (lf 112709673787525)) (node (lf 17114325175) (lf 9076897092324469669996) (lf 17114325175) (lf 17114325175)) (lf 2089087) (lf 9298122882434240004148)) (node (node (lf 13745439023113) (lf 8781559988681230073878) (lf 13745439023113) (lf 13745439023113)) (lf 15906480331) (lf 3227943) (lf 1098953083654012936)) (node (node (lf 1324087980348203042) (lf 15972810788) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 2072789) (lf 3342691) (lf 1062926485121548300)) (node (node (lf 1499191) (lf 16375513138) (lf 1499191) (lf 1499191)) (lf 139654017433774) (lf 918828892922937388) (lf 78069889384462))) (node (node (node (lf 43433863667727) (lf 909835981346619412) (lf 43433863667727) (lf 43433863667727)) (lf 1459208065542299714) (lf 3219847) (lf 294945)) (node (node (lf 50031738724379) (lf 91269800181786) (lf 50031738724379) (lf 50031738724379)) (lf 130855776862350) (lf 3391803) (lf 1098953083654127624)) (node (node (lf 12416524425) (lf 137447141310500) (lf 12416524425) (lf 12416524425)) (lf 1941733) (lf 3309943) (lf 1107963581577723918)) (node (node (lf 1107989974287310998) (lf 129755928952906) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 1675405039931916340) (lf 1135006073083625524) (lf 9076689875064563744782)))) (node (node (node (node (lf 1188989886728962057) (lf 84664811470868) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 138001528610971) (lf 1071967769371164722) (lf 138001528610971) (lf 138001528610971)) (lf 1144050111280234678) (lf 6715425569931664982032)) (node (node (lf 10403111059) (lf 10066624534) (lf 10403111059) (lf 10403111059)) (lf 12101424440460528091144) (lf 3211535) (lf 78074452492296)) (node (node (lf 1302559) (lf 1107970178647736346) (lf 1302559) (lf 1302559)) (lf 2007253) (lf 3342663) (lf 9224470989938833129480)) (node (node (lf 1071961176731410598) (lf 111061815083046) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 8255266891) (lf 3383707) (lf 8781343811501069385742))) (node (node (node (lf 5033287691) (lf 130849265975316) (lf 5033287691) (lf 5033287691)) (node (lf 16980091053) (lf 1126029657402867780) (lf 16980091053) (lf 16980091053)) (lf 1144052860663513306) (lf 7822239241346715402292)) (node (node (lf 1252047977422454807) (lf 130851950936086) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 120410416455883) (lf 3293467) (lf 9076473698983914684424)) (node (node (lf 270353) (lf 11140382756) (lf 270353) (lf 270353)) (lf 2056411) (lf 3318163) (lf 1107962482066227212)) (node (node (lf 1378131176279400482) (lf 9224281855247157641254) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 1135037413527748780) (lf 918823944650850332) (lf 8781397854696597929998))) (node (node (node (lf 774704907479523460) (lf 16778215444) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 96718788214909369626001440) (lf 9224471046013926146158) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 140204578889967) (lf 9127862280)) (node (node (lf 48929945346057) (lf 9076861016248450646038) (lf 48929945346057) (lf 48929945346057)) (lf 1695823) (lf 3424553) (lf 9127215112)) (node (node (lf 100066833784994) (lf 4563812388) (lf 100066833784994) (lf 100066833784994)) (lf 2072733) (lf 3244399) (lf 675618010907705358)) (node (node (lf 30239992635415) (lf 13556596804) (lf 30239992635415) (lf 30239992635415)) (lf 132507124990128) (lf 1080958479508570156) (lf 1098956382189010958))) (node (node (node (lf 9961593105864873598986) (lf 1098989367538040852) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 47834058006599) (lf 3285391) (lf 557089)) (node (node (lf 10404224882845128286218) (lf 8781397861293667696666) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 14430150803) (lf 3408193) (lf 1107960283043233800)) (node (node (lf 33538124849165) (lf 1098987168514752548) (lf 33538124849165) (lf 33538124849165)) (lf 16175112361) (lf 3449251) (lf 6124994650483552600078)) (node (node (lf 3825655849) (lf 137452510462026) (lf 3825655849) (lf 3825655849)) (lf 9298262528114529304756) (lf 981886979388497978) (lf 9076707889463073259534))))) (node (node (node (node (node (lf 1335429) (lf 9224434964440348983310) (lf 1335429) (lf 1335429)) (node (lf 12416639129) (lf 134156391448686) (lf 12416639129) (lf 12416639129)) (lf 1684412239320891446) (lf 954875282128011340)) (node (node (lf 113260302041231) (lf 1108016358136594452) (lf 113260302041231) (lf 113260302041231)) (lf 118211393167559) (lf 3449251) (lf 15972810785)) (node (node (lf 837756402579759250) (lf 111061009776666) (lf 837756402579759250) (lf 837756402579759250)) (lf 16309248147) (lf 3547567) (lf 8707773004689676255240)) (node (node (lf 129754989985965) (lf 1126010965704917028) (lf 129754989985965) (lf 129754989985965)) (lf 16174882985) (lf 3219847) (lf 7453160223793056235534))) (node (node (node (lf 110512261111941) (lf 1062934181702746132) (lf 110512261111941) (lf 110512261111941)) (node (lf 4094124085) (lf 1126029657402867762) (lf 4094124085) (lf 4094124085)) (lf 136905708437688) (lf 7822230218754297856024)) (node (node (lf 46732801187861) (lf 1098960780235407382) (lf 46732801187861) (lf 46732801187861)) (lf 1663051) (lf 3277077) (lf 9076437670186895654920)) (node (node (lf 87421577519247) (lf 1125984577425801242) (lf 87421577519247) (lf 87421577519247)) (lf 12618104422856315822102) (lf 3195211) (lf 76969169551372)) (node (node (lf 3288703017) (lf 137450094542886) (lf 3288703017) (lf 3288703017)) (lf 59930564993069) (lf 734173610343907344) (lf 78069889269774))) (node (node (node (lf 24740957921293) (lf 1062940778772611092) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341855) (lf 9002920943954426413126) (lf 8523341855) (lf 8523341855)) (lf 14020102025499227619388) (lf 7822338320538517733428)) (node (node (lf 100615985488019) (lf 909809593067388950) (lf 100615985488019) (lf 100615985488019)) (lf 1679437) (lf 3178789) (lf 8707556831907562078216)) (node (node (lf 29140078370853) (lf 1107976775717404708) (lf 29140078370853) (lf 29140078370853)) (lf 14698504347) (lf 3514795) (lf 111060070252556)) (node (node (lf 29140480991253) (lf 9076897053841562697766) (lf 29140480991253) (lf 29140480991253)) (lf 13503584176538449985582) (lf 837756396606275614) (lf 108861181181966))) (node (node (node (lf 1171471) (lf 134148203626516) (lf 1171471) (lf 1171471)) (lf 1548465) (lf 1056895) (lf 1062927586042937358)) (node (node (lf 12349284502) (lf 10335059994) (lf 12349284502) (lf 12349284502)) (lf 61028197523471) (lf 3195187) (lf 130851011411976)) (node (node (lf 22542605918217) (lf 134148203626532) (lf 22542605918217) (lf 22542605918217)) (lf 8523603999) (lf 3178869) (lf 78068681179150)) (node (node (lf 93696104730989123407757334) (lf 16778215492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2023667) (lf 900818892459933748) (lf 1071934784022282254)))) (node (node (node (node (lf 9396355205) (lf 9224470993237368012814) (lf 9396355205) (lf 9396355205)) (node (lf 16711622809) (lf 137455329034356) (lf 16711622809) (lf 16711622809)) (lf 140204444672183) (lf 1144030862041055299)) (node (node (lf 9346855575561) (lf 84672461881366) (lf 9346855575561) (lf 9346855575561)) (lf 1646665) (lf 3211529) (lf 16778272890)) (node (node (lf 1286173) (lf 135250265948186) (lf 1286173) (lf 1286173)) (lf 133055538430098) (lf 3293509) (lf 8781713103371979554824)) (node (node (lf 61026049777679) (lf 1126029657402867748) (lf 61026049777679) (lf 61026049777679)) (lf 136354744303784) (lf 3342715) (lf 9076473702282449567758))) (node (node (node (lf 900812294115631236) (lf 91262015537172) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12685107381) (lf 1098987168514752580) (lf 12685107381) (lf 12685107381)) (lf 68727732002875) (lf 7822230222052832739358)) (node (node (lf 1243039680132513813) (lf 7453232285785140805654) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 58829040082955) (lf 3211543) (lf 9126969352)) (node (node (lf 87421510402190) (lf 9224281848650087874586) (lf 87421510402190) (lf 87421510402190)) (lf 135254360244374) (lf 3342667) (lf 84671790792716)) (node (node (lf 11879702673) (lf 1125991174495420454) (lf 11879702673) (lf 11879702673)) (lf 13429788193594314408012) (lf 1143993478645571600) (lf 1071934784022020110))) (node (node (node (lf 9887797121270329483274) (lf 557076) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 17114325179) (lf 9076897073632771997770) (lf 17114325179) (lf 17114325179)) (lf 16980549869) (lf 9150539922645040398388)) (node (node (lf 963870386017198226) (lf 1125982378402398230) (lf 963870386017198226) (lf 963870386017198226)) (lf 59928820162629) (lf 3309861) (lf 74770146426888)) (node (node (lf 1368103) (lf 13288128548) (lf 1368103) (lf 1368103)) (lf 2072795) (lf 3228003) (lf 135249326424076)) (node (node (lf 12617973941) (lf 13556596786) (lf 12617973941) (lf 12617973941)) (lf 139654084813006) (lf 810742501865848876) (lf 134149948997646))) (node (node (node (lf 25840603750411) (lf 134148203773972) (lf 25840603750411) (lf 25840603750411)) (lf 581699) (lf 3162371) (lf 8657600532)) (node (node (lf 32437673631771) (lf 1062934181702828058) (lf 32437673631771) (lf 32437673631771)) (lf 131405532717199) (lf 3506487) (lf 74771354501128)) (node (node (lf 101716168335497) (lf 130849266237476) (lf 101716168335497) (lf 101716168335497)) (lf 1876131) (lf 3211639) (lf 1062927584632930318)) (node (node (lf 135802505322663) (lf 134153707094086) (lf 135802505322663) (lf 135802505322663)) (lf 66528305913909) (lf 981883685752750132) (lf 7453376396575170412558)))) (node (node (node (node (lf 40134926082057) (lf 82467935666196) (lf 40134926082057) (lf 40134926082057)) (node (lf 67623924949019) (lf 134148203774002) (lf 67623924949019) (lf 67623924949019)) (lf 1144050661371822262) (lf 6715299469142098378768)) (node (node (lf 96766755192972) (lf 9076491721079005593622) (lf 96766755192972) (lf 96766755192972)) (lf 44535120437257) (lf 3178765) (lf 630578717978099720)) (node (node (lf 103914386186381) (lf 1062934181702942746) (lf 103914386186381) (lf 103914386186381)) (lf 64327135043605) (lf 3227975) (lf 9003083039456151584776)) (node (node (lf 105015105872015) (lf 11140481062) (lf 105015105872015) (lf 105015105872015)) (lf 7315742795) (lf 3506557) (lf 84671925010446))) (node (node (node (lf 1812045835) (lf 108856349065236) (lf 1812045835) (lf 1812045835)) (node (lf 12685058205) (lf 1126010965704917060) (lf 12685058205) (lf 12685058205)) (lf 13946306041455445884986) (lf 7527091331768779194412)) (node (node (lf 47832447000599) (lf 108861718052886) (lf 47832447000599) (lf 47832447000599)) (lf 99740291179273090748661770) (lf 3490073) (lf 1098953083653881864)) (node (node (lf 270367) (lf 9076870025646728658970) (lf 270367) (lf 270367)) (lf 1794139) (lf 3424599) (lf 9395535884)) (node (node (lf 11879653521) (lf 8781559997477323096102) (lf 11879653521) (lf 11879653521)) (lf 132507057627309) (lf 774708756574732316) (lf 91268994875406))) (node (node (node (lf 112710479126669) (lf 15972810772) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226783) (lf 9224471044914414518380) (lf 12819226783) (lf 12819226783)) (lf 69827243729007) (lf 9371783759039157452854)) (node (node (lf 31337759301653) (lf 9002920917566147346454) (lf 31337759301653) (lf 31337759301653)) (lf 13758980237) (lf 3260711) (lf 1125974681820889096)) (node (node (lf 100617059377319) (lf 16375513124) (lf 100617059377319) (lf 100617059377319)) (lf 1745053) (lf 3178861) (lf 909804095509397516)) (node (node (lf 31339772796967) (lf 16509747250) (lf 31339772796967) (lf 31339772796967)) (lf 1974385) (lf 927836092177694764) (lf 909805195020877838))) (node (node (node (lf 9961448981879765196810) (lf 1062958370958917652) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 1459212463588810818) (lf 3227907) (lf 11140382753)) (node (node (lf 32437673615371) (lf 747682203894595610) (lf 32437673615371) (lf 32437673615371)) (lf 5436448841) (lf 3473723) (lf 891787497708224520)) (node (node (lf 1417261) (lf 909835981346619428) (lf 1417261) (lf 1417261)) (lf 2007269) (lf 3375481) (lf 1125977980355641358)) (node (node (lf 1107986675685179542) (lf 130855440597066) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1675407238955171892) (lf 837769590745808950) (lf 9224263827654508593166)))) (node (node (node (node (lf 84122371432581) (lf 10334978068) (lf 84122371432581) (lf 84122371432581)) (node (lf 104466222637210) (lf 1098989367538040882) (lf 104466222637210) (lf 104466222637210)) (lf 2039929) (lf 7822230214356251344912)) (node (node (lf 1237139) (lf 82466727821334) (lf 1237139) (lf 1237139)) (lf 12101460469257547055112) (lf 3244303) (lf 639585917232857096)) (node (node (lf 17044242358287) (lf 1125984577425653786) (lf 17044242358287) (lf 17044242358287)) (lf 1761367) (lf 3408201) (lf 639588114242846732)) (node (node (lf 1071953480082833550) (lf 129753513033766) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1941613) (lf 3441023) (lf 9002704740385986658318))) (node (node (node (lf 5033385995) (lf 135247849357332) (lf 5033385995) (lf 5033385995)) (node (lf 4228341815) (lf 1099009158747635780) (lf 4228341815) (lf 4228341815)) (lf 1144052860663513274) (lf 7896026217641687826484)) (node (node (lf 1252047979033067543) (lf 134150485868566) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 119860593524939) (lf 3391773) (lf 9224047651573859532808)) (node (node (lf 303139) (lf 91264028819492) (lf 303139) (lf 303139)) (lf 1794203) (lf 3408225) (lf 91268860657676)) (node (node (lf 1378133375302656034) (lf 9224434977634488516646) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 1957999) (lf 1134996726765027356) (lf 9002758783581515202574))) (node (node (node (lf 918820095555379332) (lf 4563812372) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1564861) (lf 9224480053213180903534) (lf 1564861) (lf 1564861)) (lf 140204511772910) (lf 9395511308)) (node (node (lf 48929945329673) (lf 9224434968838395494422) (lf 48929945329673) (lf 48929945329673)) (lf 61028331806735) (lf 3457325) (lf 9127362568)) (node (node (lf 100067236438178) (lf 108856349179940) (lf 100067236438178) (lf 100067236438178)) (lf 1135026967093543068) (lf 3285391) (lf 693632409685622798)) (node (node (lf 65424633258023) (lf 15838576708) (lf 65424633258023) (lf 65424633258023)) (lf 16577896691) (lf 1135001675037114412) (lf 1107963581577969678))) (node (node (node (lf 113810124972175) (lf 1107996566926999572) (lf 113810124972175) (lf 113810124972175)) (lf 12027664488512367419458) (lf 3293443) (lf 13288128545)) (node (node (lf 10404368998033204142090) (lf 9076545766473557393434) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 14698586259) (lf 3440961) (lf 1125974681821151240)) (node (node (lf 59927477723173) (lf 1126008766681628708) (lf 59927477723173) (lf 59927477723173)) (lf 16711983305) (lf 3473785) (lf 82472901722126)) (node (node (lf 8120639543) (lf 130857722298476) (lf 8120639543) (lf 8120639543)) (lf 2023543) (lf 1135009371618508858) (lf 9224281842053018107918))))) (node (node (node (node (node (lf 1335443) (lf 9003083042754686468110) (lf 1335443) (lf 1335443)) (node (lf 16711622839) (lf 135255903092846) (lf 16711622839) (lf 16711622839)) (lf 1684415537855774774) (lf 1080976071694614604)) (node (node (lf 113261375783055) (lf 1126030756914511892) (lf 113261375783055) (lf 113261375783055)) (lf 13826064583) (lf 3514795) (lf 16375513121)) (node (node (lf 981871590655615122) (lf 129752707727386) (lf 981871590655615122) (lf 981871590655615122)) (lf 133055538446548) (lf 3178821) (lf 9002920909869565952008)) (node (node (lf 129754184654988) (lf 1071986461069115428) (lf 129754184654988) (lf 129754184654988)) (lf 136355549839560) (lf 3244411) (lf 8707538820807587446798))) (node (node (node (lf 110512261177481) (lf 1071941381091704852) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094124077) (lf 1126030756914511922) (lf 4094124077) (lf 4094124077)) (lf 2056315) (lf 7896017195049270280216)) (node (node (lf 1243022086335823893) (lf 1107967979624366102) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 50033081294923) (lf 3293461) (lf 675614712372822024)) (node (node (lf 105014032031895) (lf 9002902905366661087258) (lf 105014032031895) (lf 105014032031895)) (lf 16577650887) (lf 3244363) (lf 82472767504396)) (node (node (lf 7583703057) (lf 91264028917798) (lf 7583703057) (lf 7583703057)) (lf 68727060930637) (lf 774708755769425936) (lf 891790796242845710))) (node (node (node (lf 42333143965709) (lf 1071947978161569812) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819325111) (lf 9076861042636729712710) (lf 12819325111) (lf 12819325111)) (lf 14020102025499227553852) (lf 7896161325630509187124)) (node (node (lf 118209782210711) (lf 1062931982679687190) (lf 118209782210711) (lf 118209782210711)) (lf 59928551710789) (lf 3195173) (lf 8781343808202534502408)) (node (node (lf 1315075283132653602) (lf 1125991174495322148) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 16846119067) (lf 3539297) (lf 129751768203276)) (node (node (lf 64324987412517) (lf 9224471006431507546150) (lf 64324987412517) (lf 64324987412517)) (lf 140203907735759) (lf 1134993975838007326) (lf 111060204470286))) (node (node (node (lf 25839664226315) (lf 137447141163028) (lf 25839664226315) (lf 25839664226315)) (lf 1515697) (lf 1056893) (lf 270356)) (node (node (lf 12349284488) (lf 84665751076890) (lf 12349284488) (lf 12349284488)) (lf 61029271330831) (lf 3277107) (lf 134149546344456)) (node (node (lf 10920724719606218145800) (lf 108856349327396) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12987084340326780502048) (lf 3277173) (lf 78069889138702)) (node (node (lf 101717107859607) (lf 111063962566726) (lf 101717107859607) (lf 101717107859607)) (lf 2056435) (lf 918833290969448500) (lf 1098956382189158414)))) (node (node (node (node (lf 1122313) (lf 9224480000436622770190) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 137455463252086) (lf 1531963) (lf 1531963)) (lf 136905775308983) (lf 1144034160575987779)) (node (node (lf 26939175854089) (lf 693636810550755350) (lf 26939175854089) (lf 26939175854089)) (lf 44535120453701) (lf 3227913) (lf 1107996566926999585)) (node (node (lf 15944730714125) (lf 137449289236506) (lf 15944730714125) (lf 15944730714125)) (lf 133055538446482) (lf 3342661) (lf 9003074032256896827400)) (node (node (lf 11142328850567662002190) (lf 1099009158747635748) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 136355549610152) (lf 3391869) (lf 9224047654872394416142))) (node (node (node (lf 900812294652502148) (lf 294932) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12685107373) (lf 1126008766681628740) (lf 12685107373) (lf 12685107373)) (lf 68727731871803) (lf 7896017198347805163550)) (node (node (lf 1237015) (lf 9002758787979561713686) (lf 1237015) (lf 1237015)) (lf 50033081278475) (lf 3277079) (lf 74770146295816)) (node (node (lf 104464276209814) (lf 9003074042152501477402) (lf 104464276209814) (lf 104464276209814)) (lf 5973385289) (lf 3391821) (lf 8781343810401557757964)) (node (node (lf 16174686383) (lf 909818389160558630) (lf 16174686383) (lf 16174686383)) (lf 13429788193594314407980) (lf 774708756306296856) (lf 1098956382188896270))) (node (node (node (lf 9887797121271134789642) (lf 13288128532) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12819292335) (lf 9224471026222716846154) (lf 12819292335) (lf 12819292335)) (lf 16980484285) (lf 9298113875234985246772)) (node (node (lf 963870386419851410) (lf 1107967979624628246) (lf 963870386419851410) (lf 963870386419851410)) (lf 59928551661581) (lf 3326245) (lf 74771354386440)) (node (node (lf 1324083581899038754) (lf 13556596772) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1794205) (lf 3260771) (lf 137448349712396)) (node (node (lf 16376070325) (lf 15838576690) (lf 16376070325) (lf 16376070325)) (lf 139654084812974) (lf 837764099630121004) (lf 135249460641806))) (node (node (node (lf 43432789794827) (lf 135247849619476) (lf 43432789794827) (lf 43432789794827)) (lf 614467) (lf 3187075) (lf 10066599958)) (node (node (lf 50029859676187) (lf 1098962979258662938) (lf 50029859676187) (lf 50029859676187)) (lf 131405532684431) (lf 3522871) (lf 1062924286098292744)) (node (node (lf 12416524455) (lf 134148203773988) (lf 12416524455) (lf 12416524455)) (lf 1990819) (lf 3252619) (lf 1071934784021889038)) (node (node (lf 135801968320663) (lf 135253218738246) (lf 135801968320663) (lf 135801968320663)) (lf 68727329169461) (lf 1080962877555081268) (lf 8707754993589701623822)))) (node (node (node (node (lf 1188989885655154697) (lf 909809593067159572) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11585104751533025091610) (lf 137447141310514) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1117028513516011702) (lf 6715326490739862650896)) (node (node (lf 96766755192968) (lf 9224065673668950442006) (lf 96766755192968) (lf 96766755192968)) (lf 48933166948361) (lf 3244301) (lf 639585915219591176)) (node (node (lf 10537361549) (lf 1071941381091901466) (lf 10537361549) (lf 10537361549)) (lf 1531287650886656068) (lf 3260743) (lf 9224443968341068857352)) (node (node (lf 131404458746023) (lf 11140628518) (lf 131404458746023) (lf 131404458746023)) (lf 8255299691) (lf 3539325) (lf 693632411296284686))) (node (node (node (lf 5033271307) (lf 111055640756244) (lf 5033271307) (lf 5033271307)) (node (lf 16980091061) (lf 1071986461069115460) (lf 16980091061) (lf 16980091061)) (lf 13946297033705294348346) (lf 6863008549512073887796)) (node (node (lf 47832447049751) (lf 111060741341206) (lf 47832447049751) (lf 47832447049751)) (lf 99740291233316286277107722) (lf 3244315) (lf 82472499068936)) (node (node (lf 270365) (lf 9224443978236673507354) (lf 270365) (lf 270365)) (lf 67626072629275) (lf 3490135) (lf 76969169682444)) (node (node (lf 16174686353) (lf 9002920926362240368678) (lf 16174686353) (lf 16174686353)) (lf 1135039063399366860) (lf 810737553593761820) (lf 7305658328797149446158))) (node (node (node (lf 112711552868493) (lf 16375513108) (lf 112711552868493) (lf 112711552868493)) (node (lf 17114325167) (lf 9224480052113669275756) (lf 17114325167) (lf 17114325167)) (lf 115457138711704186634616894) (lf 9372081014206750490710)) (node (node (lf 48929945346069) (lf 9076707893861119770646) (lf 48929945346069) (lf 48929945346069)) (lf 130305886871693) (lf 3309863) (lf 91268592222216)) (node (node (lf 819750800968704162) (lf 16509747236) (lf 819750800968704162) (lf 819750800968704162)) (lf 2072781) (lf 3244397) (lf 1125976880844406796)) (node (node (lf 34638307680295) (lf 16778215474) (lf 34638307680295) (lf 34638307680295)) (lf 13577380161132188794928) (lf 954857689941966892) (lf 1062927584633176078))) (node (node (node (lf 9961593097067841052682) (lf 1098987168514752532) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 1459212463857246274) (lf 3252619) (lf 11141128230)) (node (node (lf 50029859659787) (lf 747682205102555162) (lf 50029859659787) (lf 50029859659787)) (lf 7583965201) (lf 3350935) (lf 909801896486141960)) (node (node (lf 26941055082509) (lf 1062958370958917668) (lf 26941055082509) (lf 26941055082509)) (lf 16443613413) (lf 3408249) (lf 5682272792713718054926)) (node (node (lf 1107989974220062870) (lf 134153975529546) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 9298276040563618513108) (lf 918834390481076278) (lf 8707773007988211138574)))) (node (node (node (node (lf 92918464454789) (lf 84665750994964) (lf 92918464454789) (lf 92918464454789)) (node (lf 137451705696443) (lf 1107996566926999602) (lf 137451705696443) (lf 137451705696443)) (lf 13872528070710259286072) (lf 6641539518842936737816)) (node (node (lf 1269907) (lf 82467935780886) (lf 1269907) (lf 1269907)) (lf 12101460473106039095304) (lf 3490065) (lf 8707502788712033533960)) (node (node (lf 34636696870935) (lf 1062934181703090202) (lf 34636696870935) (lf 34636696870935)) (lf 65426915254343) (lf 3424585) (lf 5682236762817187397644)) (node (node (lf 1071961176731410574) (lf 130853024677926) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 62129722712109) (lf 3506559) (lf 747675606019506190))) (node (node (node (lf 1155085) (lf 11140382740) (lf 1155085) (lf 1155085)) (node (lf 4228341807) (lf 1126030756914511940) (lf 4228341807) (lf 4228341807)) (lf 1135045111048782010) (lf 9371765743541136310324)) (node (node (lf 1252047979033116695) (lf 135249997512726) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 13826097355) (lf 3490077) (lf 693629111821877256)) (node (node (lf 319523) (lf 909818389160312868) (lf 319523) (lf 319523)) (lf 16846119115) (lf 3440993) (lf 9395650572)) (node (node (lf 1378133375436873762) (lf 9003083055948826001446) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 69826572574799) (lf 1144003926019784732) (lf 9076545759876487626766))) (node (node (node (lf 918828891648401540) (lf 108856349179924) (lf 918828891648401540) (lf 918828891648401540)) (lf 1564857) (lf 140204511772862) (lf 9396297740)) (node (node (lf 84628054252200188107210760) (lf 9224443976037650251798) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 61028197556295) (lf 3359023) (lf 108860778528776)) (node (node (lf 1384489) (lf 111055640870948) (lf 1384489) (lf 1384489)) (lf 6376087583) (lf 3309935) (lf 78067741655054)) (node (node (lf 65424633258007) (lf 15972810820) (lf 65424633258007) (lf 65424633258007)) (lf 16846332147) (lf 1144008871808360492) (lf 1125977980355887118))) (node (node (node (lf 113811198713999) (lf 1126010965704917012) (lf 113811198713999) (lf 113811198713999)) (lf 1468216364308684866) (lf 3318163) (lf 13556596769)) (node (node (lf 10404369013426501148682) (lf 10335174682) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 16309248215) (lf 3473729) (lf 7453376393276635529224)) (node (node (lf 59926403915789) (lf 1071967769371164708) (lf 59926403915789) (lf 59926403915789)) (lf 16711983273) (lf 3506553) (lf 675618012786769934)) (node (node (lf 3825639465) (lf 134156257230956) (lf 3825639465) (lf 3825639465)) (lf 66528440148023) (lf 1135009369000796218) (lf 8781713106670514438158))))))
set_option maxRecDepth 524288 in
private def p23114 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29de15a852714ed2c6e28c82809633064c58bc16b02b12c5608b810696270f7c2bf4b1183be2c12291c28b05120b6c1468522961f05940a34b0d85be0a0a585c1e114bd2c2655d80be960f0b6c08d80888b3b12142ce4a8b84de0b1c54544f389e613ea582c1c703752c0e049802c9603074c57fc15f02b52bf606980bd095e11e257dc47d15f313a40dd4af782ba05640948203840607ca10dc21904352bd60e481ba8437086c1344af38a7a138a578c2e114dd2bbe149828087a7114c1e9455b8ab60a1a550c1d302b92a3e18e82db05152a260af815890bf06640ac4591838a15ba2c2c15f005d160e0468a7d092e01322bdc1c70adf06ec549814a8a470ad429182728acf2ab42b2c56d0809158622083d50759120627084808abb0b1c13b455b85b60ad22abc1bb095b12b405e455185960ad22a2c1bf09d614b229dc2c704e514de170828285eb0504544429985ea0a62232c46710bd09de1358276884311a4210441f88d2107a088c1370221044e09b811288af119422b427584d609d2139c26b04e5051e09e814684fb09b413e428184da0a020a4c13d0291037e09c80de888b119c222444988ce1122223c467088d0ad613782b4856f09bc15b42b384de0aca15cc26f057113de2a28536800313dc00044eb89ee13aa259c4f7096512a627b84a8893313dc24c449389ee124a25dc53b097512c629d84b0894f14ec25344918a761242270c56109c113762b084dc8a6b15ec29a451f8af6147a297c5910a5d13ce2c884f28a8315742b344b98aba12e2252c55d094914fe2b78556892f15bc24b448d8b0a123229ec5830ac90da62a8836886cf15041b345018a7e0d9a27fc53d06cd096e280825a890313fc12d400189020002090c1350241150e0a08a8e837b05040de4151827e05420a7c13f029d0a0e1368282824704d409144fd872e156a048c13b01210f5e23583d689b704f45504159828605620adc14302b505760a1815c82af050c0ab416782ce096c27e857b09b5140e12d83670a86140a27cc4f904b5141612d85050a052bb6177828a95b7026c092810a94c70e6c1c989f28ab70e4450141a186d2298c2ad419d833a09840d04a8d858e2a322cdc39715b5127e136849e89bf166c26f4aeb94d6131a24fc13f093d162e04e81f28a5710e42c5852a8b0f0e5c22a858695d3002c5664ae794d61392572c323050511d601c847495c70d1416145718aba15c20a5c13d029516262ae8588837f05040df427f84da09fa569c13d15a52b861c8854e954b29a428a454d872e110c552843715621532534c56f0ab5152e2a58aa48b0f10e45348586950b0504542415384da04fc0a94ad582822b5256fc09b024a033a537c26d14dd2b76268815095b711541e24aaf824a02222acc5850ab1154e2a9836894ef153453b449d827e2aba23ac11d00f6000423a849c95b306c404a4a9d818204ca42fc22b088d030e0618563840a039214cc32f04e20a6226cc1c70396217a07dc001153a03ea24fc4d902a1069e2b18545093d02460d382f7012129960ba80628b030f742bfc37506e113be2ca84bf8a8a12fa25ec2eb0585122604e83e114c907962c081e5091213ba077c13701de0d7c25e8110896b15fc2a284b48983166c2604ad7880e13942b6c5850ad92b5610a8a8495a709dc563814895a3141c13b45498a920da2545c36915160ad22bec57d0a4315842904acf80160022566c09b00112b2e53c851087af069c17b83d6959315dc2c7c5910b1d2b1e266850d8a761432562c37707c20dc2561c0250011141e1b485070b061522560c26f00760ad2289c125020d122e2c1848a82a713440a944d989b2144c1404abf86520a2a55ec09f00112a860e5814a8af308c412382688a8f0f7c1b844fb89f6096a2a1c4890a8d12b655084ac890b12142bc44bd86ce12f42c8853c8a6316442984487890e150c1b345998b36166255dc585095912de2b784b695730f8c1b84ab786e60dc255ac39510a5162e29d858a956715bc24e44f18b3613c222cc46508b10ebe233846b075d2ac62b785868aab160c2aa4aaf89a2053a556c54b06d12aae193841689ab1354257c55d095d146629d8518953b11d425b448389061362289c4830a3511ce239826d0a260a0a24dc58509352a6609f8a9d02a5139e09f81dd15322a5223dc4e708f611e623c80008a4f15bc2934aa984ee11be283846f08db11b40004aa78a0e160c2714a95827e2a52552c39106d1133e24184ce94e70004539814a8943160c2504aa3827e2a8a268c36909a216142a54aa3831a054a550c58509c92a7e09f81dd150b0da454281be953b134423984e5037d2a6e08780ac9533054c54bca6109c92a560ee81be8a9f153c1b44a9389c613162c184c495232a3c5428368951f071c0de44958b061252546c26f072a11da545ca630a4d2a260e48a8786d206f4542c54f1507157427344758ade11d2540c093010d29ee53d82b894ff14ec2954477856e149c23b8a7d88ea000253dca690a4d149653585248a47148c53cc5830a0d29de137836894eb054c536ca6d09a111fe1b4855108fb11fc23e800094e713142c1846c94e3043c0274a6f8506144c536c47308e311c40004a6b8b0a144a534c47714cf15341b44a6586520c3a531c56f0a9929862c284d094bf04fc0a941b9828206e20ddc1410375) (q (ReplayFast.packedGroup 6 0x1dac3e48315062204f413583950a9e2a0c2778765038e2e5c3be4c71872a31be1638b9898db0e543b64c6183b62e4a1d2c1c7074731ac1d082770a1e142c26785410746052a1d0c3a50742052c63083f498d704f4135854f0aa62e642a084cf07ea0eac0a54c6984d61e7c3d487ab027e0e541b4850d18b21572633cc0f0aa531960e5876298bb04f43e38c5d0f91318e1cd87d098c315042654c5d84d60e54568c2c715a1316e3ea82c70fad3136626839b07261fda626c7fd072a2012620cc4d18821f123fac7f507261fba626cc490f9a0dcc3d08bd51896316c0e38c4d062a1d8a626c26b189a317415f4c5f862a1d9262ec2db06d6153c2a983690a82133c28c83f302920a0c13f841d02be0c741468413078e0e3a62dcbd504d61f6c3ef87d718a6153c2a08bf90ec9316618a875e98af0c543b0441b837e10e40e984530835315614981651749314e3ef83930fad31461e5841a989f0d2c1614c4d858a0b5c5cc8c4b8fa20e4c3e44c4985aa2ee2623c2e916d131163e887c507260ba45b487c898870d0c60d4c4185d22ffa61fc315039609ac2a785531732129426782c5187b02b426d810d14c930ee13b8bad05052e4e0a08b928acf05042b3446f84d611ba578c03b15e12a4609e8a9095170e545454c398282304261bc13d15c130d609e847c95a709ac5694c0f84da303a223c229088d2e6e0058b9a95cb09b457244ff866613fa5e0c03d1781031e12880c69867096422f4c31841a0392617c335063a0c3a105c20b01c930b613b82c5058215743d4438987b20e22615c149038e07143b8419383260572614c3230501134e53484d2984f07bc0ae452f84ce09940e644ff8402107a0aac15503350b4627f852f05a12a5e54b8150984b2a6c250846c98470f641e74c2187ca0c9c1874c1f85da0b0a60ec455080d306e16b82c098330dd4211838697ef0e4c5fb4c17872a11fa29ac3e706e114062808535064930560a1815b06e20dfc20a452b873200f410a8337178211542954563813a000c0b8815b0ac600ba609c34317720d4418340c7818e04ba608c0390001303e09f8000981b07bc5ed4c0b827a136c0e5836907470e8c1fa4c0987ba2df254eca9d0182097c0724c0788f2129454180ad01e606f2602c1870ba5144e001851298070f9c5da4c0184e60aa413f4bff864e0a2a5fec3910a912e661358b9897f705fc0a34bf5851a2fd25fcc443062a072c1fa4621838a18825fbc44316492fd60af838c888b08ac2224bf386ea108c1c64bf188f606fa051ca79098a09d4051814897df09ac23e418985420a1a0c3c18704ca062215ac39905692fb617582be97d70bb415f4be9862a09d40558be78952143a5f2c1eb02b92c761498b1c97c7094c22f4be188860fd25efc2c500952f761628bd097b706640ae4bd984ea2f5e18a884a82af057c0ab44dd89ba13d25eac13d028225225e9c4930a1d2f461498272979f034c00d4b2186862c825e6c17102b12f2e12880c702652f2618a8274978f02fc14184b38966146a5e2c00314d6123453082810036054418e80d11787074c0664bc187360cdc15c4a7b84de29ea5b6c13f03b62db2207c40f03ed13be04e832b07ca0c2a223c049075604442778446977f094c208845e977b08340734bbb87020dc25dcc34305812ede1ec83d0976b0d2c1a8830c9767018c02e81b1012d0ee61ec83b884470b5415f422189362aec03d8a8f017d05be0b781e902b50746110825d0445073e0e88263039d2ec65418542975f0b6c1614bad858a0b6c15f4bab806611f25d4c50d0ad12e9e27581bc974b09d45d1cac702912e86135847e97332e6413b4b9f800a0dc25cec09f068e041a5cdc09300552e6609e850695bb04fc56e4b9783b606ea03cc49b00f12e562628148834306842cd4b938a9e2e4654181ba89a304fc2688aa2971f09b423f4b8b85062e2c2884b8d868a0b025c5ca7904ed2e261ca8a76970f0c4413a4b8582860dc22b3c1df0acd2e0e0058abc97030f941b84b25964a0eca5bfc1cb029111de137847696fb0ddc1b84b7b85d20f325bcc4cf02952dde0f9815a96eb0b141394b738b1210e21ebc03908f9069e1cb8552818b0314097409187ae069c0484051820a01440414b7183b62a122c1c0330b052dbe2638a6102a12db6536815096d7124c28d4b6985ae0afa5b3cacb04fd2c7613f8b1d0a212d960b7815a96c706bc1ed4b6184aa04c25afc3e7068e027c1864b5d851a0e2a202c41d08092a860c58aa0856b0b7c15a4499893214b2595c2c716552d6e188833506192d660e9815a809f013c24b8a7c96af07740a84b55813a23225a9c1e102a12d4618e8b4f86220c2a5a6c31d06220c1a5a5c347013e2c825a4c1df037d2cfe1918b3e965f09bc5974b4783ba06ea5a2c15f029d2d0e0d983da9683046c05f4b3f83c2101a59ec2a116052cee18a855c96730c741444b37863a0a0a59ac3110ab92cc61948b309667143413b4b3186762c82597ca7d08de149c2ad4aa7954e09da103c3e706760c320fbc207084907d60fb825f03e90c7e148831f05012cb60c58a5e96570adc19a830d062209da594c1e114be101c1e9c18b07a5156e146855a964f0cd418e8b2082e705cc2124b258aaa1522591c353087d2c861f3830e963f05bc0ac4b1d94f209ca237c46f04e5079e0b781e702b5) (ReplayFast.packedGroup 6 0x198c3fb41f384d606ec5c984e907260e5428687b30f520d0c6164121863a04840f983fd07420dac0ad815d182a05ac12b819e88b31e2c3c38415872231aa1d0c771063a09ac1b581d307422ed417982bf0fda1f545c9866307221fda1fecbd504d61e9c3d587ad07220da428c8b0d17161ea20f9cbd504d60ef40f9877107420dfe1b5815b02be0dfc0a48415098a116c625854887431dc4135836b03a62f2c061841107420be41a9869f08761f546268b928743104431686250ca20d9422c412186562f54135809f06020bec0b7812d01ca0e842ce87710c9218b43128121188618ec62480b1100d04861af83fd081e104422c864d0ca213fc12285750b32130422b8121072e03dc23f459d84d61eac61687ad0a1a0e441b443a1865605bc072809f025a0bec180800317aa0ef40f987710c9218b4312835f08b2056c31d815f01622b4c3c58c7b0f0e0e8461f445987fa103c208864d0ca213fc122859d08b107ce3d587910f4506be14281af166502460ba877102b20e041b5809118e607cc030861d835a025a0f9c34f06aa0c1a048c17502b607dc0ac824f065207cc1338b33050e06241bc809700c20d541ad864f0c8a192c30e83ab01211dc66328771038a1f6a599c285071e0f241ed47f5829230ac63287da8b1f08bc030438186d60c9c144828b06fa0e0420b841302b207b41e5846118920bc22bbc1bb0ade13a41d58b328ad30ff463281d30ad20fd41f98c450fea06ec2b780ab015a13a427f850d0aee09dc2c783ab08c9311e0a48b919722132a621c36b02b605741bf841504ae11820d7c1af071d15a62b4856b0a1a13ac6214c45894a129c28584e9188709dc0dd8c5a8feb1db43b28af30ed51e463d7836b0ebe07243c887a90aba143c28584eb0a8206ec1fa83f303a6110c20e87f50f651e463af87af039231243d9844307ea15a42b5850d09d630b40de8345042a1e42620c50f1817133c27587bc95e71574163850f15e62b4a5acc1c70f792bfe0ad837f082d2bce27587b68fab1f5463887d6900f1e1463887868ff32bcc1fa47f588b610523f8c4cd09d21ef60a487b782be2d640dd479f95fe05223b4cc73054205c40ac815b16c6103c1c7476182e200ba147c26b06d60a3c3cf831118821edc09e87610f7a201c3fc83990a9e0da42a985710a3229fc3b487f118be0c74193832910161e2c0f087f3183a1e745af880c8ed30e6418882df161a09fc18e82710fea0c1a3b0c3151886315c3b08315027a0c44135836b0a9e2a0c62283270652302c3ad8b110ec91d8618a87610ed2310e3b783990ed51da618a813d062209ac1b5876f0a9e0da45418519188a0c743b48b0d0ed531063db8c77188231646238315100e0e441cb880118862032623cc470ede0d0c1c88c1b0ed9316609e831104d60dac6368771100e153c2b88c8318b20c2a641c31d064e0ca4405878b03c23074624880c98db04f4188826b06d60c543b7854f150615c4622831d064e0ca43b9875b03c230746248774988331dc6248c41188e0c5440383971019311e3b783970ee9310609e831104d60dac62083690a32311c62fc30b0ee2316604e87db0f1607146304c478fe20c7414182db190931161858c7b172e1d92620c311062a0dac6208c7b06720c32620c26b027a153c5418b9718bd1ffe0b2801a8f6f31643d7479f851e1ffc3db879e8fdb1fb463887ee98071ff463888048f3f09ac3cf87ad0f5204fc1cc83690a1a0dcc2ae87aa8fff0a3c3d08c8b18921ffc1c8839706e620123ffc80907261ffa594c29304e91ffe1b987fe8f0713340a4469f86920d4416042d18886085421b428f8f9a1e841688c0306d631041478c0b18ee1e0c18883150d3e31ec18583290eb51a7e1b5876b04d6320c185830d063a0cd434f837318d91a7e0f0813d04d60db42a783690aa615c453f848316520dcc16d869f058e0aca601c7a105a21eda34fc13d09061fcc0a8879902ca2e0c34f47f5866a0aca3f9c03d00011ede3e38c7106e61f22168c28f05a2321c3c1c7f1062a1da2168c28f0f423104168831d0f8a0ba414542d18f6e1fcc16887f105d2311c16182bf10020d0c162880d07262e62168cc8b0f060ba46238abf05860afc16282770a1229842b68b290f0e0e4c168478398061e0c04e837318f21fd2601c0af03c232346478c450582306c60187f4991f0bec0fa84d90c7931161a18c44991b07d426c863a99172e641628c8986720b023f9c7f305d2088a3dbc7b7190f0ba4642c2c306960afa147c7a1188231d41474c6d98da1daa641c13d013e1d943b5875d172e00f423d4c81891614441404c7b813a1d6a605c80b062a1dca147c373051d2b2e5b38274851f1f341478c5c8cc704f413581bb09ca13a4535850d08fa0a0c1558276851f302c18f828e86430a4c13a8acb05010c7e6248c4a85a30d0c3c7428f854a04f41358369173214642868c3b063e09d4190828f18ca31ac332866305a1302e135880318f60e4c4078bb9058a09dc287850b0a1a302c3b94c7b98f631aa63fcc710f8d31f63fd8c71100531ee0e587729817133c2a08c0a98f3300c5dc4b8b84d630ec1b483930f660d0c5dc82c3058a0b6c5c54c3b8a32143461d4c7798ae1ef263ac763062a1f32639c2a105112e5e0e38b9698830dcc6204c69838e0522620c7cd188231a43da8c5d062a))) (q (ReplayFast.packedGroup 6 0x22342ce881c80b725540018857117a1b9c0e2805a87471b1c04f809d0746027c0a0826d11ca20bc01c83d7062a07242748aa9037a0b1410a8bb912b10e8e3b081c7028209b41d1803907ae11e426684e9094a1c5c3d3c83f172e204a1d1c81d062a0e8c3c3c373120d1d860e3814100061fc4253850d07ae207418a862504ea02ac360828d01a21d82363c37512aa027404f83750d8e050442b890b117a26840e287868d8f027c1ba814110ae1b1c485479196de1bba3c3c1db07ae2be23c1c0f108d9016e14980d317a21424287848d0952133c00b80a70296022c086817500b51c6e26b8a5e8e2f0c543878aa88e2b0e4423f470f858a0952386c31503960e8a378c3150745048e18a81cb02451bbe0e281488dab076c368c1650d932dbc0a446c787ae190235fc03908fd1aae0e288528d4f243c1c98906805b057c045802c8cc70e4c56a43d784da0f5a323c37506e628e2320c1c50fe118c61ba89e08c5f13a4266894b06ea07144f087b716fd18ae58484e480f7047403d454d86ea21b22a5c26d1821141e06880bc80f7126c55d807b154202fa23dc0d101550bd61c889d081eb2d9c5e8405f86ea11ec136862d00be1b7417a8bd506e603d450a8a39013e2ee4491886d0c8e290a07ac373057e0bb4160833517aa027c5dc81cf0c560d3403f807d01ea071c283854b123e28ec1cb86408a970e442a48b93098a074c0a4815d02ca265a283ca3f146e191449040f597aa284c5088a1710ba24441c884430a9a072c23f80f50c610bd602f826d057e0bb44b6864f12de256c1c8809f177223a44198973042a0bd2168c315105d017e15f82db04da0dcc1688507052609fc56585110916131402f854b057e0b6c149827f0a22122c28c8acb04da2f54315808b00fe006400b815f02b218bc42480d3013a22ba317c31506d20e44422454b857e0bb4315808b00fe00640af8159137e0c544234507857e0bb45ea854b0a0e198c15f862b00fe18bc35a870f013e2ee40e286c90c8a1c6a317c0030c5e30fc04e86a68cc70e441cb8bb90e2518be0e38003187e2e4c0e981db02ba1aaa283c6f30dde0e4428386ae8a972f5438a86f10e1a027c5dc81c70d8e191438b42d1857e0bb4160833504da18bc1688293057e0b6c13f851114f2122c535826d17aa18ac04580170a96034c312809d1149152e2a588388ca7259418a883085a32f5436986cd0da22b8404f8bb90722162435f82d10da919460e5859d81a61672317c98f12c6261c5dc82fd039e20ec4c8834d03920c54317464f86e625aa02fc00302ca2c3c02f801888f70dd423d464d83be2b5a02ac0030c5601545d9464b83de056a323c1c50c8b08541c98a868c830854548463d87222e4a316c62d08f51636275858c8c5f110c327462d85aa024c315c00309860b02313cc350f0518961498bc88417024c001820a8c3f0a4c13f459d85262fa22ccc25d04c215de0c2845884172e6c105802c8aeb072c18a80ab0ad32f9c13b4507827a000c61f44c985262b2a261c34f00b91306149816501a62f445e9801a80bf05d4045805e84ab000c0e58c3c810b024c540808504aa04ba242c1b1030911ee01f80910f85015602a834f0581116602d835900bd103e01e8794835f06240b8815902b6103c0d7442186520a2220ac3950a0d0ff600182a1005d0ece11981848743318c3e3438197522fe21bfc15f02910d963e383950f910c7e2218436851f052c1d9853f099102460e78c750121099e28d828082d70984133816b16ed080e0ae820302b107ce0b8815a82db091c0b6409186e6024205bc4cf03162a240a4409186d602dc14782450702024462e87af0ebe1eac3d187790f6207240ef81f281230dcc05b828f0f420c7c0484245813a0ca410040918ee22f5413585531732133c16287f50296057c048416f8f8e0e643e5416d8492057205ac1bb016a02aa095c45b087504860b6815a81cb143c13a40b38c7a18ac0598622818711ec0de40b7851e0dcc06140b1816e18bc05886268187030c3d080e50241048e1c98c6a816f02dc05a861e82431dc41b58201013a04843f68c7d100e1f5463f832303be0e82072c12306d6080404e816f01ca2bfc1b58201013a074c0f687710f9609ac04f812b048a1f5463f8b9307321fda122c7710f96116462482450d3e1894059862c848b1dc432383530ee2194c12287ef0fae30ec57c42458ee215dc3ed8c5318d50806185819386920c3a091c77117aa09ac1bf81d302421f5463f8b9310021fdc1cd856882431a7c1b58339060d030e1358bd50242064c1fe87710f960cb404e81e7084a030c0ad815d02be05c40a48ad301ce131416280c90a922d841c88399171a1fda061c7710f960cb404e80af063a0dac0e98bcb018607ac231812305f20d441a98b15058210ec3f68c7d0faa31fc3fb8c030f320b7c29541238f96193431686250ca208041998365048a048c26184850842107c22a84150fde1f5c4028c4907410ff65ea826b0f5e1d7c3d587a30f5a2b841c881c90a820da41fa850d088615743d98c490f51064e0908bd504d61e843b883fd065a02740f3819302b605740af8171032e052407384c5019215245b08c4b04d2086408a834702110ff63b8836b065a02745da83fd05f20b0462e43fd861a0ce419d834d067a2efc601864f0ca210ac0e886408743) (q (ReplayFast.packedGroup 6 0x1cd225dc4bb037d2e2e01e890696ef0e644fe4b6f827a2e825b3cbd500012cee1cc8368923324641bb891483430e5c0d04b3386ea242c2ba8b7f01a2034c0af83fd0d812c260e58b7f0156057c06880d307fa1b8238fc0910e3d2c0601689ca95c302443904ad784d60b3c0198aa895ab0e544284827990e209a568c09300b92b2e09e8b2e835f06bc6394ac9807211ba549c26b15512a261638395165d03fe25c80fe8443062c1104a8780762cba51dc2d5058128e6016894c818f2bb40cc8bdb05de031c0444a2380721c52508c05f0f41263e0ed8aa29313017c3e54987842a27c24b9c375134125b61ba8a04923f0dd44f648e7805a240a3a9c25308c11c3e0ef8c1c8b0705fc2c1405f97da0bac627404d97aa2e3a016c04d005a017c1b98960809b25cc48f802d009a017c136854d06e60c5409e809f122a00f43fa847908da2aa43a984a5098a1c3a026c05f0099016e04e889c805b017c4b68bd5005a257c04f805b11cd25ce02f89c892db017c48f813d00b620ea4b5c1cb10c1247e02f802d1399227e04e889a9113027c04e88888c5f027444f405f8c5e252c02f862f0a6524461ca87318282154c5c984cf0e61205604e88128c63027440a4533813a22ca02fc533122218c4317814104da191c48f803d08fa017a48fc62f0c620dcc04f891e92cb0dcc43541b9899a13a40a48b010371211642289f28c6305041368631038e24441ca89650aa62e4c26781d312d61bbc3f9815f02b621224b5c911072a09b40a085530fe620c24b2c26d18c1258e0b8885e925f0e444fa46318c5e18c2488c62f005a276a299c62f10991406290853289ff0dd4518436186c2140225ac1370272029a06fc4ff096a037a475c09f009d1c9604f87249123027440b4823813e208a412c09f104921964a8837712a9217604e88b89073027c04e88908d8f027c483462f86e6217441c862f0d8e219418a88eb122224ae04e88a2922300f40e4814104da1fcc23e846d0ad613a425083f507e606ec0de80ad0156077c10a84ff15921192475c09f11d91b1e42e88390c5e050413688a5062a027c04e8787117200f42368aa908fa128426282c504aa1b1a457c0ad01e206f2452c37513fd21961ba898890bb18bc0168828907318bc41c484586ee27da41cc37310a520a61b989f2903f0dcc1ba88808de30dd44aa462f828218bc378805b807a016a3f7c52d05691cde16785698ad22a6a378c737005a253c0e386f110a11cde01682d08e632c04377472b96762072317c141005a09b43178731013e23ac3958395006e11fa398c62f013e1cc439b881d062a31c239bc1c7005a1fba398c81f0e6e00dc1ba8730903f00b4482462f828200b4136862f013e23ac1ca837511de206c18a8ad08c5f027c317809f028200b40018905072a30fc40e47ef8de2208a3d5c37510511cde01687250282016a392c3751255194e0e2885085a30dd44fb405b84da305a016c2d1005a016c32980350e69194e04f802d11c90b46168802d12950b461688bd5005a016c136873706e60dd44b086530fdd0b461b98bd50e4a09b423684a1013e00b416888ed10720dd44c483150f550b465ea872504da0004287802d059e09dc1ba82d1005a2552392c02d00b61cd22a6c37306ea288a016c725013a027c2a6802d04da22cc446885d10251c9604e802d06ea22f22a6c05b005a027439344db89b6212a016c02d1392027c016813d00b609b4392854d0d8e11f43dbc035120115362a681c5027a191c0bf8a73006a0dd44914725805a1eda027c37306ea24ba016c13d04da013c3928845013e00b4253850d08fa00d4020881e805b09b4266883b006a2174016804d86e6218a016c13d04da11b453c8a7d092e000c167817f08de2f440268147051a00b435740418396010242ec3150fe9212604f88f2908b013c0e38725027a016c136809f0d8e129c286847d006a010440e46c786e61b1a020c315015a010413b4725908a0dcc02d804f0ea61c34392484586e6013c0e3805b0e8e1bc439146c7838e13a45cb86c69077027c47f4831813e2072027c831107604f41368375013e0dcc48c8865144600d408782cf02fe013a41dc37506e620c409e826d013e215c0e2890b006a29cc0bf89fe9063016c1ba874a900f212c402c1cb13a51fde0e58a228feb00d409e81cb18491fbe1678aa88fdb22c404d88fe89b705fc26d47db8942138a3eac1b501291ede02d87408f57072454d47a7952606f23c1c1c70fe11d860e381c510ad1c5e01a847c8d8f13343f8814b0ca326740bf873c8c5f0dd448543a3893601da02dc3a300b6272225dc0ff097613a22cec4e903790e8e1d1814100b60dd4136836b13c21f0c04f809d120222cc426862d03921b74069805f094e12c423e80a7015603ac18880bb01720c7419181d303b60c1c4f1899706862f6c621405f929613a4317805e8747016c1ba814113c2027c04e8901116621344a583d70c8213a402fcb97132d016e02f809d00b60dd442588b113a618b44a486510db5017e5ea809f00b60dd4136884b13a623fc18a803907ae2aa423c84cd058a129412a894880b70dd41d1805f0c5a0b1404f809d00b61b1c44d882f0d9607242ce46c7838e050413686c70e2e0c5413b850f14f212a427580ad0f06150a38bc1c70d5a2f44287850d09d61fc43d346c78d82) (ReplayFast.packedGroup 6 0x22ea12ac001113d03c6000809d116d035e04e881881ab027402f878d12261e3a020c26b027e2aa2000c2550082027c06a88e5105e2544432894906ee0c540e481cf01ae000401e8bd504d61fcc603850f04ea0a34078828881af035404f804111ca20bc432894903b6035a06ac0d5053e000206ac0d5053f2f5404f80410c7a239206ac09f008209ac06a40d797aa09ac18a81c915ea13942748abb094e143423e80ad04ea03ac1468b39017d03565ea88e5129e25245088c870072254c23e84d7131d02d60ed8afa80f7076c5f840018002010449d400184aa000402080d50f4201045ea809f04d6035c2a6831511ca253c4a48039190a072423e847108f20b6c274807b094a02d206bc04110c9000612a809f008215342b483e9062a000447280d50f46072439b8b8e81ab017c4a740018ad22f5404f8041005a1a544a481c9062a09ac554847900020b342528a830a82143c05581bb07e609d406a80d701a6077c20f857d053d1a5601c88e48ad30104378454d808220ba12ac041147108860e48b92809f072c18a856880831534020804f044200f412a86d88ad30b242b4422184421b0c2a68041009e1cac34a8255862a09ac3fa82548d2b1e6c3d54255862a072c09e826b000611f4000846d1552133428784a1058a2dfc13a80ab04aa057c14680d101a61a52395c76500be2182110c54d0082013c09e826b182200e428782210db204f4135846d094211f4266800303960c543fa8b7f155209d4055815f02ca0b1414680d104aa1a5601786948443088436cc0411095088609e826b0a9a00e423684a108fa13342388c110a1e04743618041009e000c0e5831516fe09d4055815f051a03440698221005e1b62361c0411601153641d8041809e0fa409e826b00821534361872b172e13a43b4847c8e571b0c02780410a9a0fa43958769807200d401e8ae100be20a2395c04f0082071c09e826b08fa1fc41b9899c8d87010404f87868c932e2c494454d805a0b461b989e881e30c0417d864880ab0c5454d4041809e071c1f4813d04d6000c16880550082076c5cb857b09d2138c0bf847d098a2b840a4805f02be0594078803d0e8a2cf437040f1813e207448282c716650106027805505a20fa40e3809f0082153401a803d15c2017c4cd88510fe20c542538b09015a132c0788bb08a9b0b4409e8a8905a201542a681c7027a09ac4cd847d0fe11536135805f0ec619043da404180aa0b441ce81c70a9a129c286891900821cac361471f862a2072361c3e910461b0c38ac315096d01061f482a500be208c020871e8d871b0c0d788f88c5b0b1c1ca879680ab0b4409e826b0f3201545cb84e509d2298423e898f0072027c4848c87120901561688799038e04f41358055007211f427487f1037a2c444cd89a3042a0c9c47389a480ab01941f4839d038e09ac04f862d006623cc482872d190e0b543b480548c5b04f423e854d8fe223ca25bc0d301550b460e383e9027a09ac01682d1096e076c5cb857b09d2138c0bf847d098a1d0c0a4809f02ca240c36f803d0c5a279a25bc2d1038e0fa401684b713321fc442784a70a1a0c542ae87370156279c3a180d30c5a1b7a25bc02d096d0b460e3813d04d600b42a6847d05a213a45cb454d807212de04f890285a304f4016847d0fe22662027c2d10a9a013c1688715096e1eae01e89cc896f12dc09e8a890e2a0b444e64715896e1c54168879b80be1f0238ac71505a2153238ac4b705a21e644e684b7027a09ac027803905a2321c38a89d0896f2c04168c04f0f361eac25b803d00720b4402f881e896f1eac25b881f00be209c422c3731149209e09e8a8905a1207e1ba87cc896f04f4135847d09ae00042878471157629f425b87ab03b60dac08e898f017202fc4b6831d05120a2c14682e904ea0b441888799060e207c19a80a101f91e6e3cd89110f36013c3d588eb01d2209c02f80c7150e0ddc48b88450732281248bc917124d2a1e493804f01d21eac475879b104e031c02f826b0e6226265bb89f2926700f44f949278f36207a413c7c906ee1f323cdc04f0f5623ac4b980e9124e1e6c41380c7122e24be1ca892e904f249c3cd88270f8d1e6e1358c870f362622493c927126600f44284933827a2a24428492780be1d8a48cc13d17dd245e135873092270c9c47348eb827a09ac01c811d08da11c426288eb103e1bbc0af8221122326741bb89a091d700e409e826b08da1314238811d11d61bbc0af89730443056c0ac81d3044123ae3cc803910a204f41358c870e2a2152320c13d08fa19023d5c02d123d1c9601e8395058e2b2a31ec2c7072a00f4597404f809e027c47f88eb03b618f41ca87ab038a09ac5c9463d805a24440ed826b0e4a1eac0e2863d06ea321c499491186ea249a473c36b1825212626686ee8f2f143453f855b8ab609ca027c849013e013c3cb809f103a209c47f4731838a1cc2413c1c504d624423ccc13d072a0b1c54347979092027c3cb837712151e5e47f88e70f2e09ac41380330f3224123cdc1c517cd1e6640e8c870d8e07141358be7038a09ac39787310726312449b47978f32244c02f87968f33208c1358905038a017c3cc8c8717ce1e6a411c82300be1d72413c13d08fa209c32089131232321c38a8916904f20944118715104d2f9e1c88730977f2dfc4254b8f8122)))) (q (q (ReplayFast.packedGroup 6 0xeec328429780560dbc003831b06190a560a18995005e24ea0c9c1d1043e092c08340ef86de001c5da402f838a20fa015c143132e050c4d08b55028624ec4ca89a100560a340e382750a1e142c26784eb0a82052c1fa80ef0a8600bc17c84410286265449d89a1038e0dbc107843f134a10bc0e785ec81df11040ba814306de001c1b6830d069618141dd83ab133900be1b7800703260dbc003830a8057073c0a18995127626840e3899700562d542f5402b828600ac36b8995127626840e381cf0bca00140178999050e265c14b82950cee0d541a983510d3e0d242db85f30bce266c2f6822b05921cf40778bb300ba01f42e1402f828624ec01586d7132a26840e381cf0bca0a4c4cb402b8286265c0e78143127626844ca81c706de001c5ae85eb0326050c4ca893b1342071c0e78b5d0bd600141b682f90bda15d4015802f02be052456984cb058a150416083f31336107416482c7054e0e1c39e899d0bd2024c1ec82f08aeb050c4ca893b1342071c2f5836f000e0014068883f01560d545da869f0aea12944cd84cb0592052c532873c96bb050c5aa89a0882b105429d4b55862a20fa5a0cba304e520ee4ef818d132d04fe09f803310752cf6019873496770c745a0449f8526059424f4583838a1d8a09ec13d0b05024601f8090967309bc59d4b3384da11f23f9c26f0fe5014600180509267050c55c4301854a0c02324c9330c9115a61ba856896570e545bb4b0982862e0a207c03b081d0e261b983889607002c5814b01872a2caa1efcc4706ef0714427414187be0ddc5c240d5828203522a3c3770a8d2bee01c87b495c30a841c64acb82862c4a05ac14101692a6e0a1800891cf0bac1454895912a239a544c3d9070d239e5358a6104fe239c0a744f189e2085a543c41d071902a609b8139015129d609a8139017129b61768bb6901320241cc87fc94730724417456987ba108c1fb431f87260c7a21bca830b1206f42b48436944f0e4c4f44a2393e228461cd89e6931f27c41cb89ea92db26141cb897e925b1154219430186020e6c49b49298736296a3a8c03b00661d42493c3990736289a48cc0370e59245e0da80968e6f0f7421187369227321c4e64911873222ea47ec39913a123e61cd88c08b1b0f641c544398b1a10e2475c3111535239e0af8b5c914b12345e740e5862a039238bc26b0e2d227e0e6820907ed20661cb8818912b0f541e1489387b20f42432c1dd154520ee5368aa29057034c05e4769934a0e5c4cf4733872e1baa397c7db03751cae1a683b68d2b27ec1cb89f48c8b298c501407b828201ea31ec21514050c0e39783970e650c061cc839712590bd60a0883a85d3001c55c41b1872e23020d3c1a707360e5c46941a791b20e6446f40c783620eca061c001018e0ba406181a7060604f413582f50aa60da42868c110f820bac14383010515031e0618303027a069c31e89cc8187027418181a71056071409e800104d6001c0618c870a6a031c3958a830c8a30dc50440c7800e000406185350606321c0d3882b038a04f41358c0b0c8a154c1c88a088187000444980c7013a0c0c0d3882b038a04f4135872b09c613ac262855b0dde052c4cd80c302fe05943a286950dc11cae0de81bb042a23040ed89a4818f0c0c41581c5027a09ac60587690606069c41581c51816156c074813d000209ac06388930185156e1ca855a818727ec3e382150072030a2adc50f0a5a156a0d3c09f11fe00040038535013a027c0d3882b060604f4135872b0aa60e4c487472b912a22320d3c30310560714395813d000209ac0038c0b013e14d4174890f034e2422395c09f11fe0c0c415809f000209ac432872b1126227a36cc1df0db1227e0e2890d120a243c0ef839b172522560e284eb0376076c4794893800e14d2432c09d079521865c886ee9077302c2a94769925e154a180c28d06021da2415c84b06060004003826b06e220c41f383e1027a216c3b08644904f027c41548238072047440f847881ff00e408e80ff08f1207e25780be9033153c3cdc57118391e6601d87b487f30f741fc4797872628223b4cb7505790fe621183f88e632f4c5e746958542082a181c69507260e441ca8bd5013e0004003837107ce0c0c182828905160a343b482e905820bac39889368ed3001c000837107ce27ea174c00705d20a2c3b2c30306e11d4e17781888ab70b1c01e855a8d2b252400380010a6a09ac39586948e6f105c3a9841288c7093423143d185de06641e846bf827e1afa398c2c515922022395c00700022e02291c3950a451c961ca89fa8a470b1c01e85228db322540ed88fc8ad311042b4469597aa154c275809f12ae1a5447246c3851a2dd234ac57d1692227a2bec21512b115a60e083fa81ab076c53a4001813a000202dc1c912f5000602d8001005a22d202dc569013a0354000805b06e6231a02dc0d50002016c09e826b0afa231402f8c870efe288c5aa457d8e4a016e00080d500b515a606a80010fd911865ea8c1081ab027406a80010797027c446425587961182078c09d013e224a06ac373013a035400088b881ab035401e81411511035606a800106e6217206ac0d50002205206ac0f101aa00041358c8704aa0a7c1c887310a9b027445540d581e20504000826b190e09540e2829f072219142a98b931872077406a429f813a) (q (ReplayFast.packedGroup 6 0x3041d385db036e02541ed40c18182277416489cf140627cc10a8341120d030619f8a630e490286063844d005617740e685b5045608b42e78b370bae174c1b683bb000a018c1ae836f039e0fdc10483e902c6109c21e84450b26165428f84bf0222044c0768747014217041d3852f0b5e176c1ed8c3101ce03041c183c7001e17642e885d504f60a620b1c1630e8d00ae116836d018e11341dd8005039a018c59b835d005616f430485fd00921d1c022833f02c730fc3a740458e820b1c3a2402b845a0db4063844d077600140e68063039e0fa40e082290b7216ec2fc85bf008a11243a38a030b2e04dc1148467005625444e78177042614140b181d5188d01162df822d0b7217e40e685bb166e11340e78005018e018c1b683bb085608a4233836f07ee001c1d4860702f201140bf85a9129225642ba821511ca108c082812908bd05e62fc874f16f616ec09b800700561cd439f8179042a08cc0888105097e30cc12d840d03aa17da2dfc1cd166e113419d835c8b730db4063844d077600140e68063166e0d741d585b9067e1c943a345b987562cdc22681cd000a031c031836d07760d741168a030b721d1c392834111da08544e7442b86de10f42df842a8b731bcc2dc442b8bf2182c2158a030e9e05fc4ac45bf87561bcc2df85b90856280a116c22d089a2cdc1b7836d113e073a0e6c36f089a2cdc1b681cf07ee08240e64c3f8e821cfc16382150e8a0d043964b7b84261cfa04ac5d3008e0b3c16585a7012a2fac4ed48ed846623b2546c0f3121511361a68a8c84671cb40bf8906808b011402385d2818f073c119835706b61134063423384662cdc1b7836d113d060e1b68187076e06cc0c14b3786922a32063c187000a01740638062951b001c0cb81ce94c70b3c16589da8e4b27cc16489dc8de701243a346d3819630fc06746cd824a032a11ac4b701a608d235ac007005a0dc2357c1070462087a26aca5f09aa02fa268c39709a11aa635786cd0da6072435446af8d6a1bcc0e586ae8d6b071c0e286b48c8b11341fd43bf87ce2ada1d6ca630e4a191218fc37312a2252c1d682c7129e0cd413586f106860d144ac88e50726153c2c4831f0afa25221d6c3bf129e0eb44ac8335151a00f41a388e4951b0dcc4a88a8d12950efe1d6834312b10eb619a83ad129e0dcc4a88393129609ac1df836914fe0aca219c7f30ab50eb6378837312a2110c19a8b37129a315c4ab837312a20e4c4a5826b0a92153c2aa8589075a10cc1ea845308aa2dec4a94b3786e625441c9836b1296000413583bf06d21464286827706222cda1dfc2db06e625443788393088615242a785550b120eb421983d508a60efc1e68952966f2cdc1854c5787ca0c9c62c8c57061d316619383e518a6315e000894a98a70d241854aff83de2bfa627c26b189309dc622ca790a91310e0928adf019630fe10280e6987b0e6453d4c3b85c22b02616c47d09d22d22615c32716952e861378ba0984b0d0c1614c1787ce0c1a4c4c92f131130561c8836898270e4c1b44c11866e03fa603c11d08aa17225d0c2db17412fa60af818b17d1300e2678552892f012c24b8a7c97fb2d9c2874bf7838e311a597c2c7165d154601b83950aa103ae075847c97e300d423e4bef891611b25f6c16502912fa6136814f17cf11f426b471b88fa1c6a5eaca6b15592be623e8af890c30714430426784da099a239c47309c92f4e0b2862697632ec42a14bb384d62ec623e84e884cf2d9c1334ba197420ae25d5c32314dd2e8e13f8b670a352e862938a7c97230cd453d4b8f85c209fa554c26b062a2aa25c4cbd517552a365ea8a8c882b2f5420a481997aa206238bcbd50e2d2e0e5ea8c6696ef2f545d0482397aa208a56bcbd515ad2ce65ea8b3895932f545644a7397aa29ca1ebcbd507ad152e5ea854a95532f545544b3397aa2cca3f9cbd50fe52dd65ea8bf6964b2f54592447f97aa11fa578cbd515e12d8e5ea8bfc94f72f5453d4b5d97aa2e220d0cbd5034111de5ea84768b0f2f542c34b2f97aa2cba53bcbd514ed2a2e5ea8a8a95fb2f5457e447197aa11c2236cbd508d929f65ea8a7c88f32f5423c455397aa154a2a7cbd50a9d15265ea854894cf2f54533436997aa0da2556cbd5155911d65ea847494df2f5453740fb97aa03ea5aac2e505052d0e5ea8bee81ff2f5407f4a93852611ba095c3e3025511be5ea846e88fb2f5423e441f97aa2a4a0f2c1e5083d10b65ea850f0a161434275854106d206f421683f4896712cc1404a8985ca0f120b4c16903220562228c4510cef0d340cb424984922f922c5c1b501311266184830707ca162a11ac6770945073611a81cc856f0adc24c804a8e5f1cbc33c866714cb0714339472f83a619e43338139026e1cbc0534677957602e2328c4a10151065e18d84408167065c5f240b1816202ca1e4c3c916c50ed61da8b428bd304bc04145c3844a07fc27c407d80fa04b22bac1b70129028e24581650146006a220c3e106190e1e0dd84e514d630a2153c37315110a5e1b983d906a60eda015c297069200aa14ac53b133900ae14b833902860a5c015833d11e500ae0a1899b06da0dbc14b83350056265415389a5073608541a6843709960a52153c33b052d0a5614a8297028624ec1a7834b054d0be601b82c9056d0a9e0a58143127600141b6817500c6) (ReplayFast.packedGroup 6 0x9b41ed866f08ae0c742064457889a196439783db0cde012c32e826d027604d422b82db14de11c45d1832309360a34344807707ca19845cd8c31082d115e5718c2508ae19c2226c67b04da04e409d829308b50f6e33d804b0cba09b409c813b07d61964149801707b6124416d8b69182a1a0a1f5c04b0cba0af604e82b7801603f60028008809719ec1368137027604d41f5831d056e19c423c846d14de12e424a82db01fa012c19a82c505920af433f440d827204d420642b784da0adc1888484856f027c33d826d16be1a2c15b84410d0e199c18a844c87d719ec24b831107d619c404f8b5f06120adc34543eb8cf219ec1368137027611941f5867e856f04dc09d8335068a19fc164839b056d125e1368485889a199a22bc68b08ae19e21d5c26d027604d41d54465826e04ec22b846d0d1612545ef8bb888b72fbc00b4457826e04d410a80fa889b19442364449806a002404f8670888f0d14184436d86da00b40044445827204ec25a8017091a128a21ec0cd177a105a217c13902760a4c640801688571bbc33c440d88e22aec05d4401891612aa1f5c2c9092d0f6e09c813b002e2dac30f43cf872a1b8a1e6cabb0a0d06560ca8be4870f077c1c3424d858e09321e3caa505050eee01d8b3287570e8c23843a980060e0a1d3c39706d10e761f28383864e080217ec31b13fe217418882fb139e214c0e482fd13d20e0c4ce81db068231cc371438385fa27a418d89ff139e0bec144828d10a607244ee895118822f2217ec31b13fe0bf442e831113ba09b442989cf03921b1c04f83830a1e2f243128277051a1b8c1628563133a02d41608648870709ac25484eb115e2d9a1aec1c50f790d060dd87db096d0cfe5728ae716910b2e1ac810680ff01fc30e42ab85c60e641648ac080d701ac0a7428f859e05fc1474133820e04cc0844299863a09c65a7827484cb0e6c506425b852605945a042598a32143413f8bad04e5095e1b5832b15fd09361708b5c84970fcc29e854884770dac1a282398d3e0c32035c06b003108ce1b58200845f0d0c186422d95ca0c8c28b85710e1d04be12c812e81e70d8c079422b88b60f3a114c25d04ca067a10ec25708bd083601e81cd806a1d120e0c03d036f0cdc1cd8a7a836705940c9c1dd0f2104ce1258132830b144c56641798462163a0b1c20d084903ce200845681df25344f4817f0e8503b61ec83cc81830ca434f8308814b19345a440a196e6153a031c3730b19017646588a7038e2382024c26f155a29ac5c182ab04fd011e14980a2808b071442c402b84de11fa002c005008a011c18d836f000e00ac1a6830c80570dbc015836d07f600140228047929228e44aa4005808a00ac060800506b20d3c2f382c112960b1c4a740058056011400285eb105e01744a54005809200ac1a48005008d0176024804500560dbc1b68311062a0fec4aa404986de001c1a683530619001601583550b6e0d441a485f306da00141ce80a10775001601583550b6e0d442f38045000a01742e680630756012439c405d800a061c1178192808b03b40528163073a00ac1ab834d00ba179c16081870b9a05fc02240ed814a00ac1b7800701da2ed42f340ed805602942f98163073a0dbc1b683a7075617bc2e681b3030a08e4117804706920fec2f580ef04e217941c185f107d603b2077c9e108860cec4f240a581de0294015836f06da06dc3b040ef81de02940e28163073a0d5c02e81790e4503be05281c501de0d5c1a682c110a103be05281c500560dbc1b688510d3e0fec3b040a5814a03bc0e08357039903be07780a501e607361a682c1139903ce01585e702c60e741b7836d0be60e9c1d585ef0b9a06cc0c28239045e03cc1a483fb0bd627245eb89d2814b058c1ce802b014a03bc2f381cd0596173439f83ab00ba17ca0e6c39d030e00ac1b7836d0bce017416385f3074e17bc0d98185047208bc079834907f62854221833b142d03ce2f185b70be60dbc00385ed021210fc079842f123902960b181cd014a1cfc0bcc39d02fe0b2c60240a5839a058c1ce805d109605e4052405d800a0d6c031805d04761212052c1cd06da058c015836f000e212c1fd81cb142a0b1c30280a50b760d3c18641cd80560dbc1b6835706a2212c1fd88048383212c0e5802b06de0db44e981b786360fea0c9c48500b9060e63789c882c7058c060818306361d820c1c1630182212c0bcc1cb0636274a0b1c0c102c605e43b0880682f300ac1b7836d0c89058e35589ce8223071c4ff40c1805604441b7800706da058c060867707f5058e01581110bd60dbc003830d06760cf40e885e302260c5440e885b042a212a089c9c913ca08544804111805600141b6835106a60d541a485e70b6e011c05085cd0776018c37940478bda16dc2f9836f000e178c21f804681830dbc00389ff176a03b41868355018103b64e9802b06760cf40e88a0d121608542f140c1805616dc003836d06a60d241dd85ed0142178c0848a8c81430dbc11780c10876093405040c7818e07143fb40c790c6071c44040a1843a03a405040c1800e064a050c02b0bce17cc11584270432111c23285cd0b2a060c25f803f0221025611988e48057001c015836f1769011e079842f0212243a015c1cd089a031c59b800506da0d7403183bb045a00ac2e985dd0b6a173c05080470b4e))) (q (ReplayFast.packedGroup 6 0x1bc38d42558906303c0368a5e84a70574628828a839f0b4c160417d914a131a00dcbef0035047e01a84ec81d709bc01d864080fb077403e40e3838a1e9c37740db86e60dd40d740d997b6217c0e9815f10c102f660186ee816315641e140a7872a01fe01e802a800f09bc23e8b388003001c0008532800f000400389c880fb2a5c582402d83ba1b42008c26f072a154a003c001005a2764053809f06ea00041b58007017a0df45dd82a101b2004418e8327050a0a7464281c7160a139455d86dd10562084434826f007a2be2008c001014e02f4150836b06fa001c5dd80d9015e038c1bc8375039e004432386f910da0714069856f037616c431484eb073e154a008c0db0516000405380bd05420dac1be80071776036405780e306ea073c04f81c7188e01fc0fa8623016201f430d80110db901fe1b58001017a0df40038bbb01b2029c150857b02ea0a2c1b9800302b201fc22c8741000205fc4ee40db8516000405380bd05420dac1be80071776036405780e306ea073c20b841304a6036c0ac825506760c1c18889e1038e1b741a0884c81b70dd400080db01d61be443680d302ca1882075c1c70002088c62340db8002265a06cc1d303b6077c0ad8aab136102f60008289064e02f40ef89e2817b029c000837505120c7419380eb053a071c17d81cf013e2c142728abb079a259435888210cda19ac05e80bf0af6311c06c80db002a047c0d2817d09f6190c2988318879b2c142728abb000220ac36e429d8df2290443680d303be07142ab40eb85120bec19380a706ea073c0578373000206bc0fa83cd07fa003c000802d038e18ec31c80eb065e0c64280829c879b076c23b40eb85120c7458283cd10c1029e1ba81cf013e0004016800312ce25bc4748833039213c449e81db15ea13942748abb14c2029c144831d064e12b405e89710d9e03442c28b52814f129c41980af05421b3c07180d30b6202e407580a689e300041ba896f1066072404f88e9005a259c0e780af06e60dac00381af0d9e038c06985b1095a0a2c14482db1776056c0ac81d303162be423a803d0f4a017c4b444ad81a60c74193897103be12b457a44ed82fe29ca1fec375000200b4516886d18e60714430831d03760f360af84e5079a0ff226cc479094a12da25fc03b08f90f162af83c4897320ec3e14419858e15741398311051a10621c7cb5703ba057c201841d071d12d60028546818b0944062438d8e5a1cfc10a874e835b0024025828a835306a40d68458819f07bc06742a388460dd4151838c8183027406044ab84da2e8a20ac26f082910ae136842a8947026c621449784de3042247c0af0db1121e1cb892c845f0f9c117424381361b32079c24301e5121604e8b3087f30bbc14343a987ca0ea211dc09f04750026004867c87bb09b45c1423788460f741ba83f7046e0fe2013c027122d11de0ef89b088cb07143d6445b8332022222bc17f161d11360bf87c881bf076c0ee80de8893016c50c84d912b9111627884f880b7016c0e281c710ed016e02d883488732e84145442f806a1c9a215c2e5072e2f5414144198ad2158460c440d8ff206f21f5cb1b015107b61358ba283d307b40f4826887b710e45a443c787ca0c3a1d5c26b05260b7c5d1436f812617a215fc037059229da157c625158e2dfa0aac1ab049e055213bc3c70b3509c661485190151078e243850309da070c0f1422382ca1b7209cc03708ed04de254856a826b00dc015412f800607bc21e4101812e01fc0da815881ab0f9412240a984da0da203bc7330dc9012e004867d065219bc18e8139026a02ec03b84aa8013002432c867b0526199c33c8a6508890026025800905b602a40018007013e027422486710cba00e404286608153002416d804b015219c406a8ae30cfd035616d80a90ce2035409d803700760abc32e8661012616ac56740d5826e04ec09a83450cfe00dc01d865d0cc2024c56785a50202168a054c035007a1974111867e8013199c33c80d5009609b409c813701521984004800b0cba19cc01a8037038a19c433f80a7068a31e42528c1f0d161a141cb854e8153012c1368033007600e432e867f0ce231e41a2868b18361a0c1c983690a32129c14180a9063a0afa004c0d5009619ec09c813700120dbc33981c5014e128c2528a6b0996142c13f82830856052c146831d02be0c2c58183110cba010c13b40d581aa19d4397804b027204ec09a8003000e027c04e84490ce219bc33c865d0072076c3308bc701260c7419186150c2e1a24618812f0831035639781f280ef12843338673096a071433c404b80ee012c1d586608097113432c80d5051a012c32e826d1606057c339847d0cce212433c4077889a196439780d503e619d414680770cfe012c32e82db05c219845408be9160503561368bfd07b629ac13f83db14d6113432c872f00ee19fc025865d0cf609b416d82e105be19843428bdb150219d40c58281063a09c404e866f01aa19e2138cacf06de09c21edc26d08e109f61498c0104fa0ae418e833504ea0afe188830880ef19ec09c813b026a0f6c342840d0cde0fac32c8293002e123c55982bf05b60bb403b8660857f04e433d813b0526005c246850917ba0afa206c42f04da1034191868907ca1ad434f830a885f09b418e842f081a19ba217c31d0cf60fac217865887b7) (q (ReplayFast.packedGroup 6 0xdcc2e9401380261162002c0050a8d006e009801a8bab004c313411f8026047a26cc01309b1174e0028b808ba300145be43a780260e9a2e7c0131859028600980a089a3004c2684185800a06122e6c01315f1172e0098c128b93004c5d8442d802610b22e3c01317e117160098b8881ff004c07f40b5802602d22e0c01316e104fe009813e8b7f004c40c407b802601ea2dec013104516ee00986be827b004c09e422180260882230c01308c116e600986628b6f004c53945b580261fd22d9c013187116c60098b748b5f004c59245ad80262d8a2d5c01316d916a60028ae88b4f001455b45a5802630da2b3c0130acd068600981a08b0f004c2c345a3800a2af22d0c0131869165e0098afc8b2b00145614593800a2b32238c01308e111b6009846c8b1f004c53e4479802611e22a9c0130aa5153e009854e8a93004c2a4458d8026299a1b4c01306d116160098aac8b03004c5b34475802611d207dc01301f515fe0098a848abf004c54f4041859201021b8c00506e10efe2c08906853315fc17588e5077e04ec3c3890512020e541f18903000a000448588ff038e149414c855f0e590a76009829c85330a4c14c8bec877f0bac00283bf07c6241c4808581864e030c6298c208aff119c175457b8ab22252199c00506ea2ae206fc33301bd15d60af8a8682e7004c5e9406380c605cc15343b58ada0ed22b5cbe318450bae175890c8ad305d4039c0630d8601ca2b1c2c7187515861cd8395126114d6149841489db057c27644038316100a23ec01308f90bae17585348abf2b3c36045358a6a23ca229c013152110760c5815f0807308c1c48453083a100a29ac53512090ec6481890702a20b1c0af816504e630ec360828d0f2a0e2c58183d5012a0ec229ac8e50a6a14cc2abc39b121d14d60ee88fe8a67004c47f826b172514c619483568a4b0b2409c8b5b17311016122888c876b10141da451d9202239427885070a390bae48682eb11e5147e1ca890685330a6426642eb920a2394278850711fe241c48581dd0a3e0baa290c2c9083d147e5418b048a3b241c485870d1039144e0b284bc8a072d8406444fb8f36145a27cc17109db0a840314147828e05d403944c7802605640ad818b03a606845478818897f07dc1c444bd80262b7224ec013059e3122244c0050afd095e00283e504ae0dc223fc013188a189217ac01305e902f600981650179119e002858088cb004c5c94429898a1e7a1afc01306bd0ed65358a6105022fd40a8424b8026092a1b3caef15d62fb21afcbd515dd0d660098be715450d5e1f0809d18a612221a0c315068102de0098397034202dc2a9432f86220c5e19a82c085ef0cec0cb42eb80260e542a742d5800a3022160c329013a0c2215fc1dd03b6235a15dc4650edd0a6e16f82be850b1abc085426f82ca1aea136c013093909ae0e2881c847308543ca422987ca08e20a1c143158906d64e7863d120d06ae23f801384de09ac4ed833900260b020cec229043d055610a81bc8277001429a40d38e12034c43e40538676305a018c34b06a20c22009c26f04d6004c4ed401f836a014c00f8098802700c4009828b097d01a622a83da80af21d443c844310ed00c625f82bb0062109c643801306a20c24183809f07ca11740ce403185aa004c15d835906a20bac13583090182305c04f88d10fd61d5c4388925025a1492009c26b097e321c4ef80130a3e09ac018845513c900c625f826b064e278a009c26b04da004c4ec851f190e0c9c22e40138356055428f826b04da16842ef83570c26004c30883b5190e28bc2218a2d07c215fa009c26b04da27641a5851f02aa177c1ab861308ce01a42e581ab04d609b425e860f00ae16b409d82f705860a14301869f0026183414d832f0a3a14842988367062e0d7c22185c90dfa2a7401841558356055413582d50e8105561358154835709ac28189dc82ab05fc4a5406980d212fc194826b116501a625f832704d6278c28f826b13ca144c25f851f08ba02bc276805f0672001451d85470faa067c0aa8068833f14cc5c6406989da0ce40cb851f08ba02bc281812d09f2067c22a85c90b5a1784034844d030e177a0cfc0af025a140c1358a3712421f94221811d098e0d4c2e3419d84d60b041ab811303a218042ff84290bf5055613581ab02aa067c0ce816d022618042fa81df09f5151e00087648a670d6409945138a2613b2297c8d50e0e034c43d4525823a1492200c82b08022f3a292c10f0b65135664384d48a3f00142768c79000214d2289c26b04da321c4ec4507800a2c4a281c4ed0a030ce40e744fb942e115450944f984d6248c51e8a43180e1f9a278c005077d13b6137826b13b513561938462898f09ac11781d10226171225fc26b04da2762015c39500550ad615a8525161909562968254895b085442d447784d63114139444d8e4211343d044598736154a119c00104650a66000836b0a32143414c828087fb297c16d83fc882f09bc25f441386e61d1a1fec18b155d0c660008318879b0d5408443c3863a2b7a1dcc0d101910e7e04f8c7886fb0d1c6104379800a2ae218cc3270465079611e81fd03c90bee14981ec853b00041b58a7d16ce149c12ac50f1601015e02b8ad880e70dcc1dc407185ae2faa037c26d00de135405f8bc7095e01c423c406f84da095428d828300e6) (ReplayFast.packedGroup 6 0x213c578853d863a2d2a0c4c5810a5a062416d85510a5f13c442944ff89fe1f020c1c39516be0c440c144ff89e20dec01d802b139d0f3e29e854886f717f44e6404f8c4e013a199c2df1879001e01e800684cf0a4c2c082670a1e0c745a78b288447169c1b2405b8bfa1f1a027c33300b6088c01e847d009e13c43f183950151013e01e83e70bb6141c278876d100204ec02780910e8d0cce111803d00b60f9c19987e10ece1f4c0e280b5048a1e02199c22300b61f1427884330f91088e2fe805b0f8d034e2ed89e081731b742ed86e280b7016c2ff80b905c200e41f38c0f08fa0dec28d852d0a1e13341ca85a702762114069816504fa2dfc43540d3879e0dea05cc05b0bfe00e41f385fd181e11c423e851b091a298426685070b4e04ec05c86f710d20ccc27f40b980d61acc382870d0e0d016e2ff803907ce17f406985b308f211f454184cd0172016c27882450a0e04ec33b839d0bf219e42ed8b971481016e01c83e70a0e169c02d81730dea176c38040b9807211f42668479150612bc1f38223048a141c1ce861b023a076c5cb852f0171088e43986ff02ca2dfc2838a4481a717fc2fe80d30cd6272c01c847d099a13c42ff83e70446141c09d839d0bf2176c43786210df517e6422888306661c42111c03908e2298427885ff0bf222cc1118b528bf300e42388a6107ce176c5b7860d0bf21b8a335c3e7048a272a199c16516fd034e4f383e7048a00e43358333023a11e42578201063a0c9c06980ba86670f9c122881711ae1ae4199817303962352335c039116e11c45308b5302ca1b822ffc6710cd617fa33cc5a711b6176c467467788f22a0c0ee8011160a19ce422813a8cd700e423c8a8307ce19ac170837b072a19dc339846709e218345cb89fe8cef11e454183e70a0e169c3b08b47140119ae335803908f22a0c33b8647172e0c74639850713d919de1f380390c1a06aa335c03908f22a0c2d983e7048a19cc33584f10a0e031c5a38a468ceb07142e6461b902e186c46b46718bfe17f433886730a0e00e423c8a83116e2e5c4fb467387ce0cac1004671807219be428861b13f119b643289f88bff17fc2fe803907ce2734170837b072a198e2d389ce8c1b0e542d388b88bff17f401c85810cc60f9c4e5824509e231cc18e83270bfe095430645ff940217fc45c466b84aa2762333c9c90bb6273a331c3e713ce0914639831d064e22dc2ff89f88cc30e542b1456982be15a232ec9db0e1a214232cc50713ed19461cc8b6e8c9b05fc1678a7110a1191e0ed85bc89ab0f9c1b8800109a919164818643990e2422255cbad095519064a6863d990e254a31dc29304b118e615b86ca8c530f9c35a4627800204ea311cc1b05ae130a310c16516fe290230ec6db02ca0aba30dc1c50c2f07742e6461587ce1ad463c4613972e2782308c34307ce2ee430882c280d7059430f829300d5184616282db083e2d34537460f864617fa306c9e30bfe22ca305c03500721c82304c1c702e5181e00680fc8c0b00e41ac435186a20cb402945b5862a16d226ac22f16420f9c1a184d48c070774300c1c70b9913561a9843f09aa10ea2ffc1e10b7917f609d800118f117ee10785868bf305945a945f7844e11122f8c3990be114960ef85248beb088447745f3831a166a051c2930c3e028c2884561859200dc2b0459d8b3a187a2f8c2df06f5155e3b082f48aab077c2bf451f83be0f460e38464879317bc485419183222c5a1c5c1c7054316843f841af82e22f340d782a103120dd41e4838a870b0fe41e8838510bd13661ca8b2e885711f427444198bda20c2175c2eb0bb224142ab88e5076323fc2f6881c86ff0b842158a7b063a0cd41e342eb86fe0bac480437b94de2c9c53d42eb91ca241417583e50b4e0ec2115c37b04550ec628f85490aaa0da428683e5120e240c20c83b112161c3441842eb87ca169c1ce832705d620e44128c73122a0714362805317160c4426c45ef8aa6133c2a78a8316b117b60e282f48bd700ec0d54559838e177a1bfc90106fe147447285d90ab224322f4c3e10bb5156648285570bd6243c481890701520b1c2c285190a1a29fc2ac8bd1187617a4360879512c624222f5c905121e155c48180a90026161428c84cf0ab223fc2f489090286242c0e3814902be12fc0ad45e985be166c30f818b179a1b022f3c2df17550dfe1bf890c8bcb05c4570437f86fe2402299cb490b4213a2227c47d0ae50dfe28e88e506fe113a244c0c30bb5113e482840511fe243c483890b0886071c38f83f4880b0f84244437f91ca176428e8905080a0dfc485890911fe071c449840f089e177c446437f8aae154c267890f121623fc26381c706fd101648283e10aae101429981df11fd15962b285848bc700ec2ed43bb877602a22f0c39916ed113e58c83d906e6079c059809d065209a4018844f076d177e0ef85cc8bbb2ecc5a443f58aba2ea41fa45d9853223ca2ceca6b0b09163e293858e8a8f11f42ce4525838a119214cc29912010ec629a852485d7030c1ce42998a8e0a641d882ea8ac3303c3f743bf94f215221d8c90511ca0efc48183e50ac216142a4858d14c229e42aa8527120e0b1c6388bd1062213bc2928001076222340ed88fe8a4b14942ec45db8b0209522ecc6c1056e1cb21dfc3e5077d175e1f2839d00020dc22a3c2eb08b3))))) (q (q (q (ReplayFast.packedGroup 6 0xa9e0308994839711b453c8311083e1574162831282d7072c18a80ac828f0e6c1cc89c280c30a941d2806105d504c61cd8069866e01a2059c46101860952030c3a500c20ca41458c73013a051c05981310da5051e15282f080c300f41d282cd00c20f941f081f7028e1f3c3e0877d0ab21f320a3c03d02d6113c23182a707120a340af8ac9082e0b14266814682d705ac1cd83b8859b25242be89590f42125c44d406180c2065e0008b8482d700f41be83b9063a0cdc21c4061807a0e7403087d10f9e1f0c3e0877d012f08542ee406184020c741ce816b074a0df416685a7012e2ed42278375032e0c6c1a7834d07f60ecc0308606889f00f4231844f13ae0e2c506444f807a113c23084970ab606d21bec03d06fa0ee21d2c09f074a040416681170c0d113e458838b11790e9604f839d074a25244a989590f42255c171844f07c225540d08013031613ac0ae81d315ea20ba227c03b048a080444d831d089e1c3a1d2c2a5074a05bc3e0847b8bda1d8a1d2c2a506ce0e92239c2f105150e9601d83b907360e941f08b6f08c727241c589e0877300ec504865113c90e9604f8201063a00ec1ce837d87362dbc4e489e313be22cc0ef8c1d0b4215ca08cc5db13390406194828b18e6040408c436785e22afa0fbc42503ee2d921b0c38b11c505e604f81788643077c2df4179867a065a08cc1e70652027458c80b3067a00c413481190c0e05e40844313852e26aa16cc47d074d0b3627c81ae822f027c08b833d02650ac61cc8952855b0cac27780cd062211ea151c1d30771096e0f089d481df0d1c0778b5e8327064c42842358902063a0c0c39913bd028e27889ce80fb00f453d405b89e2276c06189f28083189c020404f8ec21192025c5c91499010e0b18388808301f40518b4b16be0c4418e834701d2013c03285fd008601040c0804b02ca03bc02d81db093e1e44426405b9166204c0e28366809709e4025831d084e1b74356865b00b61ba419584f10d6e1b8c0ed83a50f221b9c0e6c15f0545016e02d81dd0399060602780a3068e2d7c077800f0bfa01f402183e7046a013c051834716be0adc0778b4b063a01f42fe80430082012c074842703b6060401b87230cbe07360e281cd03760ac42394181966613a412d8180846b22cc279860d030700dc0c340418622272402082b706421b6a020c3110e7e00dc02040438622276c42889cd038a315437082b70e8a03bc45b81db038a02d42c881bb00862a9a077c355030901f603e80ef014601f40c18b5f06220d1c15682cd06fa121417b85a30ec2003458a811b005a137445f81db04690b360b289d9109e071456982c709e227a2156cb5f06221b742788c710dc503be0518b4b009e0adc077875308c503be051818313b21d0c01b80ee830713c40c189ce853b0ac41568b1c839b07142a4854f08ca131454181d703aa1bbc0a581bd02c217da063c3990535028e05185fd05d617f44ed84f1018d060645981811391031e01e802b13b9028e06385fd05d6028c01e83e70bb6099c0e6803d04b70adc1f385db09e213d43a382c90276107c4228315156907362d386e28147031c2fe82eb07ce09e40e6829d0f56002434086e105a2169c324885102ca028c0e2879104b631541b381db059a0c4c1b042d18ca600b214ec3e704ce1b820e6c2b7039a11b424a89cd053a0dcc297429d8e8a19344f941738b02143c2db85690ba9031e14e82f707ce080419384f105b217f4175807d007a031c36e816508fa135c01e866716ae278a063c2d1007a05cc2ed80c685a300f405c429d8bfa0bac03e89d9027600f414e82d085b3013c16c85378ea631cc231c3e7064e081c19d837b86a610ec231843e85b3276402785fd05d601f401e82d906f61d4c15b83e709e2262427ac1870bb61d1a1bdc5fd05d600f415b80ef87ce04ec2d382d1123e03bc12a81c716f10b6603e85fd05d60f9c278803d0ccd061e2c0852d05920be45ad841e80fb0dec0c385fd13ce1b840b283e704020c9c4fc807d0cb1061e2fe89db06f617f40a689e7090a13c463982b7116e27cc1938745030e0b640ed81f502fe0b3c31a44f38d6e0adc39344e18a1a2ca2027c5fd009e0bac04f8010844700cc3a24189807600cc3aa405b83ba11f430b84d709d2070c5ab8a5f152a05840d5823f042e0e640c784e109e9004602d80110f8613fc2fe804f05d6062427983e716be0c443b181c518aa1a6c2d4877d03b6088c232418983121f143b182b706fa071434d802d0f9d13ce39080370bf10f8e3e284850ef9062639084f1006e0f9c2ed87c880b7016c008c5fd09fe00444ed884d007607141f141818a0e184a008c18909fe17f402782eb09e600ec01f8427082e13a40c081c5002106060c0803b0b02146c30b84dd0a7a14da26ec8591856213a0c0c5070ec100462c085b70baa17340de801102c2075c113818109ba085a279c5fd009e0bac0c484ff09e607145a5831d056e1b841b3802d13ce0df44fc44f38bfa214222bc68109e506262fe84570bfa013c175818909fe07142a8803b0bf20f8e2c086170022278c4ee83e30b4d17e6164841f06222d7a2a8c4ff031217f422b80330b8a13340e2814b02fe20a4297c3790cdd115e3a0874500760f9c2ed84f10e8d062639181890b8a133422b852e831317f442886ad0bfa013c17580330312) (q (ReplayFast.packedGroup 6 0xba61f28b848583027401588b7013e0bac160847285c70e9c4fd42c180560b8c18e832705810b8e01c87c685830b041d081aa858316f44e681df13f10a661a183e7170a0c64000837b045d016e2fe805b01f909563dc80410f5108fe45080411159016e015805a846b16f45508474844b0e544ee41ff842a157a029c215066e12ea018c3bf04e900ae0188053005601043d04145834608fc053c22503fe08d2015c031007604ec0298041014e00ac32740a7806213c401d8053090a01041f3814500a600c409d848509e20a9401d800100820f9c14c831d04aa0bac05382fc84ab00ec230864704aa258214cc4f1007604ec000804107ce0a945a582eb08c209544a842978736279212dc399073628220dbc39b141d063e1ca839b131900c62eb8030828b12244514031828a1f04018814507c217441c54145836e00c40a2818f0f41069e18e85be831f014c29883e107d2069c2c2856d031e1e243c7878d08aa0774203851305d1063e2a98053029a0a940ed81ab0fe6144c23280370532071404f8697056e1c720a2c1b70f4200c40db853107c217441528c4d077a014c2c685850a7e2aec530877d03b629d40a88a5f0afe11940b0823f031e051426f85c3075e19920dbc03107c20fa42f581a7872a21141b840b587320e6c4c8405d87362562018c03108b2096a018c25b00ba06dc04e832906e60f640188297076e0d34160405d80a6017405a82e3054a017405a81a700a617ac3c4878d0f161de43c781dd038e16fc01682e9863a0ae66398698816b017402980b5124e17ac3ec87dd0fbe1e8c0f085bf0a260c74639869c816b017402982a5016a0ae41cd880885730ae402940b583b600ec1ac80b512a6071c49481aa80bb0ba445882e900a601743c6878b0ef21e3c0ee81c70736119202ec25b05d2014c01d805d03ba0e0c1cd88a911c6071c01686c909da1af21c1c5530b0a12f4241856d02be100c52f405d914e01740b988ce85d3096c02982e9074a1f743ef839b00261614241856d07050e9612d82e900a600ec0d5839b1456105c26b857307070784585841d16a50ba6029825b054a0ba41d082b983b60ae2174c0530076105c26b81db0b56297c0af818b0712308c212825f08bd0b8e464877f119a232c171818d0341096e174825b00a60e0c3bf87df0fae10842e5828d0a1a14ec3e94383870600ec1d281d311620ca404e8421019a31cc14680d106d207e4248895b0ffe1bb21d2c03b074a22740fc895a874b00ec1d2832918e6144c0fc86ec874b231c26c88c285d3096c15283a5064e0f94122839d05160eb404f82db05d6103c174858111ba156c46843a584b6014c1d281dd07720ecc3d843b980a60e940ee85eb072a0e6c52b43a584b60e941528c4d07721ebc110875e8773014c2a7851315060ee41948b050f150ee66398b050d450ece3c6880b10060ca421081c718e60a3435287e90a762b1c5f643a584b6014c2f583950736237452a898d0652071c63986d10e25096e2eb825a871717ac1c1c395073628921bec7f30025096e029837d03b6096a1bec2a5075a17ac15c87c086eb144c4a44357806e00ec390432f858e313a18dc3950186080418e856707da157218bc5ed0eb50c4e48888bd0bde226a17ecb5f022e0c44290841285e3077c2de42e9866e2f0410a85291506162420d42b988ca1f340e387a0854f0e6c4eb4295873626920fec3e106e107e61b48a7f0a1a0ca41448abf051a0b6c13a832f057106be1f085d082230ffc1e783f081672e1c160406185b62f02029c0610166014c08881af13920f9c24441af80761f02088c0530145029e01d848880a7014c27882a5090a09e445c80a705d622cc01e848509e202e626c88b8814f0f9c04f83e30bc622ca029c4f1054a014c05382eb12a210cc4a540a787ce027c4a887a10bc6252a029c053054a13c40d780b9014e0baa05ccb5f18560c4405c803b0f861d8c0e28af281732d2c18e809f07ce176c05c89e303be165c426405389e206bc15281f905d6014c01e8507022207f2029c327073a0bf402941fd8bbe0e2c52941f9969630ac3e486e3063a280401d81df0b2e214a059c06109e20f9c15281f90bb200f44ce899701661ed20fccb5f062226744cb87b5058e00ec20f41e3807a24620e5c00105d105d60fc81e281bf07f406f407d934a0184152839b02ea0bac01e8337042a072c14a8bff05b601f214ac29507c20dd410a8337007a0e6c18d843708f10a5610a8337052a25042c38944852b085419b839b08a627142c389be83970bbc5ff88ab134614cc49d417582f2168c1d4839b02ea22644a2894303be088441641758b460ea41cd88ab1346147c4d040739276077c58881c7188e15bc274815f02ea14340398294836f0a941b34119842a15145e04061854a0464194828b05e201843da803b02320ca414582db00c206dc4d689a7073629ec0e58316836f00ec08c832905160b6c1ab8061054a0a9c17581b71366251c4e38523038e05cc4de41b7807606da153c329013a00c41ab833d05820c4414b89a51276265c4ce89a10ec2110c1fa411980c21ed403089a500760a9408c82a705d60cdc193839b08710a9e1f2809f0705046603082a5054e04641758215092e22aa08cc09f02310b360ef8674823300ec45589a31276265c0ef85cd038e26841f085d10231) (ReplayFast.packedGroup 6 0x118447f4025802200ac4e6401180221f2c0088025005618f44bf402580220094013808f1175009e015836711a500960088005004a00bc00180af004e01ec059402f80220094002802f000631e405783a914ba27041db8935068a2e340ec83e114b21e0c099847d00b200cc3ac402f800a004401280af005e035c00180b3808a190a017c00500060094008802798f22822012c011005627d2008c0110f4200440028025004e02cc1d480c103ba00bc1cb85bf0a260c7404782b88183023c3c640b3805e02cc047877a81670e5c0478316805f000c63c808f0f1d009e01583670f09009600880050006009463c802703b600bc036c3970fa100be2c18464804f009400880050752000c63c80270f7e203c1cb802e80cf071c221828e805f0ea4181402783be009c1cb85bf08ca15fc18e81c7042a000c10083e10d3e111c3ce4027800631e43e84025802200141d4802b0ff6077c01282550ffa0e5c23281c50ed50096015816f0bda1daa008c0050022009c012808f1135009e001802518f2009c1c18958804f000c01283a9005e255c1cb80af03be16fc0d5831d1276115463c84c705120a2c01382db08ba068434f806d00ce0c2430c8345025900be63c8958804b00ac4a74011800a0ea40018025002200bc05983a90182023c26881dd072e0da4001826f056e171439440c1811e2302059c02b016613441b382be816700ac528886514c21a542c2402f804a00140018011005e076c09f814d07520e0c1ac874f068a002c07d402f804a00140018011029a0ea4015838a804b009401780b3011e22aa059c02f004a023c05983970bda204a059c005005e023c0018c79004a2302047c339018100be012802b133600141d4802b005e0d9c46b402f805600bc263815f072e15242628149038e22dc29889f6805f00ac45b8485048a108451a82e3011e0a3428680b2804b00141d4802b004a266c4d181df01e20e5c017846481e3000c05dcc79134901161a2819e804b001401280bb01e205d41cb83a9008a24340ec83e10bde282a0ecc23b170905d60ef8397000616fc17a831d04020f843b040f18752283c07880af00060e94019874f121e0d145c68059026503c601c83a48177001401283a9005602ec1cb80f10bda21f2078c1df072e000c2f785bf063a08041f089f6817700ac4fd408f85fe11ca012c3a9000600ac1f38c7904020c7401282eb00eb2d7c1a3837a80b717b44284025807204742d982350b7a11c428782db05ce0b740e981df03b2126c55d828702b6057451986910d1e02ec146815f004a062c13a85d50e1201d4198808f02e9001600289d1000a016c3e040e5863a0f84187405b800a039402d89d7072e03c411c80fd0b761fb211cc3a101fa000404f82390ba6246a11cc3970b7503c64eb80fd013e0c6447a400581ca0b0402d8279000a19043d08959072e24ec07e83830b76222206bc039042a173a002c0e50582016c11c80fd013a035c3dd82bb0f121b54350800518e5035e04e809f075e0f8c1dc80d7076603c21dcc09f07710f8e42383b311f50ebe4e18937075e237a1dcc2790c8a01ee01c821500f50ebe01c847915062e5c2028a5a8473039402d80fd0002027c04e83af0fa20e5c1dc855309d608e463d8777077f07140aa4239872e08e42e043b9872e1dec3c982150aaa174c3df43af81fa027404f80e500b60ee41cb83bf075e0e0c2dd888c875f0e5c04e809f075e204444581c5042a06f41e7ca830a9d0ebe04f80010ba60eba1dfc3bf070618c41d9888e877f23dc1d988408773027c00085d306b109be1cb818d09a209b40ee826e875f0d8401c848f09a223ca1b0c39716dd0d664878a0f134a077430240fb941e269437581dd02ca12f409f84fd18361d3a072c2c100b603944a489d101fa000407d87df190a2e1416d83e507c21f743b880b681f70d6404f88ff007203ea1acc09f0002285c48e886708c2143c0028b8505120f841468bc9145103ee1cb8b6f1391039607d87a101f61f2c07d80e500b603f404e8c7b06b21e3a07dc0fb01ca0b0407e862f0186140449540fb81ca016c1b080fd01f6035c07881c5007208542d081b886c3039402d80fd01f60e5c2f6881481f7027404f8001112e00e45c283e106c1039602d80fb01ca1ecc3d280fd00021d7c0028b8505120f8414687af05d307245e480ff862a10b2072c0fb0f9603f400082e900b603ec07e80e5072e027c07f83038bda1dca07fc39703be17b42bf82150eb9039600087eb0eea07140028b8505120f841468c0b01ca203207dc2c100b60c0c1d7863d129603f400082e90186027c000839701f623c440d81df170a0f842fa40fb8072047410a80ff0b9e03ec19a883d1316043c60d873a875f016c1608303075e03f400082e9013e09e432283b78072085423e81b90b9e071444243b3838a00e410a8546875f016c160830301fa00041748045072e1062022c039042a11f40dc85cf00890c0e07e8959013e00041818937110e00e40e285df05d22972181c00113ca030c174809f00020ebc4138939126207142ef82f5170a0c140198c1b06050ebe01c8a0f074b11e45418b11035613f40a18a0c87430784268438b8d2a154c241899b0cda27d21c1c1db09a10d661cb85ec869b11f427485df1692071410a887e86330e5c17ec4610aa50b0607e805b0581))) (q (ReplayFast.packedGroup 6 0xa340394097806e1cf203ec81f08f101d601b874080e7154c24181e116a615d42b2405f816a25b202cc147136a0e5c4dd402b842a00aa003c00700b22752003c059116201640988007000a017c03982ef07f20a3403489cd139210544e7407380b22744003805900be04c44e682a713ae01cc0f0807506ea1b6a03ac1a718e501ce02c80da80bf04044ca405980e622fc039805f000a0164576831d07f20a34177813103b6028403489f913c6280406182c70a7611bc284803d006e2aec486874d017e0cf408d8b1480e704c4002805907f20a3402f807305de025c03488b702de22ca039c05f000a0164177807300d204c403983ad000a2bb418e82ef077a01940d680a680e70014576831d05de0f9c09d833b00020294103820f1645017e00389a3000e017c4554069976e0874076405f80b2001c00283f9051a04c44cd899700be04ec03e405f80e625ca02cc059117e0164034813103b6281c4fc839900be05e403a8a0a80bf017c50340a18082255a02cc05900d20774098800703ea22ec45b8399012e11744608455014205e405c88bc814323040cf888c80b301a40ee8131000e07d406a817901420164050817904b6045a06ac1dd01aa11740e8817513ea27ec4828455032d05d606a825b0025035627880411312253c27883e703ba03540ba83690aa6119428687f3120e0c6c4854175808213c417b80c312a1035603f890080d3001c4d1800700d222aa050cb4b16be028418e8355041e2e745a4811b0c5501a60ef800703ea05d43b480d500d226820cfc1d1032f085432a40d5933e05d44d2817911e6074406a899682eb267c0ef83e709aa13c44cd8989133a265c06185ad08ca0bdc53c831b134105be20a88b8814b076c05283d31531050602e894e827f09944fb40a783b6157c2b284bd06d211942c284690962298405f8a5f0482068c05341018082252206dc007132902e61108812812f010444d407584422162034c221107d017e486806913c5004e03f82ea800f00141c2800713a2001c45d80070026277c0fb805f140e281437281df12a621543b0834080bf036c2f240138262001c4ef8a0702f227d4484803d0026025c504401382820bdc06189fc800f004c09888b1002601d40038101111a05e445f88c1117a154c26384cf02be31a444d401380ea017c09880b902f2275c4ea89cd13a6131c009815f099e2efc4a440b980ea017c05c837302f207dc2f28131020204fc08b89570dd2282c0e38783094e1c5442c413f8262040407b40b980ea10140988101022e278c4ab8a0113f2282c0e38af3062a216202fc007000a017c175407581720ef400383e700ea2232099cb3b021502e61de8299000e02e44e688ff139223f45af831109e20cbc4e740b9877a0a6400380b9121a278c4fc809f068e2d7c18884f105ee280450583550aba2164084850f0392083c5d340b981720ef414c83e7073224bc4148b848173077c1de8299000e15fc10782eb0143027c1a383cd16bd001e09880b9000e040445b88b1117e230410a8455066e028205cc131000e22dc45888b3007a0ef405c8141062504c602f8004825b283457a885a822f077c2a9846509d61d844178af512a901a601e85e0800f001c080806912ae275407dc5ed10b101a607d8069139a1eac328894880d3040408b857d12b201a44a741178aaa17b42564101877a0e6434a40fb81d2044c4f289c90262276a003c3e7032e001a07bc94b109a17b44e4400785ee001c4ab89f913aa1d8401e82a0800f0bdc07d800707ce080418e83bd09e226242a7836901ee2a0c25781df03761d84354882b105d001e00389da81f714dc00240f7939a273c3d5862c81ab08541cb842708aa2d2406a83db09d203dc5a140f188aa029206ac1df08aa18cc61986548183139c4f140b380661cb2047c0330e79016634a802e80970854060404591b20354528402f8aa613ac4fb8af510a100ae527822110fd00961cb8011842a114a002c02b000a244c0158005190e1f1c0028c870056004401288a112d20ca414484850a620a344c2898105d220da012c005004a027c1ce802b190e27e40028045004a027c1ce85310056012c643809f1336023c019802f056e1d12022c005002200ac022404b804a001401580110202011664388b6804b00440028c8700560bac01c8025042a011402c8329013a0a24298839d051a012c05980c1136e150c274850d1792210a060c42b152902ce5188603135d023e4cd89f70c0627e202cc47d09d206f40e28816808b001464382eb004a08540088c870056276c45b8329051214c414689f7038e06e42868bc910a1009600880050056321c45b848513f500460028c8700560044012894f00560ea40578c8713f221440e285df0066045c3a2402f85a21b82012c5a3002300ac0028c87129e001464382eb002201ec0208039190e00ac2eb834d14a100460158005190e0bac01c8025042a11f427481bf037a074c00881c5064e0f941298842804b00e40028c8700560094000813b069a174c5284025800a00ac1ce8011007211f42748c870b7a2c1418e8233040204ec1f08a4e802300e423e84cd190e074c0ef89b902b6057c377887c800b00443e08025000a004404788b0804b0014008802b06ce2312002c01113a200140128011000602bc022800318f2275c1cb8553004f) (q (ReplayFast.packedGroup 6 0x144f380310dc103164a7801f818a007a083c3bf042a2d2440a40fb89fa041a066c0fb013e00141d885ed034e205442780cd10a907be0cf897e830306044ed4045808a21420f4c33313a1048610c821b03d204820f5c191024a079c0ca821b04d2041408a800c8237066408d41d9845624ca0e8c29309562a4a08dc12515ed01861888b2880a708540df805309d2046c53f806108b507060ac805a82070f7c4e540c583322f6c60f82ed0112040c062401f803e2a6a0dcc2a7139906b61cb89d682b3096c34a40838106162c0ac407d86462eac583807c834f216c2f689d6816302c42c241a3896620aa083c79713f9020608380810585007e1768199003e2faa0b6c98f05e904a62f6884e810304a4040820282170e5c487401f810e007c0ac41078216041c118816d043d06860858579020d067e1de8196833b0bf447240d5813a0352046c09d0119065e00b8185800a25320bac017129905be04e80fc828f027c15b832b094504ce01d8af1185e29ea098c09f068a08a2093c32305e1033610a80cc80370a4c00d40f189f62c3203cc03300f1005e00b8629002e254c078895881ef0b7c0e040f1813a226c4a4809f11ca0854066895707ca1ad2066c32301e1005e00b8952803b146c296850f04f9005e00e80168043169c4a8401d98f2253c1cc82df07ce252c2d3895100622a2c3658037056e1cd200bc0a5002e25644a4889b1296033449d8021129e0b7c1168957003a03da010c89b03b600842c285c11576083c10a88e5068a04cc1e340cd819a252207bc3e5129603963658031852600c2066c94b00420f94018828d05261b2c0f9817117e6074c05fc82f04422552018c58514d60a045a880308043226c4ab83230641007615b85610e69005e4ac80a5129200844a780170f4200ec00e893b017e0dfc4ab401d929e0b7c4ac801d05d6095c2958956803b1e8401d82df129600742d487350b1e0aaa00ec03b01ed005e010894f05be02944a5801701aa0cd42c2833314d600f401b861f05d61cd42d486ca802f03344a782df129225644a589570a560bac00b82b7003a1cd418e80370261005e2c9894912b2252c00b86ca819b033412b8956819b253c16f8959129214ac175894b0b260b7c4a48959002e1b2c15b8735025e00dc5c8401785be0a4c1d5861f006e144428a85170e6a122c5348a830b36062c00b402192b2252405280210f420b94066893b031a02fc4ab80d50b0a0c7c2bd40bf90ca134c05f40cd80421e844ac894b014a0b9407280e9007203344ab845501ee0adc5e6873503161c5c1e240f785f61b2a072c0210f42029407b80e50d9607cc5e681eb0339039617280e481ef23941a287a105ca079c0858109024e039436581f317960d5424c40e58b3a252a010c959129202944a580211276045c472821501ca13bc18883dd006200d414986390e69008607e89591292051c472821501ca0cac0f7864b004203da072c959014a255c4a581ab006a1cd415b86cb105e0a4c23f858707d6255419a80e4828f0d14097413185920ad2097cadb030a08c4124821e819f0c8c13b407f852601fa066c32b184e2d8406740218042033208bc345024a0b2c5c640f787ca0cac09740e785ca29ba070c2db058a2c7206dc1d30785005e092808300a2022c1078017054606fa06ac32b078d032e1f28a7b185e29ba046c3e503de0cac21e4079811a01e423840c3806e1cd205fc2e50be502e64ac88e50b8e172a05bc03508f102d61c98950814b25641cb895281330ce4114407f84b20da202fc4a9096d0166430885a808b00dc391402f806e1a4a015c03716dd00962f68722804701d40d5401186960d3c5684007872a2672002c00706520014473802300fe004448240238046001c19484a300090046011807f002227340028007013a0e741948aed00fe02fc05280af0056260c5258a4d004a0112015c02b00be07fc4c2402b8d2a07742af8513042a1c2a008c005000e02741ce80a5004602fc03f832915da2afc16d8011144226a450f895f143a286c4b580b6802302fc03f80a5000a001c1948aed005626ec02c893f002226da015c0a5000a001c1948aed00fe1a540f3809d01ce2f0c017402380fe0014003809d073a0ca4011801d026224140028007013a0e7405280bf004601fc1948aed0262266c4e6869513f20774015855e80ff0a9403f80b9029a026406182ea80ff0014003809d073a02941948aed0172053400e82b700fe030c18080b48187001400380a506522bb403f803d018501fe05c814d0196026403f4053807a014a04cc005000e02741ce8329024a164c1218adf040a07c4130824f048e020c028809880ff0a9417580a5000a001c1948aed00fe0e6c1cc8a3e819727240028007065202741ce80b9029a032c00ec1250b26090c56f80e1003a07c4127808281970014003832915da02741ce80b9014a096c089855f13c502e605c80cb014a001400382a501aa0ca4576805903f200f425182ea81ab0014003832915da027405c80cb056e0a940528059012e07e2065c00706520a94011800509460bac01e80a515da030e12d81f88047001c19482890516027400280fd0b2a008c0ac8081019502fe29880068173265c0038329000a0294576825b01ed02d60f181f8814f0e644cf40a5890a001e2eb8006814327e401b874c80e7) (ReplayFast.packedGroup 6 0x1444f8405582e212fc0f9405180a2014e00289ca80a306140288001000a1f1404f809d109e240c45a8039059a24cc4f74051830a31e400287c5109e03ac4f34025859e04f2011c01300a6072c011801300a617f44e6802500a20204051405193a227341cc803700a1014e00983e50d6a008c00983e504ae014c02a8bdb10be007c45881d302be06e44e680590e7e0adc36d884b13920a4c1578401179e274c18e848d05aa0c2c2848b35139d01660098023003e27341f28037030e272202ac0130046015402e892707ca016439f40818046274439f89c905be0adc1638b1d0db501760118055124e00dc009802300a101664e482b700621b6a02ac023002602644e6405180a22742029c0231291014616f80ca8047004c01181cb0026008c01280170bfa01441758053007a009459984cd09d217c41ae885480a7004c01185fd004a015400b40518026008c012801716960c741a3802507ca016402984b500a21d8415b844b00b610ec28884110851014e2fe80251312014415b805280b72c3414086e50526277a02cc5fd004a015642881c509e2262417a40518b460d1c1f2800d02d20484084835b087d00960cc81d910bd008e00983e50d6a008c0cc8bcd004a004c02880550736014a02ac01300a2008c42f815f17b6074c00f83e513b6311c0e389f705aa069a012c025056e008c42f815f17b6074c00f801300a227ec3a7803708fa13342748bfb025a0b5450140258026014412b80231182217c0af86eb13ca0a4c02c885a80470174028801300aa056402d82b707ca008c040829b004902060c1874880bb004c02e8051054a0564029405d80a201540e0405982fa1bba02ac0990025014e1f285ed109a00c43564051802e007c0288055013e0bac4ac8bdb03a6014a02ac01300a2015415b80c300ba0f9439a81871295015600b801307ca01544a58021002e014442f815f058e1b2c1498bd10e6220ba02ac013181a226a028c0c5002d004e0288627000a01644e5805512c6004a02ac05900a20f9c02a86db139214d43314059802606645e68051002604ec42f815f17b6074c1f38055054a01641758081188e071c01e83e70a0e034c4224081807a06ac1ca802080b301440028b4b0b4607ac196401380a2015402c801309e22caa009c2a5002501660028b4b01de0cb2028c051000a272c02a82a500b2027c1758051007a020a02cc051000a272c02c8199179a020442f815f00a210144e989c90db60abc425408180a2252202cc055054a01440dc801300b2014402a808113aa274445882df0646033c55080f081070a940dc804c81030164028819100aa079c0ca812f04d20cd4041803713aa274439f81150bf60202041c12f066a01440f4805480b3275c028c05100aa0a940028083013e02741758059144627bc427852511690166044819917b6217c10181d302be094422d82db02320162044c03d019a02242748107077e2162066ca09141e179c4604089807a2cca041c08300a22f6c0e98055054a06642b583ad080a013a041c05504b60144002812900aa014412d83690a3217b442a82df109a0a6c30f8723056e1ab2028c051032e06642b58bda80a30154152800500a2027c04e819f05d6020c0cc8bdb0406074c128845b05b615f40df84e914fe2f044c9897d067e22a2041c01712f1014602a82a5000a05d45ed81d300a20bac2be81bf09d6063c2a94051800a01540c7817517b6074c0cc8b1f179a06442d1811b0112020c0d0805105b60cd4107854505662544163894a80ab03e427880f900aa273407c8055019a2f6c0a181d310be057c4a78bf713ed033600280f900aa07040f84081824a041202ac4f103ea03340408055000a007c04e809f13ae272c4e889c911fe212c1d3863b04b216d436d828d04161cfa02ac081019a07d400f81c7013a027c000800506e20c1460d82c305b6302c2f7851b131e05ac3c18ae5094e21644f1890d00aa1d320b5c1b11175020606681f5010205b400f81ad000a15241b484a11396272447f863b0db60adc087c73f1096043c0b5416d83ea033404081c7003e00140fb816d038e007c17a839713be24240aa84e9094e18ec37282b70e92015442a41f7838e007c00282f5131e071c4f2890f1816146c0fb8b69056e0b6c30f86ea83ef27943a785b510b503360fb80cd00020dc41f089d2819b07dc0fa801f00020dc41f081f9019907de0fb81af13a506b60d689d083ef07dc0fa41ff941e0e5c50341f78102007c0d781f703f328341cb8a0483ef154c2758a0d12160efc42b4081822e0d1404041f5803e065a07cc1f501f227340fb885f02be2f6c0e981f517ee07d407c894e83ef07d407c800503e219744f940f9800a03e463c8bb9013a0d4207cc01f01f607e40fb89cf000a16345588369013e275c4e589d513a223fc22184551666121c07c843483ef00140ba809f038e03ec2a984eb03ed07e60fc89cf003e07e407d858d1562275c4ea89d1088611542438435066a083c0ff88ff01f206aa0ffc9d513ae007c4e88455000a272c22e8117021222c41ad8323065a195a0fcc01f000a05d40e3801f01f60bd20fbc5ed10b6055440e41f5880a27dc00281f9013a07d41a88bb883eb001400f81f503ee274a0fcc01f000a07d44e9801f18f207de07d85ed10ad07d600b897a83e3005c4ba41a7875a)))) (q (q (ReplayFast.packedGroup 6 0x35e16280d6819b03344ac8039009502fe05f80ea80e70c8c0398270817f25244ac895703ba03e41f080be81f3252c010894f0b4e25442dc80cd819a2392010c2e100762a2c01040eb802a24ea074c00513b103464ef839713c9020601c890080af042c484405591f222da028c1b713f10076429839310b5006e46083931171005600a80551291005602a87a100aa03a400d801500a20bac4a5809f129e00ec2c082e10076005c296801d0cc21b2c040895080a316cc4a7852d00a2256200dc05500362e34162809f068a015c4a580d11612035e4aa8735105e00cc55440d1802a015400d8b8d058a2b8c16d894b163a1b2a00dc01500aa03a400d88e507ca0dc41eb84e90afa06f451c86f0803701544a588e500aa03a400a803907ae15f427481bf03a605740ad81f302be035c04e850301a2006c36540d78afa00e406b88a90b9e264a06bc0d712ad03a600a805501d2039e27883e701cd02b61f380ad061903a630a801481af035c44d40e181c2253a05ac0b512b1039e35a894f01a603861ca895080f327741c989e480bb1d1c1c9874e80ab01543e0805d00f20204070407980f20154625847a81c301e402a806d08f501e602a87c107ce169c02a85fd06ca141c075406d80da1f2a02ac05d01c20204073801500ba038403c80f900aa13c408280e880ab027c13c85a304760d145718b9f00ae015417940f981c2017404080e700f203e407040e981d22dba07cc4f1035a041c5b740e7939201e6070805d010201e4070801500ba043407384f102b22dba073c109166606041b4407980ba01e407080818286169c02ac17103e60154205838880f3038400a808104f200cc07c80790e460e7c0e2808305e9020600a80810222215407383610ec22b2c42d4111838a039e59987f08103038400a805d010200cc07340f985e62da2040c84d0e822c2460d890106860202073c479094a277c42680e7038a0c7407c82d913c903e61f38343073e0c1c475890081c303e400a805d01c204144e785810a5a03d64e48661139903864e789c901c2002c584836d020e04ec59980e30151038607a809f0d6a041c1f08b3301c103d608880e301e90446117831115ae1cfa083c03911fd041601c81070ea103e600a805d020a03e40868111166613342748b5916de19cc1d6411181f204345998581099a13a429687bd038a2b542b18850821b00e401d803305d62c243a240f9821203e40d5410980720624083cb0905d5041602e8015020a00e40198107120e2c243a341078072041c0058b09056e0db435a813b07c21a9c1e44107806601e404f839f068a1d3c02b83930aad041600a8b33099a13a43de80ff880a1d8207cc22513b503d60d580330e7d03a649380e881c3133407040f191fa2732075c5ef0f990226305879480f3182c059405d80f21f04075801500ba0b8401d8079011103ae03c89c880bb005403c805d0db6272406289cc81d3286c1cb8a2081c7275c1c989ce81c3274c4e784db0e7d034e170813280f3101403c40cf88460f841fb823708a1033611d83708147283c1c98a0081071d3c1cb874880f3020c03c80a30f9902b61a9812a81471f1c2f7839b0fa213c41b24083802a028c02e80ad038e00ec07482790776105c2db85d50b9a0e6c2748009034a07ec5788543063a089c11e8b4b010502b600a80a300ba0b8401d809f0b021b9c00e89e08147017403c8015015a1b844ed80a313f621440e380ff0c49028e13c8b5f01460c4427040cb87021892056c07913ed028e21381c701d21334274814b0292150c58281a5047a089c0fd82170012115a041c68d088901e602e801500f20e7c1a280a318361a6c3e18c4b0106143405440a3813e181a041c293014609ca03cc345015a071c03c8083183603141cf86eb0dc6110c1c98ae302620b6c37480a908ca1464088828281070e7c04180c585262b8c5c682db058a03d2041c1c704f2053437580090d26196c01985b70baa1734599817702f607ec27485430426059a03cc0ad068a0e7c03c8c1b13ca020c4ee4079838e1b745d78078815b0d144f086e7058603845c640a3858a2e3203cc0790e81020e1c985ee80f300cc03c85cd0baa062c0e9815680bb017447f805d01061f02044c2fb0db5020e00a805d0db602244e483e10072020a044c05d0db600544e489d30526152c2878bd880bb01743ca805d01122b2c3e880910286312a048c55309d60efc3b14089802a017434d87cd038e1f0c04487d102aa13a428686250ec502260448721023e13c43e44089812204ea02ec40500ba1b0400a89011216071c605850f0c4a2072041c6b504cd017600a840500b902061d989e480bb0f5c27484cd0ec21ef202cc2a903d901461708bc0802b00540c24025868a015a00ac005139600143e28051000a005451185eb13cd0056002884f002a050c00280510049015e34f8440804b27c40e28a2705e900560288005004a016400a82d7171a240a00ac9f1002a2c24481401593da240c4ec8345013e071c00a820f021227a4427810d062a2fe409b80ac802b005418a884e802b071c2a1840d09d2015c22184a70a1a038c5e480ab002a1c0202cc051000a261c01c85c913d900960028743080a0014012803303e6074c30089ec804b00143a1800500b200cc36f85a113b200944f483a713d60ddc0b94059800a) (q (ReplayFast.packedGroup 6 0x840cf8007001601c460f8beb0c821cd4162894b152600d41a288e4803300640058165008200343c886ef0366076c2658a83118222fc02a83bf0262223200cc00513960064005816513920abc4e94019835e001a006c00d0096010c00c80571335006600c800d0096241442889db0016253c02089fb00a200145084051929e01044fd804709c60efc4e6404b87360014028804b00b200a6014829d001501660ab8998805300a40054051801a001c27881168097015c021c00d0086012c061800d02b20e640068019015e002c175803d03020a7c00283e704ce27aa021c00d029a010c028815d124d014600681ef00820562021c04b0082065a006cc890016001c00782d7001a05ba00ec2d717190066005800f003a017402c804300ca006408b800b02ca0574036831109de064c028406d80160014511829302ca05743298ba480cb002c00e8059001e01740088997133603bc3da80051332047c5af405d811a004a021c0210282253c00883991276010c4a940598a02001a00ec01d073e06b400e82a5077a02cc00580c51391015e0218014803b0074078404b814e266a00ec1b9003a2524020899500873034009401d89fe06e200cc2951335001e003804b190e015c00c80b71331006600c801d00f10066005804b000e0a4c02c8beb058a18ec13984d70a1212342fe804b000e0bb402b800b008602d40b2814f0032062c045808680b3016400385fd01c5016602c80070bfa312a02cc00b000e101406285fd00ae002c02181110d4e00e430480b480af012c00f80068097001c2fe80fa808726941c9899c803b17f4003c989000e010c1b283850211001e00e8007003a266a021c065002900a61498059152500761d6804101c1006e03180290085002e05d800b020202ec0058011808217f4072894e801702ec0058005144605041d6815906e610142e9813f00a206e40e3801b02ba0774364805513f6057c04e8389097e04340b1825f04c60824064821f0c6e30cc218863e8017001405d80d1001603ec03b898f06e6174c0ff801100ae027c5718025035a07e400d816b01360bca00dc1dd06462e5c1da84e4802303ec1b985d303fe00144c7801b02d6183c036807d006a020c0088c1a803703ec1b985d303fe06b415e8083006a034430b81c50101002e0258085080a002c05d8005016e04540888c4b01b21a9c0988b8d01c6028c162806f0036007415e8aa90066017206ccc4b080a044406880d900ba16d400e40d9800a02dc08882bd00360f5c2748b9701c5021620280d10016307c1768069068a04543538111003a16d402e82bd01090346052802100d202d205bca2702ad020642a839710b5002e06881170176279436e80791296002c04f8131068a00944e489e3183e306c4f081c70216185a005c84d120202dc005807116d20b5c60d82bd09861f0c16d88b30116020408e83a308e102de4a589010e8202dc54183bf139101a61b985d300d1007e00f8014817703642fe80d90176005400f80050046263a06cc0bb024e00141cc8015004625344f589cb01b2213a084c0230211049e05d80c3800a008c4f340bb81861b5c09d8c871332059c3da80bb0002153404f85d3132a23cc09389a2817705a44ce8393017505a6643899902ce1ed40b482c5171a23cc1eb84e90b4e0f841f389a1134a26540aa81c9107d05a60b488ab056e321c4cc81670f6a023c59984e906e610142e989a113462654588802082d3059c3da8997057a023c20f846f06220a34277840500c5059e60f8343134a0e4c280899c8277266c1ca899d09e20a52061c997133e0e444ce839913361da41cf834311e6306c39e8035000a18444cc404982ba01240d582a5007a030c09d82ea8093252c3658293009211da0a2c58514c215fc232814514bd03961f3815d02ce010435a894b03061cd415b80e482cf109c002815682bb057402082a501c213c40aec2a5075a0a5c002825b07360a944f8814110b607140b9829d007a00dc37582eb02761d3a0adc211038606f20abc94d008227c20a4c3bf1349050e01d899a827b024c00585a3056e027409e859906dd04f60d4819b04ba15da09dc09f056d03360b28293178901f60f08b33019a01f206ac4ef0692035209bc2ed0109047e188813681b729ac08f80db15dd04de17084c881bf072418a85490442092c23f84a101be02aa099c7ab11fd04be48680350e9904b63db8740825703543e740ed8e9e00d4487407580ea276a05fc5a705da29b4076818b043a102405f412986561cda090c85b07362142034c2ed00d1047e5358a6107fa187a08dc293070d04661a28c1e822f0a5c4ed40b38166272a08ac6eb07261b8a088ca0d072627fa086c4250711042e3a080330f8504264f4839513cd041e01e894e820b115459f40f9806a0f72075c20d03c62412073c35704461f1a059c9cd190e2742044c0b30111025e04b899a8137026c08b40b3807202ca008c00b0021008e01180148027004c00a40d7813a0ab2066c4d71659008601087a0817f2d141c4404b87b20dcc169872b039d0086002894d004217f40738021817e02d44a5802100960f941b8823b0339008602583e50042253a05fc4590097252c05f80b512ae02fc0758017129225640a080cd06d60f8407c8b3d0096239406b8b8c81f30f6416b872b183501be0ee832300dd) (ReplayFast.packedGroup 6 0x1b403a809b025900260048023001d007e04c8014801f061405e800980be007c0ed8009030a00140074009803e01b400f80090bfa017c024806502260292032c1db068a016c030c1111099012600480a70091016e0108c1f002d012600f800900be17f40ed804900c2016c07640618bfa01240648060809301244ac40618bfa076c088885b023a01fc360405b823a0242024c11d11c9007e004805f003e24ec39e80650092267420289a100ce265a024c5a7080a0f944d080f11345007e06486d70012004403f8996801300240028999000a253402f81db001f044442740098012007c00780c90dad007e0378009801e017c004810103b6044406486ac8013017c00f81350012040200fc1db009e0402007c05f026e01e400a83e1001e007c0ed804902ca1e440a884d70a32143402d831d018a0184426401f801e00144cb899f05260b7c30f8511107e122c00f8bcf039a268a03cc05f024202744d080f1107e01e44cb409d83b602d4080405f80be22dc084809d0d6e01fc459409d800a22d402f88b7113622cc02a80a7111a032421740658bfa269202fc8b30212008c45582a5024200ac05f4015802a048402f8997139222cc04e884c80bf04dc00a81210012001409c805f133222d442781c50daa032436f405f82720ef41f08065107e071428388ab07c20fa400289730b4e267416380c90dae038c5e880cf0a1e0c4402f4065807e01940ed80bf902602dc0704065800604443348065017e034a09cc3e11162212c4ca8663020700144e582c70192130436d400987c2040c09c80090e7d04e609c80090e7904e60048723013a1c9a081c005132e276403a806c802b001400a8bdb10be008c0e9815f0206253209bc9cd026b253c45b800513ce008c4cd81db02222142093c06d006203ac01e80c90dc10486002893b0202253208fc00513d201b44ce40a7809a29ac5718b8d068a0b6c1628283014e0c74188809e81fb071c5f040fb83ba044204bc71701510216146804d14c2022c2b8808714d211540ee838f0b7e0f5413d80848097012c262817f059e02ec0a583ef012d03760ee80648003000406e40ef800217a2072c001050902fe00080be819f0004067409980020262018c0010061038600084f281bf00042ed40c980020ada062c0010615027e000830881270004186407b80020322023c00101f9002600080c48007001400440018002037c04f894911fe01044eb800306fa2732001c0050002037c4a4884b1392272c04f88ff029a01ec05780030146009402587c10e7e011c36d81370126188c09e40df800a037c0ba802101c2307c18286b51299038606f8001000a2534024894e81bf000403d81db02220004020807b01be047442d40df800201ec0ed809f012309ac048400180020614011893b0003000406f8023017b001405e884e81bf00140774001932a027c479811f01c200144cc807b000203ec4d280e501bd03ee07d883e823f20fc002899900f6047c59989a309d2072c0a4411f859a20fa08ec2150149046e0118996822f2e54025409d83b6044203dc09d00f504064a78049129101ee08481170236008c4588101023a08fc46c8891013e071403d82ea823b045c01e83ca82370404444803d1141045e011806d115501ee03d8154822b077403e4111838a0242086c1dd012104061e581010213001445a41018202008c2a64101916217f403b84eb1182000410a8a950202174c4534101877e205207dc07b077d03e62d9807681e3077c03e40ef8046272a072ca6b0099007601b801c81c726644ca88ab13461b5c08d899681c300f44cd40df86860b0c16d837915ca268a06ec07709d631e44d283bf127503660478b32815b027c1a380ac800f001c09a4067800e019a069c007028900ae003802a81a3001c06f40c5800e060a061c007151101ce003807280ff001c03f40bf800e034a058c007016100c60038030817b001c2f640bb800e127205bc007017902d600385128167001c09c40ab800e0be2054c0070151029e0038c4e814b001c2e040a3800e16ea04bc0070b5d02460038464811b001c229408b800e153a043c0070b19021600383c08107001c2af4081800e167203ec00707a101ee00383ce80f30c540e386250a1e142c25484eb0a8212dc05581bd03760fcc06e81e480ef001c2a9406f800e025c0d5406d800e0f72027c007009d019600384bc80bb001c1364057800e054a02ac00716dd014600385ea809b001c2c2404b800e1522021c00706d100a6003835e80331f040038021003202443e84025800e03e200fc32303be068a00ec0070099006600a8627000e06ac0068c790f321ee2006c0410041002e0d58007801a002c1528007000a13c45114011800a2662006c00b0052008c00e400b800a00442fe800d00150046061800a801b008c00f898e801700640088005001a2664005800d03a2265a00ec00d132d0066006899b0bfa00343b4801911e6007404781190f69007600e800680330034003803515f601c439e4011933600360088019008204840068043003201040088763109e0204426800b003218ec26b8041017e001a006c011001a204c00c80410016004442d884b00f61b5440e876110620092021c019008200446438080803320bc008c019033e004415880a50bfa25fa008c0190086050400889488087))) (q (ReplayFast.packedGroup 6 0x3240444007800e002400780110d5a03ec06a86e88023003c003816501fe045a000c007001e000c00080190f821e540048011089a16a43b180b70d350046003800d001e00140018077099e1f0400480190f2a2c3c34d85a90e42004c3e1400580a600144ec8009002213bc1888005001a001c04c8c7113cd004600d800e801b000400289e9000600043e48001139e0004006801113ba0f8400480f9001600c448380330dc616a43a34011800227fa006c00100a227cc4e78003001e00340008007038e023408681b502622802007c007007a00044ce8997001e17f420289a51342048c41f400f807a265c00187b5000a2664000899d1336050c12640078042000e007801f00061cd400385fd002a02e2003c00f00061cd4003894e80070044001806d0045000e00e80170022007c020800f000603b40758beb058a01dc275802502fe00d42d8890a804b1cfc1c685430e950076011801d001e00540088023003e0024036804d00ea004c06d80390d25005e011801f001e05e400b802b1201005e0088023003a05e40078016803b003c00e4023800a2764002800f0e86007c202804b13d9007e00780010e8e00144f4803d13ba025c483801513e600dc08f40158232000a008c03d001e004401e8028801f005400f803d001e266c0648001133a1b5c29a8996802b00f4008800f803e003c0648005002a0fa40118025089204344f740258192003c00f801507d2008c01e802502421d844f1802d0db9009600a80c9003e008c0268009008e034401e8121019a1ab2011c001139a014c4e786db0a6a272200ac015004a008c4e44025803e005408080e88047005401181dd00c1008e00789e2802b032400f8015001e0004002802300a600940bc82eb005e25d408380ef12ed00be0028041130e020c4f7402590ee25ec52481b30e0500560018009002a274a011c01f001e0324023802307c205e409382ea8047008c080804d009e03340ee8718801f003c00fc0030672307a007c01f001d008e029894913a6212c30e89c8803f000c0008147003e02b4064803d004626844d280111276267441f86d70196265a011c009000222c44a489cd1392273c081884a801f03541f28009026600944e44003801e000c4e4802f139a008c03f86da80470324011402f801e000c01189d10002273c16382df163a032436d402b80261cb2014c001133a265c009873c8047003c001801d8002273c4e480130e7d003e00780051332007400d8052803b014c002894d00b227ac00089e9001213bc23385a5062227b42a080fc803700144f7801b1299004e00982cf012e00fc00e83350056008c025802f068a00a2017c101133500ae16780b28053000428e80950b62243a00ec013003a012c02d894e8027004c18880ba8027025c0548a7f080a242c015802f0126274c4aa8029002500be19a8345015627da015ca0d16be242a012c001139e037c4e64013804624ec03389a112e607f2000c0010026014c0028999129a0dcc00d85d313dd006e00280fb109d004e000800f800a004c12b800e8003008c00085010241000627880010056275c00d89d106e6022c2b88025116204142e989d4804b00ac278801b13a227244eb8025139a03dc06382df11fe1cfc04085a90db5009601589c9035e022c25289d3014e00bc47f401b805600042d383e507c22724021851900ee120c249802511fe029c4e6801b0f8201ac5c786db051a018a00dc02b0002009447f84f10b4e0f944ea836b139201cc45883e1009a049401d80db01ca2b6c36d8247003601ea012c02b000201dc607802501461eac39f80710f8100ae000802b0b4e0f841f289e1022a278a015c5a700530f8401481dd01f601f442b402987ca0f8450580d110b100060118995132e0dcc00080430a1a00ac36b8b2900520a4c188831d04e6027c16283d90e5500ae0218045019200ac06c87b4808b032402f403d800a004c12b8023001f003c4e5403b86e60f641a5872a805f01fc36d80c9021d00ae2fe8068802f010401d80ed0015000e00080170092000c015806d0012011c020804300ee013428c84eb019a00e4375802f0dc2026c36083bf0d5900be00482df007a00bc13f86c1010a051c374403980da032401c804500aa034407d80370e96119c3a6403980120324020809b007200ec076405580da214406880fb13ee119c05040398012032404d8038807701dc2758025077e1c8a01cc043094e002440e8091038a03ec0e980d7025d00ae0008017009200240018047009a033437280c90e9200940158909013627d2001c001002e0124036800900061f2c01d8039006627d4484874900fe16a4372400380aa000c00480af00ca0634172804300ee021c02b805d016214642758a6903ba075c0ea816108d62d5413f80c305220d8c192853909ee14142cf815b01e5019600487c700fe1a6c06480890ec60d1407d812a80ab002415282df00aa00ec073840f0b52020434d40018092008c4cf80170002017c4cd82df0192020436b405f933600ac39e40018012017c3da809b11e6000441f405f80be1b5c064808f00a9017e17280808093008c4cb8049002e1b740b2805f13c2071c08b405f80820594004812901ba278a024c023132e012400480170046010425c805f02260354060405f809200242d4810b00d9012608d80c90012) (q (ReplayFast.packedGroup 1 0x1dc0218003000e00044e480a7004d001e0008005001a021c021852701ea000e00085c5000a000c0048007001e16a40058741014e039a007c0030016) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23114 : (runProg 6 (evenMask 217) (s23114,get4 s23114 0) p23114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h98 h105 h110 h115 h116 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s23114 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z7164,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1432 32),(R (R Z7680 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z3018,Z4551⟩,⟨⟨Z346,(R Z7284 u74 74),Z346,Z346⟩,(R (R Z1789 u3 3) u51 51),Z3327,(R (R Z6463 u21 21) u85 85)⟩,⟨⟨Z648,(R (R (R Z7424 u21 21) u85 85) u98 98),Z648,Z648⟩,(R u105 Z2122 105),Z3618,Z6851⟩,⟨⟨(R Z1119 u21 21),(R Z7543 u82 82),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u116 Z2670 116),Z3864,(R Z7058 u98 98)⟩⟩,⟨⟨⟨Z181,(R (R Z7192 u74 74) u98 98),Z181,Z181⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7711 u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R Z3078 u52 52),Z4939⟩,⟨⟨Z472,(R Z7312 u82 82),Z472,Z472⟩,(R u116 Z1854 116),Z3412,Z6744⟩,⟨⟨Z748,(R Z7449 u98 98),Z748,Z748⟩,Z2206,Z3656,(R (R Z6889 u21 21) u85 85)⟩,⟨⟨(R Z1200 u85 85),(R (R Z7575 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2742,Z3971,(R (R (R Z7083 u21 21) u82 82) u85 85)⟩⟩,⟨⟨⟨Z256,(R (R Z7217 u74 74) u98 98),Z256,Z256⟩,⟨(R u32 Z1575 32),(R Z7766 u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z3158,Z5601⟩,⟨⟨Z545,(R (R Z7342 u21 21) u85 85),Z545,Z545⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3460,(R (R Z6781 u21 21) u85 85)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7497 u82 82),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u110 Z2330 110),Z3761,(R (R (R Z6972 u21 21) u85 85) u98 98)⟩,⟨⟨Z1307,Z7628,Z1307,Z1307⟩,(R Z2808 u51 51),Z4194,(R (R (R Z7107 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z7240 u74 74) u89 89),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1645 96),(R (R Z3261 u111 111) u128 128),(R (R Z6121 u21 21) u85 85)⟩,⟨⟨Z599,Z7395,Z599,Z599⟩,Z1990,Z3540,(R (R Z6821 u21 21) u85 85)⟩,⟨⟨Z990,(R (R Z7517 u82 82) u89 89),Z990,Z990⟩,(R u48 Z2406 48),Z3830,(R Z7040 u74 74)⟩,⟨⟨Z1380,(R (R (R Z7649 u21 21) u85 85) u98 98),Z1380,Z1380⟩,(R u113 (R u105 Z2927 105) 113),Z4419,(R Z7128 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z7169,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u96 Z1452 96),(R (R Z7684 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z3026,Z4614⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z7293 u82 82),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3339,(R (R Z6485 u21 21) u85 85)⟩,⟨⟨(R Z669 u69 69),(R (R Z7430 u21 21) u85 85),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u105 (R Z2131 u97 97) 105),Z3633,Z6861⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z7558 u82 82),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R u116 (R Z2676 u115 115) 116),Z3870,Z7064⟩⟩,⟨⟨⟨Z187,(R Z7199 u74 74),Z187,Z187⟩,⟨(R u32 Z1534 32),(R Z7731 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z3108,Z4987⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z7319 u82 82),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,Z1874,Z3420,(R (R Z6750 u74 74) u82 82)⟩,⟨⟨Z764,Z7463,Z764,Z764⟩,(R u105 Z2230 105),Z3666,Z6930⟩,⟨⟨(R u96 Z1229 96),(R Z7580 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2749,Z4014,(R Z7087 u82 82)⟩⟩,⟨⟨⟨Z267,(R Z7224 u74 74),Z267,Z267⟩,⟨(R u96 Z1600 96),Z7794,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z3184 u46 46),Z5633⟩,⟨⟨(R Z559 u67 67),(R Z7349 u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1931,Z3491,Z6790⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,(R u112 (R u110 Z2375 110) 112),Z3765,(R (R Z6978 u21 21) u85 85)⟩,⟨⟨Z1317,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z1317,Z1317⟩,Z2823,Z4251,(R (R Z7113 u21 21) u85 85)⟩⟩,⟨⟨⟨Z308,(R (R Z7249 u74 74) u98 98),Z308,Z308⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u48 (R u32 Z3283 32) 48),(R (R (R Z6187 u21 21) u74 74) u85 85)⟩,⟨⟨Z618,(R (R Z7401 u82 82) u98 98),Z618,Z618⟩,Z2015,Z3560,(R (R Z6827 u21 21) u85 85)⟩,⟨⟨Z1021,(R (R Z7523 u82 82) u98 98),Z1021,Z1021⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3848,(R Z7044 u74 74)⟩,⟨⟨Z1395,(R (R Z7655 u21 21) u85 85),Z1395,Z1395⟩,Z2946,Z4438,(R Z7135 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z7175 u74 74),Z158,Z158⟩,⟨Z1473,(R (R Z7692 u89 89) u98 98),Z1473,Z1473⟩,Z3044,Z4719⟩,⟨⟨Z377,Z7302,Z377,Z377⟩,Z1820,Z3357,Z6623⟩,⟨⟨(R Z695 u46 46),(R (R Z7434 u89 89) u98 98),(R Z695 u46 46),(R Z695 u46 46)⟩,Z2136,Z3642,Z6876⟩,⟨⟨Z1180,(R Z7563 u82 82),Z1180,Z1180⟩,(R u49 Z2682 49),Z3875,(R Z7068 u82 82)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R Z7204 u74 74) u82 82) u89 89),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1548 96),(R Z7745 u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z3120,Z5245⟩,⟨⟨Z518,(R (R (R Z7332 u21 21) u85 85) u89 89),Z518,Z518⟩,Z1887,Z3428,(R (R Z6754 u74 74) u98 98)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7482,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u48 Z2255 48),Z3708,Z6943⟩,⟨⟨(R u96 Z1241 96),(R Z7595 u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z2757 u50 50),Z4071,(R Z7093 u82 82)⟩⟩,⟨⟨⟨Z284,(R (R (R Z7230 u21 21) u74 74) u85 85),Z284,Z284⟩,⟨(R u96 Z1604 96),Z7817,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z3206 u128 128),Z5637⟩,⟨⟨Z565,(R Z7361 u98 98),Z565,Z565⟩,(R Z1948 u46 46),Z3500,(R Z6801 u82 82)⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R (R Z7507 u21 21) u82 82) u85 85),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u112 (R u110 Z2385 110) 112),Z3773,(R Z6984 u89 89)⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z7639 u21 21) u85 85) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,(R (R Z2836 u115 115) u117 117),Z4330,(R (R Z7117 u21 21) u85 85)⟩⟩,⟨⟨⟨Z316,(R (R Z7256 u74 74) u98 98),Z316,Z316⟩,Z1723,Z3319,(R (R Z6301 u21 21) u85 85)⟩,⟨⟨Z626,(R Z7409 u82 82),Z626,Z626⟩,(R (R Z2027 u104 104) u111 111),Z3589,(R Z6835 u89 89)⟩,⟨⟨(R u116 Z1025 116),(R (R Z7529 u82 82) u98 98),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),Z3855,(R Z7050 u74 74)⟩,⟨⟨(R Z1408 u89 89),(R (R Z7659 u21 21) u85 85),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R (R Z2968 u50 50) u57 57),Z4458,Z7142⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z7184 u74 74),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1502,(R Z7702 u89 89),Z1502,Z1502⟩,(R Z3050 u115 115),Z4783⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z7307 u82 82),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1840,Z3380,Z6732⟩,⟨⟨(R u110 Z707 110),(R Z7441 u89 89),(R u110 Z707 110),(R u110 Z707 110)⟩,(R (R Z2158 u41 41) u46 46),Z3649,Z6881⟩,⟨⟨Z1193,(R (R Z7569 u21 21) u85 85),Z1193,Z1193⟩,(R u49 Z2693 49),Z3880,Z7077⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z7210 u74 74) u82 82),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1559 96),(R Z7760 u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z3131 u57 57),Z5588⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z7338 u21 21) u85 85),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z1897,Z3446,Z6771⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7488,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u110 (R u105 Z2326 105) 110),Z3724,(R Z6954 u82 82)⟩,⟨⟨(R Z1275 u9 9),Z7610,(R Z1275 u9 9),(R Z1275 u9 9)⟩,(R Z2783 u117 117),Z4146,Z7099⟩⟩,⟨⟨⟨Z291,(R (R (R Z7236 u21 21) u74 74) u85 85),Z291,Z291⟩,⟨(R u96 Z1608 96),Z7849,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3236,(R (R Z5981 u21 21) u85 85)⟩,⟨⟨Z573,Z7376,Z573,Z573⟩,(R (R Z1973 u98 98) u104 104),Z3506,(R Z6807 u89 89)⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R (R (R Z7511 u21 21) u82 82) u85 85),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,(R u112 (R u110 Z2389 110) 112),Z3820,Z7032⟩,⟨⟨Z1372,(R (R (R Z7643 u21 21) u85 85) u98 98),Z1372,Z1372⟩,(R u116 Z2867 116),Z4346,(R Z7124 u89 89)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z7264 u74 74),(R Z323 u3 3),(R Z323 u3 3)⟩,Z1765,Z3323,(R (R (R Z6449 u21 21) u85 85) u89 89)⟩,⟨⟨Z638,Z7415,Z638,Z638⟩,(R u105 Z2110 105),Z3614,(R Z6845 u98 98)⟩,⟨⟨Z1108,(R Z7535 u82 82),Z1108,Z1108⟩,(R u116 Z2666 116),Z3860,(R Z7054 u82 82)⟩,⟨⟨(R u32 Z1414 32),(R (R Z7665 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2996,Z4518,Z7149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7165,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1444 96),(R (R Z7681 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z3021 u51 51) u57 57),Z4587⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z7285 u74 74),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1791 u3 3) u51 51),Z3328,(R (R Z6473 u21 21) u85 85)⟩,⟨⟨Z657,(R (R Z7425 u21 21) u85 85),Z657,Z657⟩,(R u105 Z2125 105),Z3619,Z6853⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7544 u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u116 Z2671 116),Z3866,Z7059⟩⟩,⟨⟨⟨Z182,(R Z7194 u74 74),Z182,Z182⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7724 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u116 Z3080 116),Z4979⟩,⟨⟨Z475,(R Z7315 u82 82),Z475,Z475⟩,(R (R (R Z1866 u98 98) u104 104) u108 108),Z3413,Z6745⟩,⟨⟨Z749,(R Z7450 u98 98),Z749,Z749⟩,Z2209,Z3661,(R (R (R Z6905 u21 21) u74 74) u85 85)⟩,⟨⟨(R u32 Z1206 32),(R (R Z7576 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2743,Z3978,(R (R Z7084 u82 82) u89 89)⟩⟩,⟨⟨⟨Z257,(R Z7219 u74 74),Z257,Z257⟩,⟨(R u32 Z1579 32),(R Z7767 u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z3163,Z5610⟩,⟨⟨Z548,(R (R Z7343 u89 89) u98 98),Z548,Z548⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3463,Z6785⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7498 u82 82),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u105 Z2338 105),Z3762,(R (R Z6973 u21 21) u85 85)⟩,⟨⟨Z1312,Z7629,Z1312,Z1312⟩,(R Z2810 u51 51),Z4202,(R (R (R Z7108 u21 21) u85 85) u98 98)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z7243 u74 74) u89 89),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1648 96),(R (R Z3262 u111 111) u128 128),Z6149⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z7396,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,Z1993,Z3553,(R (R Z6824 u21 21) u85 85)⟩,⟨⟨Z991,(R (R Z7518 u82 82) u89 89),Z991,Z991⟩,(R u48 Z2407 48),Z3831,(R (R (R Z7041 u21 21) u74 74) u85 85)⟩,⟨⟨Z1382,(R (R (R Z7650 u21 21) u85 85) u98 98),Z1382,Z1382⟩,(R u113 Z2930 113),Z4426,(R Z7132 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7170,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1456 96),(R (R Z7685 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z3029,Z4618⟩,⟨⟨Z353,Z7294,Z353,Z353⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3351,(R (R Z6489 u21 21) u85 85)⟩,⟨⟨(R Z670 u69 69),(R (R Z7431 u21 21) u85 85),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u105 (R Z2133 u97 97) 105),Z3637,Z6862⟩,⟨⟨Z1148,(R Z7559 u82 82),Z1148,Z1148⟩,(R u116 (R Z2677 u115 115) 116),Z3871,Z7065⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z7201 u74 74),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1535 32),(R Z7732 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z3109,Z5235⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z7320 u21 21) u85 85),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,Z1875,Z3422,(R Z6751 u74 74)⟩,⟨⟨(R Z771 u80 80),Z7465,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u105 Z2231 105),Z3668,(R Z6932 u82 82)⟩,⟨⟨(R u96 Z1232 96),(R Z7583 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2754,Z4030,(R Z7090 u82 82)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1601 96),Z7813,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u110 Z3192 110),Z5634⟩,⟨⟨(R Z560 u67 67),(R Z7351 u89 89),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1934,Z3493,(R (R (R Z6794 u21 21) u82 82) u85 85)⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,(R u112 (R u110 Z2376 110) 112),Z3767,(R (R Z6979 u21 21) u85 85)⟩,⟨⟨Z1327,(R (R (R Z7634 u21 21) u85 85) u89 89),Z1327,Z1327⟩,Z2833,Z4311,(R (R Z7114 u21 21) u85 85)⟩⟩,⟨⟨⟨Z310,(R (R Z7252 u74 74) u98 98),Z310,Z310⟩,(R u49 (R u1 Z1669 1) 49),(R u48 (R u32 Z3284 32) 48),(R (R Z6193 u74 74) u98 98)⟩,⟨⟨Z620,(R Z7403 u82 82),Z620,Z620⟩,Z2016,Z3561,(R (R Z6828 u21 21) u85 85)⟩,⟨⟨(R u116 Z1022 116),(R (R Z7526 u82 82) u98 98),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u113 Z2508 113),Z3849,(R Z7045 u74 74)⟩,⟨⟨Z1403,(R (R Z7656 u21 21) u85 85),Z1403,Z1403⟩,Z2958,Z4442,(R Z7136 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R (R Z7176 u21 21) u74 74) u85 85),Z160,Z160⟩,⟨Z1479,(R (R Z7693 u89 89) u98 98),Z1479,Z1479⟩,(R Z3046 u115 115),Z4731⟩,⟨⟨Z380,Z7303,Z380,Z380⟩,Z1822,Z3359,(R (R Z6719 u21 21) u85 85)⟩,⟨⟨(R Z697 u46 46),(R Z7436 u89 89),(R Z697 u46 46),(R Z697 u46 46)⟩,Z2151,Z3644,Z6877⟩,⟨⟨Z1181,(R Z7566 u82 82),Z1181,Z1181⟩,(R u49 Z2686 49),Z3876,Z7069⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z7205 u74 74) u82 82) u98 98),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1556 96),(R Z7746 u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z3126 u57 57),Z5247⟩,⟨⟨Z519,(R (R (R Z7333 u21 21) u85 85) u98 98),Z519,Z519⟩,Z1892,Z3430,(R Z6756 u74 74)⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7483,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u48 Z2261 48),Z3712,Z6945⟩,⟨⟨(R u96 Z1242 96),(R Z7596 u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2759 u50 50),Z4123,(R Z7094 u82 82)⟩⟩,⟨⟨⟨Z286,(R (R (R Z7233 u21 21) u74 74) u85 85),Z286,Z286⟩,⟨(R u96 Z1605 96),Z7846,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z3211,Z5641⟩,⟨⟨Z567,Z7373,Z567,Z567⟩,(R u110 Z1958 110),Z3501,(R Z6803 u82 82)⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R (R Z7508 u21 21) u82 82) u85 85),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u112 (R u110 Z2386 110) 112),Z3774,(R Z6987 u89 89)⟩,⟨⟨Z1360,(R (R (R Z7640 u21 21) u85 85) u89 89),Z1360,Z1360⟩,(R (R Z2839 u115 115) u117 117),Z4334,(R (R Z7118 u89 89) u98 98)⟩⟩,⟨⟨⟨Z320,(R Z7257 u74 74),Z320,Z320⟩,(R (R Z1735 u2 2) u50 50),Z3320,(R (R (R Z6353 u21 21) u82 82) u85 85)⟩,⟨⟨Z628,(R (R Z7411 u21 21) u85 85),Z628,Z628⟩,(R (R Z2028 u104 104) u111 111),Z3591,(R Z6836 u89 89)⟩,⟨⟨(R u116 Z1035 116),(R (R Z7530 u82 82) u98 98),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u116 (R u113 Z2549 113) 116),Z3856,(R Z7051 u74 74)⟩,⟨⟨(R Z1409 u89 89),(R (R Z7662 u21 21) u85 85),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R (R Z2970 u50 50) u57 57),Z4462,Z7143⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z7188 u74 74) u82 82),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1508,(R Z7708 u89 89),Z1508,Z1508⟩,(R Z3051 u115 115),Z4826⟩,⟨⟨(R u65 Z443 65),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1841 u52 52),Z3384,(R (R Z6736 u21 21) u85 85)⟩,⟨⟨Z724,(R Z7442 u89 89),Z724,Z724⟩,(R u110 (R u105 Z2168 105) 110),Z3651,Z6882⟩,⟨⟨(R Z1196 u85 85),(R (R Z7570 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u49 Z2698 49),Z3881,Z7078⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z7211 u74 74) u82 82),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1560 96),(R Z7762 u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z3152 u117 117),Z5591⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z7339 u21 21) u85 85),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1899,Z3447,Z6777⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u110 (R u105 Z2327 105) 110),Z3756,(R Z6957 u82 82)⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z7611,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R Z2785 u117 117),Z4154,Z7103⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R (R Z7237 u21 21) u74 74) u85 85),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1642 32),Z7850,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3248,(R (R Z5983 u21 21) u85 85)⟩,⟨⟨Z574,Z7390,Z574,Z574⟩,Z1977,Z3510,(R (R (R Z6818 u21 21) u85 85) u89 89)⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R (R (R Z7512 u82 82) u89 89) u98 98),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R u112 (R u110 Z2390 110) 112),Z3821,(R Z7037 u74 74)⟩,⟨⟨Z1374,(R (R (R Z7644 u21 21) u85 85) u98 98),Z1374,Z1374⟩,(R (R Z2890 u104 104) u128 128),Z4354,(R Z7125 u89 89)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R Z7269 u74 74),(R Z326 u3 3),(R Z326 u3 3)⟩,Z1770,Z3324,(R (R (R Z6453 u21 21) u85 85) u98 98)⟩,⟨⟨(R Z639 u9 9),Z7419,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u105 Z2113 105),Z3615,(R Z6846 u98 98)⟩,⟨⟨Z1112,(R Z7536 u82 82),Z1112,Z1112⟩,(R u116 Z2667 116),Z3861,Z7055⟩,⟨⟨(R u32 Z1418 32),(R (R Z7666 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2997,Z4535,Z7150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z7166,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1445 96),(R (R Z7682 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z3023 u51 51) u57 57),Z4594⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z7288 u74 74),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1796,Z3333,(R (R Z6477 u21 21) u85 85)⟩,⟨⟨(R Z665 u69 69),(R (R Z7426 u21 21) u85 85),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u105 Z2128 105),Z3620,Z6858⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7545 u82 82),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u116 Z2673 116),Z3868,Z7060⟩⟩,⟨⟨⟨Z183,(R Z7197 u74 74),Z183,Z183⟩,⟨(R u32 Z1520 32),(R Z7726 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z3101 u108 108) u128 128),Z4984⟩,⟨⟨Z478,(R Z7317 u82 82),Z478,Z478⟩,Z1871,Z3417,Z6746⟩,⟨⟨Z761,(R Z7452 u98 98),Z761,Z761⟩,(R Z2212 u41 41),Z3663,(R (R Z6906 u74 74) u89 89)⟩,⟨⟨(R u32 Z1212 32),(R (R Z7577 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2744,Z3982,(R (R Z7085 u82 82) u98 98)⟩⟩,⟨⟨⟨Z261,(R Z7222 u74 74),Z261,Z261⟩,⟨(R u32 Z1582 32),Z7773,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z3181 u46 46),Z5618⟩,⟨⟨Z550,(R Z7345 u89 89),Z550,Z550⟩,Z1924,Z3488,Z6788⟩,⟨⟨Z894,(R Z7499 u82 82),Z894,Z894⟩,(R u105 Z2339 105),Z3763,(R (R Z6974 u21 21) u85 85)⟩,⟨⟨Z1315,Z7630,Z1315,Z1315⟩,(R Z2813 u51 51),Z4211,(R (R Z7109 u21 21) u85 85)⟩⟩,⟨⟨⟨Z300,(R (R Z7245 u74 74) u89 89),Z300,Z300⟩,(R u96 Z1649 96),(R u48 (R u32 Z3274 32) 48),Z6151⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z7399 u21 21) u82 82) u85 85),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,Z1996,Z3555,(R (R Z6825 u21 21) u85 85)⟩,⟨⟨Z992,(R (R Z7519 u82 82) u89 89),Z992,Z992⟩,(R u48 Z2411 48),Z3842,(R (R Z7042 u74 74) u89 89)⟩,⟨⟨Z1385,(R (R (R Z7651 u21 21) u85 85) u98 98),Z1385,Z1385⟩,(R u113 (R u105 Z2933 105) 113),Z4430,(R Z7133 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z7171,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u96 Z1458 96),(R (R Z7686 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z3032,Z4671⟩,⟨⟨Z354,(R (R Z7295 u21 21) u85 85),Z354,Z354⟩,Z1818,Z3352,(R (R Z6491 u21 21) u85 85)⟩,⟨⟨Z671,(R (R Z7432 u21 21) u85 85),Z671,Z671⟩,(R u105 (R Z2134 u97 97) 105),Z3639,Z6874⟩,⟨⟨Z1167,(R Z7560 u82 82),Z1167,Z1167⟩,(R u116 (R Z2678 u115 115) 116),Z3872,Z7066⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z7202 u74 74) u82 82),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1546 96),(R Z7738 u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z3114,Z5240⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z7324,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1881,Z3424,(R (R (R Z6752 u21 21) u74 74) u85 85)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7467,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R (R Z2240 u108 108) u111 111),Z3670,(R (R Z6934 u21 21) u85 85)⟩,⟨⟨(R u96 Z1235 96),(R Z7587 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2755 u50 50),Z4047,(R Z7091 u82 82)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1602 96),Z7815,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u110 Z3201 110),Z5635⟩,⟨⟨(R Z562 u67 67),(R Z7352 u89 89),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1936,Z3495,(R (R Z6795 u82 82) u89 89)⟩,⟨⟨Z936,(R (R (R Z7503 u21 21) u82 82) u85 85),Z936,Z936⟩,(R u112 (R u110 Z2377 110) 112),Z3769,(R (R Z6980 u21 21) u85 85)⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z7635 u21 21) u85 85) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R (R Z2834 u115 115) u117 117),Z4318,(R (R Z7115 u21 21) u85 85)⟩⟩,⟨⟨⟨Z314,(R (R Z7254 u74 74) u98 98),Z314,Z314⟩,(R u49 (R u1 Z1675 1) 49),Z3317,(R (R Z6195 u74 74) u98 98)⟩,⟨⟨Z621,(R Z7406 u82 82),Z621,Z621⟩,Z2019,Z3578,(R (R Z6829 u89 89) u98 98)⟩,⟨⟨Z1023,(R (R Z7527 u82 82) u98 98),Z1023,Z1023⟩,(R u113 Z2510 113),Z3852,(R Z7048 u74 74)⟩,⟨⟨Z1404,(R (R Z7657 u21 21) u85 85),Z1404,Z1404⟩,Z2962,Z4450,Z7137⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z7178 u74 74) u98 98),Z161,Z161⟩,⟨Z1485,(R (R Z7694 u89 89) u98 98),Z1485,Z1485⟩,(R Z3047 u115 115),Z4739⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z7305,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1831,Z3372,(R Z6720 u89 89)⟩,⟨⟨Z705,(R Z7439 u89 89),Z705,Z705⟩,Z2156,Z3645,Z6878⟩,⟨⟨Z1191,(R (R (R Z7567 u21 21) u85 85) u89 89),Z1191,Z1191⟩,(R u49 Z2687 49),Z3878,(R (R Z7070 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z7206 u74 74) u82 82),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1557 96),(R Z7747 u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z3127 u57 57),Z5445⟩,⟨⟨Z522,(R (R Z7334 u21 21) u85 85),Z522,Z522⟩,Z1894,Z3437,(R Z6761 u74 74)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7484,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2295,Z3719,(R (R (R Z6947 u21 21) u82 82) u85 85)⟩,⟨⟨(R u96 Z1244 96),Z7608,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2776,Z4130,(R (R Z7095 u21 21) u85 85)⟩⟩,⟨⟨⟨Z288,(R (R (R Z7234 u21 21) u74 74) u85 85),Z288,Z288⟩,⟨(R u96 Z1606 96),Z7847,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z3222,Z5662⟩,⟨⟨Z568,Z7374,Z568,Z568⟩,(R u110 Z1959 110),Z3503,(R Z6805 u82 82)⟩,⟨⟨Z967,(R (R (R Z7509 u21 21) u82 82) u85 85),Z967,Z967⟩,(R u112 (R u110 Z2387 110) 112),Z3810,(R Z6993 u98 98)⟩,⟨⟨Z1362,(R (R (R Z7641 u21 21) u85 85) u89 89),Z1362,Z1362⟩,Z2840,Z4338,(R Z7120 u89 89)⟩⟩,⟨⟨⟨(R Z321 u3 3),(R Z7260 u74 74),(R Z321 u3 3),(R Z321 u3 3)⟩,(R (R Z1736 u2 2) u50 50),Z3321,(R (R Z6401 u21 21) u85 85)⟩,⟨⟨Z632,(R Z7412 u89 89),Z632,Z632⟩,(R u48 Z2041 48),Z3594,(R Z6839 u98 98)⟩,⟨⟨Z1095,(R Z7531 u82 82),Z1095,Z1095⟩,(R u116 (R u113 Z2550 113) 116),Z3858,(R Z7052 u74 74)⟩,⟨⟨(R Z1410 u89 89),(R (R Z7663 u21 21) u85 85),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R (R Z2971 u50 50) u57 57),Z4471,Z7144⟩⟩⟩,⟨⟨⟨⟨Z178,(R (R (R Z7190 u21 21) u74 74) u85 85),Z178,Z178⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7709 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z3052,Z4831⟩,⟨⟨(R u105 (R u65 Z447 65) 105),(R (R Z7309 u82 82) u89 89),(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,(R Z1842 u52 52),Z3385,(R Z6737 u89 89)⟩,⟨⟨Z735,(R Z7443 u89 89),Z735,Z735⟩,Z2189,Z3653,(R Z6884 u74 74)⟩,⟨⟨(R Z1197 u85 85),(R (R Z7573 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2734,Z3883,Z7079⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z7213 u74 74) u82 82),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1573 32),(R Z7763 u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z3153 u117 117),Z5592⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7340 u21 21) u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R (R Z1919 u69 69) u97 97),Z3452,Z6778⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7491 u82 82) u98 98),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u110 (R u105 Z2328 105) 110),Z3759,(R (R Z6959 u21 21) u85 85)⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z7626,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,Z2787,Z4182,Z7104⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R (R Z7238 u74 74) u89 89) u98 98),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1643 96),Z7851,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z3258 u111 111) u128 128),(R (R Z6053 u21 21) u85 85)⟩,⟨⟨Z580,Z7391,Z580,Z580⟩,Z1987,Z3531,(R (R (R Z6819 u21 21) u85 85) u98 98)⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R (R Z7513 u82 82) u89 89),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R u110 Z2399 110),Z3823,(R Z7038 u74 74)⟩,⟨⟨Z1375,(R (R (R Z7647 u21 21) u85 85) u98 98),Z1375,Z1375⟩,(R u113 Z2921 113),Z4362,(R Z7126 u89 89)⟩⟩,⟨⟨⟨Z335,(R Z7270 u74 74),Z335,Z335⟩,(R Z1787 u3 3),Z3325,(R (R Z6457 u21 21) u85 85)⟩,⟨⟨(R Z640 u9 9),Z7421,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u105 Z2116 105),Z3616,(R Z6847 u98 98)⟩,⟨⟨Z1113,(R Z7538 u82 82),Z1113,Z1113⟩,(R u116 Z2668 116),Z3862,(R (R Z7056 u21 21) u85 85)⟩,⟨⟨(R u32 Z1420 32),(R (R Z7678 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2999,Z4546,Z7151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z7167,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1446 96),(R (R Z7683 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z3025 u51 51) u57 57),Z4606⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z7289 u74 74),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3337,(R (R Z6481 u21 21) u85 85)⟩,⟨⟨(R Z666 u69 69),(R (R Z7429 u21 21) u85 85),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u105 (R Z2130 u97 97) 105),Z3632,Z6860⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z7557 u82 82),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u116 (R Z2675 u115 115) 116),Z3869,Z7063⟩⟩,⟨⟨⟨Z186,(R Z7198 u74 74),Z186,Z186⟩,⟨(R u32 Z1521 32),(R Z7729 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z3105,Z4985⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z7318 u82 82),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,Z1873,Z3418,(R Z6748 u74 74)⟩,⟨⟨Z762,Z7458,Z762,Z762⟩,(R u105 Z2229 105),Z3665,(R (R Z6920 u21 21) u85 85)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7578 u89 89) u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2748,Z3990,(R Z7086 u82 82)⟩⟩,⟨⟨⟨Z262,(R Z7223 u74 74),Z262,Z262⟩,⟨(R u96 Z1599 96),Z7789,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z3182 u46 46),Z5632⟩,⟨⟨Z557,(R Z7348 u89 89),Z557,Z557⟩,Z1930,Z3489,Z6789⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z7500 u82 82),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,(R u105 Z2340 105),Z3764,(R (R Z6977 u21 21) u85 85)⟩,⟨⟨Z1316,Z7631,Z1316,Z1316⟩,Z2821,Z4247,(R (R Z7110 u21 21) u85 85)⟩⟩,⟨⟨⟨Z303,(R (R Z7247 u74 74) u89 89),Z303,Z303⟩,(R u96 Z1652 96),(R u48 (R u32 Z3280 32) 48),(R (R (R Z6185 u21 21) u74 74) u85 85)⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z7400 u82 82) u89 89),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,Z1997,Z3559,(R (R Z6826 u21 21) u85 85)⟩,⟨⟨(R Z1014 u52 52),(R (R Z7522 u82 82) u98 98),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u48 (R Z2471 u46 46) 48),Z3847,(R (R Z7043 u74 74) u98 98)⟩,⟨⟨Z1394,(R (R Z7652 u21 21) u85 85),Z1394,Z1394⟩,(R u113 (R u105 Z2936 105) 113),Z4434,(R Z7134 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z141,Z7172,Z141,Z141⟩,⟨Z1466,(R (R Z7687 u21 21) u85 85),Z1466,Z1466⟩,Z3035,Z4707⟩,⟨⟨Z359,(R Z7297 u98 98),Z359,Z359⟩,Z1819,Z3353,Z6621⟩,⟨⟨Z676,(R (R Z7433 u21 21) u85 85),Z676,Z676⟩,(R u105 (R Z2135 u97 97) 105),Z3641,Z6875⟩,⟨⟨(R Z1172 u21 21),(R Z7561 u82 82),(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R u116 (R Z2679 u115 115) 116),Z3874,Z7067⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1547 96),(R Z7740 u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z3115,Z5241⟩,⟨⟨Z512,Z7329,Z512,Z512⟩,Z1886,Z3427,(R (R Z6753 u74 74) u89 89)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7480,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u48 Z2253 48),Z3672,Z6942⟩,⟨⟨(R u96 Z1236 96),(R Z7589 u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2756 u50 50),Z4062,(R Z7092 u82 82)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R (R Z7229 u21 21) u74 74) u85 85),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1603 96),Z7816,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u110 Z3204 110),Z5636⟩,⟨⟨(R Z564 u67 67),(R Z7360 u98 98),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1943,Z3496,(R (R Z6796 u82 82) u98 98)⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R (R Z7504 u21 21) u82 82) u85 85),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u112 (R u110 Z2378 110) 112),Z3771,(R (R Z6981 u21 21) u85 85)⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z7638 u21 21) u85 85) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,(R (R Z2835 u115 115) u117 117),Z4326,(R (R Z7116 u21 21) u85 85)⟩⟩,⟨⟨⟨Z315,(R (R Z7255 u74 74) u98 98),Z315,Z315⟩,(R u49 (R u1 Z1678 1) 49),Z3318,(R (R Z6245 u21 21) u85 85)⟩,⟨⟨Z622,(R Z7408 u82 82),Z622,Z622⟩,Z2022,Z3579,(R Z6834 u89 89)⟩,⟨⟨(R u116 Z1024 116),(R (R Z7528 u82 82) u98 98),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u113 Z2519 113),Z3854,(R Z7049 u74 74)⟩,⟨⟨Z1406,(R (R Z7658 u21 21) u85 85),Z1406,Z1406⟩,Z2965,Z4454,Z7140⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z7180 u74 74),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1490 u21 21),(R (R Z7696 u89 89) u98 98),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R Z3049 u115 115),Z4772⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z7306,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,Z1833,Z3375,(R Z6731 u74 74)⟩,⟨⟨(R u110 Z706 110),(R Z7440 u89 89),(R u110 Z706 110),(R u110 Z706 110)⟩,(R (R Z2157 u41 41) u46 46),Z3647,Z6880⟩,⟨⟨Z1192,(R (R (R Z7568 u21 21) u85 85) u98 98),Z1192,Z1192⟩,(R u49 Z2692 49),Z3879,(R Z7071 u89 89)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7207 u74 74) u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1558 96),(R Z7759 u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z3130 u57 57),Z5587⟩,⟨⟨Z531,(R (R Z7335 u21 21) u85 85),Z531,Z531⟩,Z1896,Z3445,(R (R Z6767 u21 21) u85 85)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7485,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2315,Z3722,(R (R Z6948 u82 82) u89 89)⟩,⟨⟨(R u96 Z1247 96),Z7609,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2781 u117 117),Z4138,Z7098⟩⟩,⟨⟨⟨Z289,(R (R (R Z7235 u21 21) u74 74) u85 85),Z289,Z289⟩,⟨(R u96 Z1607 96),Z7848,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3234,Z5862⟩,⟨⟨Z569,Z7375,Z569,Z569⟩,Z1960,Z3505,(R (R Z6806 u21 21) u85 85)⟩,⟨⟨(R Z984 u115 115),(R (R (R Z7510 u21 21) u82 82) u85 85),(R Z984 u115 115),(R Z984 u115 115)⟩,(R u112 (R u110 Z2388 110) 112),Z3813,(R Z7000 u98 98)⟩,⟨⟨Z1371,(R (R (R Z7642 u21 21) u85 85) u89 89),Z1371,Z1371⟩,(R Z2866 u52 52),Z4342,(R Z7123 u89 89)⟩⟩,⟨⟨⟨(R Z322 u3 3),(R Z7262 u74 74),(R Z322 u3 3),(R Z322 u3 3)⟩,(R (R Z1737 u2 2) u50 50),Z3322,(R (R Z6403 u21 21) u85 85)⟩,⟨⟨Z633,(R Z7413 u98 98),Z633,Z633⟩,(R u48 Z2050 48),Z3613,(R Z6840 u98 98)⟩,⟨⟨Z1107,(R Z7534 u82 82),Z1107,Z1107⟩,(R u113 Z2553 113),Z3859,Z7053⟩,⟨⟨(R Z1412 u89 89),(R (R Z7664 u21 21) u85 85),(R Z1412 u89 89),(R Z1412 u89 89)⟩,Z2993,Z4478,Z7147⟩⟩⟩,⟨⟨⟨⟨Z179,(R (R Z7191 u74 74) u89 89),Z179,Z179⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7710 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R Z3077 u52 52),Z4924⟩,⟨⟨(R u105 (R u65 Z450 65) 105),(R (R Z7310 u82 82) u98 98),(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,(R Z1843 u52 52),Z3397,Z6743⟩,⟨⟨Z736,(R Z7448 u98 98),Z736,Z736⟩,Z2197,Z3654,Z6886⟩,⟨⟨(R Z1198 u85 85),(R (R Z7574 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2738,Z3885,(R Z7082 u82 82)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7215 u21 21) u74 74) u85 85),Z247,Z247⟩,⟨(R u32 Z1574 32),(R Z7765 u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z3156 u117 117),Z5597⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7341 u21 21) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3456,(R Z6779 u82 82)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7493 u82 82),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u110 Z2329 110),Z3760,(R (R (R Z6971 u21 21) u85 85) u89 89)⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z7627,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,Z2795,Z4186,Z7105⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z7239 u74 74) u89 89),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1644 96),(R (R Z3260 u111 111) u128 128),(R (R Z6055 u21 21) u85 85)⟩,⟨⟨Z590,Z7394,Z590,Z590⟩,Z1989,Z3536,(R (R Z6820 u21 21) u85 85)⟩,⟨⟨Z989,(R (R Z7514 u82 82) u89 89),Z989,Z989⟩,(R u48 Z2405 48),Z3824,(R (R Z7039 u74 74) u82 82)⟩,⟨⟨Z1376,(R (R (R Z7648 u21 21) u85 85) u98 98),Z1376,Z1376⟩,(R u113 Z2924 113),Z4367,(R Z7127 u89 89)⟩⟩,⟨⟨⟨Z336,(R Z7271 u74 74),Z336,Z336⟩,(R (R Z1788 u3 3) u51 51),Z3326,(R (R Z6461 u21 21) u85 85)⟩,⟨⟨(R Z644 u9 9),(R (R (R Z7423 u21 21) u85 85) u89 89),(R Z644 u9 9),(R Z644 u9 9)⟩,(R u105 Z2121 105),Z3617,Z6848⟩,⟨⟨Z1114,(R Z7542 u82 82),Z1114,Z1114⟩,(R u116 Z2669 116),Z3863,(R Z7057 u89 89)⟩,⟨⟨(R u32 Z1424 32),(R (R Z7679 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z3009,Z4547,Z7163⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23114 ok23114)
