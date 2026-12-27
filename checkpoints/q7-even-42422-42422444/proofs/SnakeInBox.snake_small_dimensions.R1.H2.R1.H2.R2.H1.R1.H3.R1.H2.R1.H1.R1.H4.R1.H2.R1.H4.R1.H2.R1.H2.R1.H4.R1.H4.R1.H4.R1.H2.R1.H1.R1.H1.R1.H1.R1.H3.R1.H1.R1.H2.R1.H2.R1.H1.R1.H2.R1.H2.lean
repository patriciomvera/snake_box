import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s29913 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 8043600154838469885976) (lf 1138823) (lf 1138823)) (node (lf 7315234829) (lf 8043618184630142189620) (lf 7315234829) (lf 7315234829)) (node (lf 133605361361107) (lf 1157552658589745188) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306077753) (lf 1107996566926999572) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 113809185431687) (lf 6862999529118679597084) (lf 113809185431687) (lf 113809185431687)) (node (lf 65424633159703) (lf 927853680941187148) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368537) (lf 945832893064773640) (lf 14564368537) (lf 14564368537)) (node (lf 3522841) (lf 7748542328248197529636) (lf 3522841) (lf 3522841))) (node (node (lf 118759605141657) (lf 918821193724297246) (lf 118759605141657) (lf 118759605141657)) (node (lf 8523341855) (lf 91262015512584) (lf 8523341855) (lf 8523341855)) (node (lf 14966972575) (lf 1107993268392067080) (lf 14966972575) (lf 14966972575)) (lf 3375485)) (node (node (lf 8191210140627843072142) (lf 7600977387255553949740) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5235114059) (lf 141297579147284) (lf 5235114059) (lf 5235114059)) (node (lf 8523751503) (lf 6051207674188580175886) (lf 8523751503) (lf 8523751503)) (lf 6420169582758764707864))) (node (node (node (lf 1171591) (lf 900803496814116888) (lf 1171591) (lf 1171591)) (node (lf 3154436111) (lf 927841587118587958) (lf 3154436111) (lf 3154436111)) (node (lf 102762089264516544363790356) (lf 1157552658723962918) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138004481663163) (lf 7748371183765775745046) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 26939175854089) (lf 8043708243428550230044) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825541145) (lf 963883578411368526) (lf 3825541145) (lf 3825541145)) (node (lf 138003542139091) (lf 90162369560584) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522857) (lf 9003056034351061729318) (lf 3522857) (lf 3522857))) (node (node (lf 120409073885339) (lf 774711502401011752) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 141304022384648) (lf 1564857) (lf 1564857)) (node (lf 2105561) (lf 6124958620587021942796) (lf 2105561) (lf 2105561)) (lf 6420169578360718196752)) (node (node (lf 12080971941) (lf 7822230230848925761582) (lf 12080971941) (lf 12080971941)) (node (lf 1053962173398212746) (lf 135250735710228) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16443662547) (lf 9002956941965119864846) (lf 16443662547) (lf 16443662547)) (lf 8043492068447412797464))) (node (node (node (lf 13624270987) (lf 83571340345368) (lf 13624270987) (lf 13624270987)) (node (lf 12550840467) (lf 918836587021303866) (lf 12550840467) (lf 12550840467)) (node (lf 48934106587159) (lf 1157552661139882058) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672658288700) (lf 9076843001849941131286) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46731190542357) (lf 6862945487022662680606) (lf 46731190542357) (lf 46731190542357)) (node (lf 8254873627) (lf 981902374967394390) (lf 8254873627) (lf 8254873627)) (node (lf 9224371956382669815962) (lf 1125982378402168840) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506497) (lf 9224480030123436720196) (lf 3506497) (lf 3506497))) (node (node (lf 51129237069837) (lf 7896107275837910876200) (lf 51129237069837) (lf 51129237069837)) (node (lf 116561924391109) (lf 1157532865769537548) (lf 116561924391109) (lf 116561924391109)) (node (lf 62129453998121) (lf 1125976880844013580) (lf 62129453998121) (lf 62129453998121)) (lf 7527046280379342618640)) (node (node (lf 1035927981531660455) (lf 9150485876150976970798) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 130305886871693) (lf 1157515274522755098) (lf 130305886871693) (lf 130305886871693)) (node (lf 68177573347380) (lf 945840589646282772) (lf 68177573347380) (lf 68177573347380)) (lf 756688307798474776))) (node (node (node (lf 112711552966797) (lf 9150296715071022415900) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716799950966136868) (lf 1116994970223247418) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1777753) (lf 1157562558757945448) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 7748515301152875118618) (lf 2105593) (lf 2105593))) (node (node (lf 6715326495144419672198) (lf 6863008537417445982238) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8389107741) (lf 141300398063649) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 1098968476816801800) (lf 14832803997) (lf 14832803997)) (lf 3473761)) (node (node (lf 34636696870927) (lf 6862972516317008347180) (lf 34636696870927) (lf 34636696870927)) (node (lf 126457663258758) (lf 747686058359308302) (lf 126457663258758) (lf 126457663258758)) (node (lf 137454793089226) (lf 9002758782482003574796) (lf 137454793089226) (lf 137454793089226)) (lf 7896125277042280857616)) (node (node (lf 128104447402149) (lf 9150539919346505515054) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965263) (lf 1107974029354909722) (lf 7583965263) (lf 7583965263)) (node (lf 136905775538391) (lf 909818389160312852) (lf 136905775538391) (lf 136905775538391)) (lf 783709905562746904)))) (node (node (node (node (lf 106505) (lf 7379535382582227583000) (lf 106505) (lf 106505)) (node (lf 130303739076749) (lf 981883682330198068) (lf 130303739076749) (lf 130303739076749)) (node (lf 1089990970954121427) (lf 1157559255659610148) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775456473) (lf 1098993765584617492) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 96217938911371) (lf 7379535384781250838556) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819292327) (lf 963882477960216652) (lf 12819292327) (lf 12819292327)) (node (lf 1794139) (lf 1107962482066030600) (lf 1794139) (lf 1794139)) (node (lf 3473693) (lf 8560235096289913225252) (lf 3473693) (lf 3473693))) (node (node (lf 50031738724379) (lf 9150512888952648220702) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 141300398063624) (lf 12819292335) (lf 12819292335)) (node (lf 1056861) (lf 1107996566926999560) (lf 1056861) (lf 1056861)) (lf 3473789)) (node (node (lf 270361) (lf 918828890305691692) (lf 270361) (lf 270361)) (node (lf 129206509478091) (lf 141298384551956) (lf 129206509478091) (lf 129206509478091)) (node (lf 8456634446) (lf 7231862345302922264590) (lf 8456634446) (lf 8456634446)) (lf 8043483061248158040088))) (node (node (node (lf 1677860873) (lf 8043708241229526974488) (lf 1677860873) (lf 1677860873)) (node (lf 11745411214) (lf 981884781841825846) (lf 11745411214) (lf 11745411214)) (node (lf 121510330785989) (lf 1157562554328760358) (lf 121510330785989) (lf 121510330785989)) (node (lf 138004414546106) (lf 7453367393773962166294) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 82209907429036952849072136) (lf 963856089681149980) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 1117005965339525198) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356819) (lf 115454224007176) (lf 138003676356819) (lf 138003676356819)) (node (lf 3457325) (lf 8560199085085080240196) (lf 3457325) (lf 3457325))) (node (node (lf 120409073901723) (lf 7895990182247599030312) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548449) (lf 88520081440780) (lf 1548449) (lf 1548449)) (node (lf 1990887) (lf 9002650696090946486284) (lf 1990887) (lf 1990887)) (lf 8043483056850111528976)) (node (node (lf 29689901285415) (lf 819750797209681966) (lf 29689901285415) (lf 29689901285415)) (node (lf 42336231399437) (lf 725164212468531222) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023667) (lf 738672804676943892) (lf 2023667) (lf 2023667)) (lf 711652312464211992))) (node (node (node (lf 1946296333) (lf 6198817663272125448220) (lf 1946296333) (lf 1946296333)) (node (lf 16308986039) (lf 927843786276061242) (lf 16308986039) (lf 16308986039)) (node (lf 65427317907479) (lf 1157560357721391178) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827243728991) (lf 9076897045045469675542) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 30238650343447) (lf 6862963501421172195358) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845889723) (lf 1117010363654537302) (lf 16845889723) (lf 16845889723)) (node (lf 8389369947) (lf 909811792090447880) (lf 8389369947) (lf 8389369947)) (lf 3457353)) (node (node (lf 85837127663781805736280084) (lf 918826691282436136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14228750533) (lf 1157552656979132428) (lf 14228750533) (lf 14228750533)) (node (lf 61579698176040) (lf 6051225687487578062860) (lf 61579698176040) (lf 61579698176040)) (lf 7527055287578597376016)) (node (node (lf 1384489) (lf 8043699246124900122670) (lf 1384489) (lf 1384489)) (node (lf 990904631520952460) (lf 882790198017556506) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136355885498548) (lf 1107970178647539732) (lf 136355885498548) (lf 136355885498548)) (lf 6420241640352802766872))) (node (node (node (lf 918828892453707914) (lf 7379454319987958022172) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12685058213) (lf 1116994970625966138) (lf 12685058213) (lf 12685058213)) (node (lf 5973385289) (lf 1157562559026380908) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 9224254827052323602458) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551489900678) (lf 7527109338470707314718) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058221) (lf 141303753916449) (lf 12685058221) (lf 12685058221)) (node (lf 6376087631) (lf 909818389160312840) (lf 6376087631) (lf 6376087631)) (lf 3408241)) (node (node (lf 52228882882575) (lf 8043564137036567134252) (lf 52228882882575) (lf 52228882882575)) (node (lf 57729259970569) (lf 1157536164438687758) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 8560235083095773691916) (lf 62129722466349) (lf 62129722466349)) (lf 927820695592353808)) (node (node (lf 127555698237604) (lf 9150548926545760272430) (lf 127555698237604) (lf 127555698237604)) (node (lf 5436448785) (lf 747687700647411745) (lf 5436448785) (lf 5436448785)) (node (lf 135805189939383) (lf 1098969576328445972) (lf 135805189939383) (lf 135805189939383)) (lf 6715425574329711493144)))) (node (node (node (node (lf 172045) (lf 837753101896597528) (lf 172045) (lf 172045)) (node (lf 1062952877763625100) (lf 98964503232564) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1089990970954113170) (lf 882796790993436705) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9445854496202495295672) (lf 1099008059235991572) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6420178585566483398790) (lf 9150422815860589019164) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135801968320663) (lf 981896877409255500) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905947) (lf 747675606019325960) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408159) (lf 9003056033251550101540) (lf 3408159) (lf 3408159))) (node (node (lf 87421711769747) (lf 981871587702292510) (lf 87421711769747) (lf 87421711769747)) (node (lf 516157) (lf 127554154201096) (lf 516157) (lf 516157)) (node (lf 106390194915959185433296928) (lf 1108000964973576200) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3383707)) (node (node (lf 1319065) (lf 981879284283686956) (lf 1319065) (lf 1319065)) (node (lf 129206375243915) (lf 141300800765972) (lf 129206375243915) (lf 129206375243915)) (node (lf 7584194665) (lf 7231871352502177021966) (lf 7584194665) (lf 7584194665)) (lf 6641539518842936737816))) (node (node (node (lf 22541666230281) (lf 7896161310237346398232) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 100063880544310) (lf 3288702993) (lf 3288702993)) (node (lf 9003002018649834406084) (lf 1157540566109143108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727732084829) (lf 9224254824853300346902) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10738606220) (lf 981870489130188828) (lf 10738606220) (lf 10738606220)) (node (lf 12416622745) (lf 1117005965742243918) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 135247849226248) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 8560235113882099269700) (lf 3359031) (lf 3359031))) (node (node (lf 8043618172539944263826) (lf 7379508369780556333096) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 2105505) (lf 725164211797442572) (lf 2105505) (lf 2105505)) (node (lf 1908967) (lf 747674506507747340) (lf 1908967) (lf 1908967)) (lf 6862900443329807499280)) (node (node (lf 100617059377319) (lf 7600896323561772761134) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551661581) (lf 1044923634303172630) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 1044917583901540372) (lf 2007157) (lf 2007157)) (lf 6715371531134182948888))) (node (node (node (lf 42334217805837) (lf 6862900449926877265948) (lf 42334217805837) (lf 42334217805837)) (node (lf 133053390700724) (lf 8043744288718243676218) (lf 133053390700724) (lf 133053390700724)) (node (lf 14564384919) (lf 1157554860700041298) (lf 14564384919) (lf 14564384919)) (node (lf 8523800671) (lf 7231862351899992031258) (lf 8523800671) (lf 8523800671))) (node (node (lf 29688827412503) (lf 6862972508620426952734) (lf 29688827412503) (lf 29688827412503)) (node (lf 4094124085) (lf 1117012562677792858) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 1107970178647539720) (lf 6241820701) (lf 6241820701)) (lf 3457357)) (node (node (lf 121506572230797) (lf 981877086065737768) (lf 121506572230797) (lf 121506572230797)) (node (lf 15503909065) (lf 1157562552583929868) (lf 15503909065) (lf 15503909065)) (node (lf 136355080093896) (lf 6125057699778824273932) (lf 136355080093896) (lf 136355080093896)) (lf 783705508455759888)) (node (node (lf 31338833174537) (lf 7822347324439237607470) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465227) (lf 945840589646340122) (lf 5436465227) (lf 5436465227)) (node (lf 69827109511255) (lf 909817289648668692) (lf 69827109511255) (lf 69827109511255)) (lf 6715398552731947221016))) (node (node (node (lf 43432789811215) (lf 8043555121041219354652) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859460773) (lf 927851482857455688) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973286937) (lf 1157562559697469558) (lf 5973286937) (lf 5973286937)) (node (lf 3408145) (lf 7748380198661611896868) (lf 3408145) (lf 3408145))) (node (node (lf 84626873552489231146975240) (lf 837756399626174494) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4228341815) (lf 88520215609352) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 1098969576328445960) (lf 8523604047) (lf 8523604047)) (lf 3506545)) (node (node (lf 86441664369572614550798350) (lf 7527091331768779194412) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14564270277) (lf 1157554856136638478) (lf 14564270277) (lf 14564270277)) (node (lf 61579966644268) (lf 747675606019375118) (lf 61579966644268) (lf 61579966644268)) (lf 981863892060422160)) (node (node (lf 376876) (lf 981880384734838830) (lf 376876) (lf 376876)) (node (lf 1728595) (lf 882795691481792545) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 945863679390810132) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 7896017195049270280216)))) (node (node (node (node (lf 565269) (lf 8043681219631762702360) (lf 565269) (lf 565269)) (node (lf 3154436111) (lf 918834387998048310) (lf 3154436111) (lf 3154436111)) (node (lf 64327135158341) (lf 909818394999078950) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727731871803) (lf 8559982887014198624278) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7600842271574581174406) (lf 8043699236229295472668) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825655833) (lf 1117004866096398412) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694811) (lf 1098956382188716040) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522847) (lf 9002920926362240368678) (lf 3522847) (lf 3522847))) (node (node (lf 102814874558611) (lf 1116979577060458526) (lf 102814874558611) (lf 102814874558611)) (node (lf 466993) (lf 134151224066056) (lf 466993) (lf 466993)) (node (lf 1826977) (lf 1108015258624950280) (lf 1826977) (lf 1826977)) (lf 6420151563962208682000)) (node (node (lf 99517413531813) (lf 94566322405420) (lf 99517413531813) (lf 99517413531813)) (node (lf 1053962173398221003) (lf 141302814277652) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7584161841) (lf 7748542316153569624078) (lf 7584161841) (lf 7584161841)) (lf 7526983234382605828120))) (node (node (node (lf 9597722763) (lf 981868289972715544) (lf 9597722763) (lf 9597722763)) (node (lf 7583703057) (lf 8043681238323460374586) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269653364932) (lf 1157560357318737988) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329366109) (lf 9076707893861119770646) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269907) (lf 1116978477951549468) (lf 1269907) (lf 1269907)) (node (lf 16711622809) (lf 1117009264277127252) (lf 16711622809) (lf 16711622809)) (node (lf 8191345281055680184474) (lf 882787994900283400) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375425) (lf 9224317900536851087428) (lf 3375425) (lf 3375425))) (node (node (lf 1286173) (lf 837761897989619752) (lf 1286173) (lf 1286173)) (node (lf 5167980613) (lf 1157515273583230988) (lf 5167980613) (lf 5167980613)) (node (lf 1892519) (lf 1044912086343385100) (lf 1892519) (lf 1892519)) (lf 6420223621556246741008)) (node (node (lf 127005875314855) (lf 837765196658720814) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886871749) (lf 1157560354231730198) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329169461) (lf 738675003700232212) (lf 68727329169461) (lf 68727329169461)) (lf 7600815246673852039192))) (node (node (node (lf 112710479093899) (lf 7822131141761518780444) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 981886980865081402) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 1157554862176436328) (lf 14430134423) (lf 14430134423)) (node (lf 1056895) (lf 9224110711864247484442) (lf 1056895) (lf 1056895))) (node (node (lf 118209782161559) (lf 783713204097630238) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074909) (lf 136347898544240) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 909817289648668680) (lf 14832853205) (lf 14832853205)) (lf 3359067)) (node (node (lf 1302559) (lf 92367433367592) (lf 1302559) (lf 1302559)) (node (lf 14430101639) (lf 725164211931660302) (lf 14430101639) (lf 14430101639)) (node (lf 136355079848104) (lf 8560027917512914272268) (lf 136355079848104) (lf 136355079848104)) (lf 837748703850086416)) (node (node (lf 89462576903014139050622984) (lf 927837189072076846) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14966972619) (lf 1062938033081122842) (lf 14966972619) (lf 14966972619)) (node (lf 69277286588502) (lf 1098968476816801812) (lf 69277286588502) (lf 69277286588502)) (lf 7600842268271616311320))) (node (node (node (lf 42884040736783) (lf 7600842270470639566876) (lf 42884040736783) (lf 42884040736783)) (node (lf 65424767508503) (lf 109959619412040) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711885015) (lf 693631310173929480) (lf 16711885015) (lf 16711885015)) (node (lf 3522833) (lf 7748515306650433257508) (lf 3522833) (lf 3522833))) (node (node (lf 101165808427158) (lf 8043681222930297585694) (lf 101165808427158) (lf 101165808427158)) (node (lf 4228309039) (lf 88520752545800) (lf 4228309039) (lf 4228309039)) (node (lf 14967070927) (lf 945863679390810120) (lf 14967070927) (lf 14967070927)) (lf 3449251)) (node (node (lf 7010483411371519295630) (lf 7600896322462261133356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127557845983428) (lf 88520752545812) (lf 127557845983428) (lf 127557845983428)) (node (lf 15906717868) (lf 1044913185855012878) (lf 15906717868) (lf 15906717868)) (lf 1116971880881782800)) (node (node (lf 7315267629) (lf 1116988373421981742) (lf 7315267629) (lf 7315267629)) (node (lf 6040485971) (lf 1157536165915082788) (lf 6040485971) (lf 6040485971)) (node (lf 66528440393785) (lf 1107993268392067092) (lf 66528440393785) (lf 66528440393785)) (lf 7527091320773662916632))))) (node (node (node (node (node (lf 1204359) (lf 9150404799263056248856) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 918833288486420532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410819158163) (lf 1157554857613033508) (lf 120410819158163) (lf 120410819158163)) (node (lf 113643749955258445950812216) (lf 1126010965704917012) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 96217938927759) (lf 8043591149838238384156) (lf 96217938927759) (lf 96217938927759)) (node (lf 11437260579666835849238) (lf 927853681746493516) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16711885001) (lf 1044912086343319560) (lf 16711885001) (lf 16711885001)) (node (lf 3375389) (lf 8560199067492894195748) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 918821193858514974) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 91270269943816) (lf 12819325111) (lf 12819325111)) (node (lf 778333) (lf 1126007667169984520) (lf 778333) (lf 778333)) (lf 3391869)) (node (node (lf 1318945) (lf 8043699245025388494892) (lf 1318945) (lf 1318945)) (node (lf 6040420427) (lf 90170758299668) (lf 6040420427) (lf 6040420427)) (node (lf 8523751471) (lf 8559982882616152113166) (lf 8523751471) (lf 8523751471)) (lf 6862891440528599253016))) (node (node (node (lf 11208417415) (lf 918817895323631640) (lf 11208417415) (lf 11208417415)) (node (lf 4228243471) (lf 927841587252805686) (lf 4228243471) (lf 4228243471)) (node (lf 102762974726246480931749908) (lf 1157554857747251238) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 138004951548122) (lf 8560027923010472411158) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 44531361898505) (lf 927827292662120476) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639529) (lf 981897975981359182) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439131) (lf 91262015406088) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375405) (lf 9076843010646034153510) (lf 3375405) (lf 3375405))) (node (node (lf 102815008776339) (lf 6715398561528040243240) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564833) (lf 639588115115261964) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 7231763265011608305676) (lf 1777825) (lf 1777825)) (lf 6862891436130552741904)) (node (node (lf 12081004709) (lf 810743598760230958) (lf 12081004709) (lf 12081004709)) (node (lf 1679437) (lf 141303753916436) (lf 1679437) (lf 1679437)) (node (lf 2007283) (lf 9076743918260092289038) (lf 2007283) (lf 2007283)) (lf 711652311524687896))) (node (node (node (lf 13624369291) (lf 1116976278794076184) (lf 13624369291) (lf 13624369291)) (node (lf 16308986037) (lf 8043708259921224646714) (lf 16308986037) (lf 16308986037)) (node (lf 65427317907539) (lf 1062960573539254346) (lf 65427317907539) (lf 65427317907539)) (node (lf 114852675792889672121417788) (lf 9224416954439885979670) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5704458261) (lf 7379454321087469649950) (lf 5704458261) (lf 5704458261)) (node (lf 11585104751533025091610) (lf 1117010363386036310) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1810525) (lf 738675003700232200) (lf 1810525) (lf 1810525)) (node (lf 3522881) (lf 9224471044914414518380) (lf 3522881) (lf 3522881))) (node (node (lf 51129237020685) (lf 9150485872852442087464) (lf 51129237020685) (lf 51129237020685)) (node (lf 116561924391109) (lf 1157536164304470028) (lf 116561924391109) (lf 116561924391109)) (node (lf 66527500509225) (lf 7231799293808627335180) (lf 66527500509225) (lf 66527500509225)) (lf 7600833256674315042832)) (node (node (lf 1035923583082487942) (lf 900815591442022446) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121509793800333) (lf 747686059164614682) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905641320629) (lf 1044919782924828692) (lf 136905641320629) (lf 136905641320629)) (lf 9150341748868272947224))) (node (node (node (lf 774704907479523466) (lf 711654511353249820) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11363716799950764670996) (lf 102262903799866) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5973401685) (lf 1157559260491448428) (lf 5973401685) (lf 5973401685)) (node (lf 3416479) (lf 8560172040397571784730) (lf 3416479) (lf 3416479))) (node (node (lf 7895918115861830975622) (lf 8043600158137004769310) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685107381) (lf 141300800765985) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 1107975676205760520) (lf 14832738461) (lf 14832738461)) (lf 3490145)) (node (node (lf 52228882915343) (lf 7527055302971760164908) (lf 52228882915343) (lf 52228882915343)) (node (lf 126458200129670) (lf 1157516373229092878) (lf 126458200129670) (lf 126458200129670)) (node (lf 1941613) (lf 9076545758776975998988) (lf 1941613) (lf 1941613)) (lf 8043699229632225706000)) (node (node (lf 101166412513444) (lf 954858786836348974) (lf 101166412513444) (lf 101166412513444)) (node (lf 5436465169) (lf 1157560354500165658) (lf 5436465169) (lf 5436465169)) (node (lf 136905775538359) (lf 945847186716147732) (lf 136905775538359) (lf 136905775538359)) (lf 9150368770466037219352)))) (node (node (node (node (lf 172041) (lf 7600896311467144855576) (lf 172041) (lf 172041)) (node (lf 103365704188044) (lf 981883683269722164) (lf 103365704188044) (lf 103365704188044)) (node (lf 981902380739747986) (lf 1157560355171254308) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775456441) (lf 1108000964973576212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 113810124955787) (lf 7527109337371195686940) (lf 113810124955787) (lf 113810124955787)) (node (lf 12282290327) (lf 963882478765523020) (lf 12282290327) (lf 12282290327)) (node (lf 51133398278219) (lf 1125976880843948040) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490077) (lf 8707809048879858073636) (lf 3490077) (lf 3490077))) (node (node (lf 50031738740763) (lf 927828393113272350) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 111061479538696) (lf 12819292319) (lf 12819292319)) (node (lf 729169) (lf 1126010965704917000) (lf 729169) (lf 729169)) (lf 3506557)) (node (node (lf 270353) (lf 918828890439909420) (lf 270353) (lf 270353)) (node (lf 113813212455051) (lf 107762944606228) (lf 113813212455051) (lf 113813212455051)) (node (lf 8456634414) (lf 7453223274187839537166) (lf 8456634414) (lf 8456634414)) (lf 6198817661073102192664))) (node (node (node (lf 2751602697) (lf 9150512885654113337368) (lf 2751602697) (lf 2751602697)) (node (lf 12752117902) (lf 981884782647132214) (lf 12752117902) (lf 12752117902)) (node (lf 134704470319301) (lf 1157536168062566468) (lf 134704470319301) (lf 134704470319301)) (node (lf 1130536563082215610) (lf 7748515298953851863062) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 82209907429036952849055752) (lf 981870488190664732) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 113258020077646) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 127550328307720) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506477) (lf 9002920942854914785348) (lf 3506477) (lf 3506477))) (node (node (lf 120409073868939) (lf 783718701655769128) (lf 120409073868939) (lf 120409073868939)) (node (lf 2105533) (lf 76974471151628) (lf 2105533) (lf 2105533)) (node (lf 1990891) (lf 675616911396077580) (lf 1990891) (lf 1990891)) (lf 702640715162943504)) (node (node (lf 3087335463) (lf 9150404811357684154414) (lf 3087335463) (lf 3087335463)) (node (lf 59929625469003) (lf 1157509776696098838) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315731) (lf 747680004065902612) (lf 16846315731) (lf 16846315731)) (lf 6346436649659320827928))) (node (node (node (lf 24740957921293) (lf 6346391615862070296604) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308953235) (lf 8043735281518988918842) (lf 16308953235) (lf 16308953235)) (node (lf 14564384979) (lf 1157562556744679498) (lf 14564384979) (lf 14564384979)) (node (lf 69827243728959) (lf 9224470997635414523926) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 47830836387863) (lf 7527046288075924013086) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845856923) (lf 1117012562409291866) (lf 16845856923) (lf 16845856923)) (node (lf 6241869853) (lf 945840589646282760) (lf 6241869853) (lf 6241869853)) (lf 3490121)) (node (node (lf 85837127663781805736280076) (lf 918826691416653864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14430101705) (lf 1157554856002420748) (lf 14430101705) (lf 14430101705)) (node (lf 65977744687144) (lf 6125012663782550487052) (lf 65977744687144) (lf 65977744687144)) (lf 7600842263873569800208)) (node (node (lf 22542605918217) (lf 918829989012013102) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472097464460) (lf 1157532866709061658) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 134706416484532) (lf 1125984577425457172) (lf 134706416484532) (lf 134706416484532)) (lf 7379472332187444281368))) (node (node (node (lf 918828892453732493) (lf 8043537106642709839900) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443220149) (lf 918844283602698312) (lf 16443220149) (lf 16443220149)) (node (lf 8120901717) (lf 1157560360539963508) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 9003056027753991962650) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 7822257243650597011486) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 141304022384673) (lf 12685058205) (lf 12685058205)) (node (lf 8523604059) (lf 945847186716147720) (lf 8523604059) (lf 8523604059)) (lf 3441009)) (node (node (lf 52231030431767) (lf 783720900679024684) (lf 52231030431767) (lf 52231030431767)) (node (lf 57729796874249) (lf 945844441963970574) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 9002956940865608237068) (lf 68726792233005) (lf 68726792233005)) (lf 9150512881256066826256)) (node (node (lf 3959808045) (lf 963865986225324078) (lf 3959808045) (lf 3959808045)) (node (lf 7583965257) (lf 747687708901818404) (lf 7583965257) (lf 7583965257)) (node (lf 1117028513516142806) (lf 1107976775717404692) (lf 1117028513516142806) (lf 1117028513516142806)) (lf 7379508360984463310872)))) (node (node (node (node (lf 303117) (lf 7600959361861928157208) (lf 303117) (lf 303117)) (node (lf 1433647) (lf 8043618185729653817398) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 882796797234806822) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 1126034055449444372) (lf 2056315) (lf 2056315))) (node (node (lf 7600770206283894702214) (lf 837755300919853084) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076653869361651826838) (lf 1117004865827897420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626341195851) (lf 882783596853706760) (lf 67626341195851) (lf 67626341195851)) (node (lf 3440927) (lf 7748515307749944885286) (lf 3440927) (lf 3440927))) (node (node (lf 87421711769739) (lf 9150566932148176764958) (lf 87421711769739) (lf 87421711769739)) (node (lf 516153) (lf 141302814277640) (lf 516153) (lf 516153)) (node (lf 1827037) (lf 1099005860212703240) (lf 1827037) (lf 1827037)) (lf 3506559)) (node (node (lf 1319057) (lf 981879285088993324) (lf 1319057) (lf 1319057)) (node (lf 129207314800843) (lf 115454224113684) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194641) (lf 8560036925811680657422) (lf 7584194641) (lf 7584194641)) (lf 6715326495137909162008))) (node (node (node (lf 40133852274697) (lf 8043744270026546003992) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703085) (lf 100064014762038) (lf 7583703085) (lf 7583703085)) (node (lf 990910679573217476) (lf 1157552660737228868) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727732084797) (lf 7748542320551616135190) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10403111059) (lf 1116978477548830748) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 113258154393678) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855771) (lf 137447140917256) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424567) (lf 8707809066472044118084) (lf 3424567) (lf 3424567))) (node (node (lf 8043618172539944263818) (lf 7379517376979811090472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153025970829459616) (lf 1157509776025010188) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 15638257831) (lf 882782497342128140) (lf 15638257831) (lf 15638257831)) (lf 7526983229984559317008)) (node (node (lf 96218610196615) (lf 8043618181331607306286) (lf 96218610196615) (lf 96218610196615)) (node (lf 100344237589254090412032012) (lf 1157552657650221078) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727597867093) (lf 1062931982679457812) (lf 68727597867093) (lf 68727597867093)) (lf 6862945483724127797272))) (node (node (node (lf 95117487743115) (lf 7379409283991684235292) (lf 95117487743115) (lf 95117487743115)) (node (lf 133053122248850) (lf 963872582355566650) (lf 133053122248850) (lf 133053122248850)) (node (lf 14967038163) (lf 1157559258746617938) (lf 14967038163) (lf 14967038163)) (node (lf 8523800639) (lf 7453223280784909303834) (lf 8523800639) (lf 8523800639))) (node (node (lf 47281013456919) (lf 7379481342685233922078) (lf 47281013456919) (lf 47281013456919)) (node (lf 4094124061) (lf 1117012562812010586) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 1125984577425457160) (lf 8389369933) (lf 8389369933)) (lf 3490125)) (node (node (lf 990895282853224602) (lf 981877086199955496) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14430052487) (lf 88520215658510) (lf 14430052487) (lf 14430052487)) (node (lf 136355080093864) (lf 7231862344203410636812) (lf 136355080093864) (lf 136355080093864)) (lf 819734305474789392)) (node (node (lf 57727112241161) (lf 8043708253324154880046) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989323) (lf 945844442769276954) (lf 6375989323) (lf 6375989323)) (node (lf 69827109511223) (lf 945846087204503572) (lf 69827109511223) (lf 69827109511223)) (lf 6862972505321892069400))) (node (node (node (lf 43433863553039) (lf 774704906136551452) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 981894678251782216) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901657) (lf 639588113840177160) (lf 8120901657) (lf 8120901657)) (node (lf 3440913) (lf 8560036937906308562980) (lf 3440913) (lf 3440913))) (node (node (lf 84628054252200188107210772) (lf 9150422816960100646942) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341807) (lf 141296773742600) (lf 4228341807) (lf 4228341807)) (node (lf 6375989279) (lf 1107976775717404680) (lf 6375989279) (lf 6375989279)) (lf 3539313)) (node (node (lf 86441664369572614550765582) (lf 819749698503360556) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15638012101) (lf 1157559254183215118) (lf 15638012101) (lf 15638012101)) (node (lf 68177036410924) (lf 882783596853755918) (lf 68177036410924) (lf 68177036410924)) (lf 1116971880479064080)) (node (node (lf 475180) (lf 1116988373153480750) (lf 475180) (lf 475180)) (node (lf 50033618231379) (lf 882795697723179044) (lf 50033618231379) (lf 50033618231379)) (node (lf 1112522164304265398) (lf 1044942872669356052) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 8043591147639215128600)))) (node (node (node (node (lf 565285) (lf 900803495874592792) (lf 565285) (lf 565285)) (node (lf 385063) (lf 7896134305132256542774) (lf 385063) (lf 385063)) (node (lf 46734814781461) (lf 1157536166049300518) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243499579) (lf 9002704744784033169430) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7600842271574514024582) (lf 918820093407363100) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639543) (lf 1117004866230616140) (lf 8120639543) (lf 8120639543)) (node (lf 67626072629275) (lf 1107963581577674760) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408169) (lf 8560235097389424853030) (lf 3408169) (lf 3408169))) (node (node (lf 120407060603027) (lf 86869741010974) (lf 120407060603027) (lf 120407060603027)) (node (lf 1056825) (lf 141303619682312) (lf 1056825) (lf 1056825)) (node (lf 1810649) (lf 1126034055449444360) (lf 1810649) (lf 1810649)) (lf 7600743184681767469072)) (node (node (lf 98967590600869) (lf 94566456623148) (lf 98967590600869) (lf 98967590600869)) (node (lf 981897982156300426) (lf 141303082745876) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 111225898279994892218925104) (lf 9076707889463073259534) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 7600770210677578252312))) (node (node (node (lf 10403029131) (lf 981868290106933272) (lf 10403029131) (lf 10403029131)) (node (lf 12550856885) (lf 8043699252721969889338) (lf 12550856885) (lf 12550856885)) (node (lf 1098999269854716100) (lf 1157562556342026308) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727329366077) (lf 9224281846451064619030) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 85770363699228) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 116556689277012) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 909809593067159560) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408193) (lf 9003074065242245660740) (lf 3408193) (lf 3408193))) (node (node (lf 15944730714125) (lf 837761898123837480) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704884293) (lf 747686058225090572) (lf 5704884293) (lf 5704884293)) (node (lf 1908841) (lf 1062926485121302540) (lf 1908841) (lf 1908841)) (lf 7600815242275805528080)) (node (node (lf 100617059360903) (lf 7600959373956556062766) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713566560397) (lf 1125988427595989014) (lf 112713566560397) (lf 112713566560397)) (node (lf 68177774944340) (lf 747682203089190932) (lf 68177774944340) (lf 68177774944340)) (lf 7822176175558769311768))) (node (node (node (lf 112711552835723) (lf 7895918118056491204636) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538661720085) (lf 9150566947541339553850) (lf 33538661720085) (lf 33538661720085)) (node (lf 16577716439) (lf 1157559260223012968) (lf 16577716439) (lf 16577716439)) (node (lf 1056893) (lf 7231871359099246788634) (lf 1056893) (lf 1056893))) (node (node (lf 118208171532435) (lf 783713205037154334) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107765) (lf 8456732784) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 945846087204503560) (lf 14832853197) (lf 14832853197)) (lf 3375457)) (node (node (lf 17044242358287) (lf 1116985074887098408) (lf 17044242358287) (lf 17044242358287)) (node (lf 15503908999) (lf 1157509776159227918) (lf 15503908999) (lf 15503908999)) (node (lf 16846266603) (lf 7231871351402665394188) (lf 16846266603) (lf 16846266603)) (lf 837748703984304144)) (node (node (lf 89464347826477860678582280) (lf 927837189206294574) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13893197967) (lf 1157554856941944858) (lf 13893197967) (lf 13893197967)) (node (lf 69277286588470) (lf 1107975676205760532) (lf 69277286588470) (lf 69277286588470)) (lf 7822203197156533583896))) (node (node (node (lf 96216999387275) (lf 7895990175650529263644) (lf 96216999387275) (lf 96216999387275)) (node (lf 34638307581975) (lf 1117002667207360584) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 738667307118723080) (lf 14564384921) (lf 14564384921)) (node (lf 3408153) (lf 9002893903664964468772) (lf 3408153) (lf 3408153))) (node (node (lf 118757994471574) (lf 7600977379558972555294) (lf 118757994471574) (lf 118757994471574)) (node (lf 4228309023) (lf 88521021014024) (lf 4228309023) (lf 4228309023)) (node (lf 14967070879) (lf 1044942872669356040) (lf 14967070879) (lf 14967070879)) (lf 3473785)) (node (node (lf 8191075032088930599054) (lf 8043618180232095678508) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663051) (lf 141297310679060) (lf 1663051) (lf 1663051)) (node (lf 130307833036972) (lf 1062927584632930318) (lf 130307833036972) (lf 130307833036972)) (lf 79173293932560)) (node (node (lf 3020201997) (lf 1116988373556199470) (lf 3020201997) (lf 3020201997)) (node (lf 6040502355) (lf 945846087204503585) (lf 6040502355) (lf 6040502355)) (node (lf 66528440295513) (lf 1126007667169984532) (lf 66528440295513) (lf 66528440295513)) (lf 7600878297068635340824))))) (node (node (node (node (node (lf 1204363) (lf 819738703387082776) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 927840486801653812) (lf 103915460010125) (lf 103915460010125)) (node (lf 133605361377491) (lf 1098968476816801825) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955257345633878072) (lf 1044950569250865172) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 113810124972175) (lf 6863008536317934354460) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512784544570728486) (lf 927853681880711244) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564270233) (lf 1062926485121237000) (lf 14564270233) (lf 14564270233)) (node (lf 3391773) (lf 9076707901557701165092) (lf 3391773) (lf 3391773))) (node (node (lf 32437673631771) (lf 8043708244528061857822) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 141298384551944) (lf 12819325103) (lf 12819325103)) (node (lf 778329) (lf 1044946171204288520) (lf 778329) (lf 778329)) (lf 3416479)) (node (node (lf 270367) (lf 918828889500385324) (lf 270367) (lf 270367)) (node (lf 6040436811) (lf 141298250317844) (lf 6040436811) (lf 6040436811)) (node (lf 7583948847) (lf 9002704740385986658318) (lf 7583948847) (lf 7583948847)) (lf 7379400274593406222360))) (node (node (node (lf 1237127) (lf 7822347312344609701912) (lf 1237127) (lf 1237127)) (node (lf 104465350049934) (lf 954863185017077814) (lf 104465350049934) (lf 104465350049934)) (node (lf 102762974726248130400518164) (lf 1157559255793827878) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138004951548090) (lf 8707601875600417259542) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 44531361882121) (lf 927827293601644572) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639513) (lf 981897976786665550) (lf 8120639513) (lf 8120639513)) (node (lf 121510733373595) (lf 107756703088648) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391789) (lf 9076861025044543668262) (lf 3391789) (lf 3391789))) (node (node (lf 120407194820755) (lf 7379481348182792060968) (lf 120407194820755) (lf 120407194820755)) (node (lf 2105535) (lf 725157614727577612) (lf 2105535) (lf 2105535)) (node (lf 1153043565163249824) (lf 7748272099076415275020) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 7600761199080276983824)) (node (node (lf 1368103) (lf 810743598894448686) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 137449758998548) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846348531) (lf 9224480000436622770190) (lf 16846348531) (lf 16846348531)) (lf 9150296712871999160344))) (node (node (node (lf 909811796654784651) (lf 1116976278928293912) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16308936851) (lf 927843785336537146) (lf 16308936851) (lf 16308936851)) (node (lf 52232641470487) (lf 1157554860163170378) (lf 52232641470487) (lf 52232641470487)) (node (lf 114852675792886373586534460) (lf 9076861016248450646038) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46732801155093) (lf 8043537107742221467678) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845873339) (lf 117656066588758) (lf 16845873339) (lf 16845873339)) (node (lf 6241869909) (lf 747682203089190920) (lf 6241869909) (lf 6241869909)) (lf 3547567)) (node (node (lf 85835946946058649289785356) (lf 900812292772921384) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13691846853) (lf 945844441829752844) (lf 13691846853) (lf 13691846853)) (node (lf 65978214719560) (lf 9076473701182937939980) (lf 65978214719560) (lf 65978214719560)) (lf 7895981161854204739600)) (node (node (lf 1035927981128999046) (lf 7600977388355065577518) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130305886822541) (lf 1157516374034399258) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641074869) (lf 1062934181702746132) (lf 136905641074869) (lf 136905641074869)) (lf 756688308603781144))) (node (node (node (lf 918820095555379338) (lf 711654511487467548) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93091568025198314593222676) (lf 102263038017594) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901719) (lf 1157560360003092588) (lf 8120901719) (lf 8120901719)) (node (lf 3449251) (lf 9002893898167406329882) (lf 3449251) (lf 3449251))) (node (node (lf 7896026205551489900690) (lf 819742002056183838) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685107373) (lf 141302814277665) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 1125990074983677960) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 52231030431771) (lf 7600842279266732589100) (lf 52231030431771) (lf 52231030431771)) (node (lf 126458200178822) (lf 882794047180668942) (lf 126458200178822) (lf 126458200178822)) (node (lf 68727060930637) (lf 7748515293456293724172) (lf 68727060930637) (lf 68727060930637)) (lf 918813497277120528)) (node (node (lf 1044936279962468516) (lf 954858786970566702) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436448841) (lf 1125988427864424474) (lf 5436448841) (lf 5436448841)) (node (lf 136905775308983) (lf 1044926379994693652) (lf 136905775308983) (lf 136905775308983)) (lf 783709906368053272)))) (node (node (node (node (lf 303113) (lf 7896044216647034552344) (lf 303113) (lf 303113)) (node (lf 129754989961380) (lf 98964368916532) (lf 129754989961380) (lf 129754989961380)) (node (lf 1089988771796639890) (lf 1125990077601628196) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9445854497302812229816) (lf 1126015363751493652) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 113811198697611) (lf 8043618171436002656284) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577388711) (lf 981896876469731404) (lf 16577388711) (lf 16577388711)) (node (lf 67626206978123) (lf 78066667864072) (lf 67626206978123) (lf 67626206978123)) (node (lf 3522845) (lf 9076743930354720194596) (lf 3522845) (lf 3522845))) (node (node (lf 31887850700827) (lf 8043735266125826129950) (lf 31887850700827) (lf 31887850700827)) (node (lf 12819226783) (lf 141300800765960) (lf 12819226783) (lf 12819226783)) (node (lf 1056857) (lf 1044950569250865160) (lf 1056857) (lf 1056857)) (lf 3539325)) (node (node (lf 1319071) (lf 927836088755142700) (lf 1319071) (lf 1319071)) (node (lf 129207314784459) (lf 141300398063636) (lf 129207314784459) (lf 129207314784459)) (node (lf 7516831790) (lf 7748371179367729233934) (lf 7516831790) (lf 7516831790)) (lf 6346391613663047041048))) (node (node (node (lf 4899086345) (lf 927825094444171288) (lf 4899086345) (lf 4899086345)) (node (lf 104465350049934) (lf 981884782781349942) (lf 104465350049934) (lf 104465350049934)) (node (lf 134704738771141) (lf 945863679390810145) (lf 134704738771141) (lf 134704738771141)) (node (lf 1130536563082215610) (lf 8560172038198548529174) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 87970662170764) (lf 9150566931048665137180) (lf 87970662170764) (lf 87970662170764)) (node (lf 16711622839) (lf 113258154295374) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 129749619998728) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 9076707919149887209540) (lf 3391797) (lf 3391797))) (node (node (lf 6862900449933387776138) (lf 9150368779262130241576) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515681) (lf 141296639574028) (lf 1515681) (lf 1515681)) (node (lf 16242262246) (lf 693631310173995020) (lf 16242262246) (lf 16242262246)) (lf 6198817656675055681552)) (node (node (lf 3624206375) (lf 819750798149206062) (lf 3624206375) (lf 3624206375)) (node (lf 59928551710733) (lf 1157516373765963798) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056435) (lf 882787994900283412) (lf 2056435) (lf 2056435)) (lf 6420223625954293252120))) (node (node (node (lf 42333143965709) (lf 6641539521041959993372) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308986003) (lf 954865383100809274) (lf 16308986003) (lf 16308986003)) (node (lf 135804250415315) (lf 1044950573076250706) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523833439) (lf 9224480004834669281302) (lf 8523833439) (lf 8523833439))) (node (node (lf 47832447000599) (lf 8043555122140730982430) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004373065261210) (lf 119855089844314) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241820749) (lf 1044919782924828680) (lf 6241820749) (lf 6241820749)) (lf 3539273)) (node (node (lf 85837127663781805736230924) (lf 927833889731887144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15503843529) (lf 1157559254048997388) (lf 15503843529) (lf 15503843529)) (node (lf 128108608430249) (lf 8559982881516640485388) (lf 128108608430249) (lf 128108608430249)) (lf 7895990169053459496976)) (node (node (lf 57727112241189) (lf 918829989817319470) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097415308) (lf 909815645750247450) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136355885252788) (lf 747687700647411732) (lf 136355885252788) (lf 136355885252788)) (lf 7600833261072361553944))) (node (node (node (lf 1171471) (lf 756690507761254428) (lf 1171471) (lf 1171471)) (node (lf 16443154597) (lf 927851481917931592) (lf 16443154597) (lf 16443154597)) (node (lf 5973385241) (lf 1157562559563251828) (lf 5973385241) (lf 5973385241)) (node (lf 3383707) (lf 7231871364596804927524) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 7896044219945569435678) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 88520081375240) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 1044926379994693640) (lf 6376087583) (lf 6376087583)) (lf 3457393)) (node (node (lf 86441664234464075638292494) (lf 783720901484331052) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12101460473106039078920) (lf 1157540562485264398) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 68177238007884) (lf 675618010907705358) (lf 68177238007884) (lf 68177238007884)) (lf 927820696531877904)) (node (node (lf 3892690988) (lf 981880383795314734) (lf 3892690988) (lf 3892690988)) (node (lf 5436416017) (lf 747687706754334756) (lf 5436416017) (lf 5436416017)) (node (lf 1117028513516142774) (lf 1125991174495322132) (lf 1117028513516142774) (lf 1117028513516142774)) (lf 7527082313574408159256)))) (node (node (node (node (lf 565261) (lf 7822320290746845429784) (lf 565261) (lf 565261)) (node (lf 401455) (lf 900819989488533558) (lf 401455) (lf 401455)) (node (lf 48933972369477) (lf 882796795087323174) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827377979483) (lf 1126035154961088532) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7600842263877932630150) (lf 837755301054070812) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 112158508449868) (lf 1515577) (lf 1515577)) (node (lf 67626072694859) (lf 909805195020582920) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473695) (lf 8560172046994641551398) (lf 3473695) (lf 3473695))) (node (node (lf 102815008792731) (lf 981871588507598878) (lf 102815008792731) (lf 102815008792731)) (node (lf 516145) (lf 129753177489416) (lf 516145) (lf 516145)) (node (lf 1827033) (lf 1108013059601661960) (lf 1827033) (lf 1827033)) (lf 3539327)) (node (node (lf 1351717) (lf 981879285223211052) (lf 1351717) (lf 1351717)) (node (lf 120410416439435) (lf 141301337702420) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584194609) (lf 9002758783581515202574) (lf 7584194609) (lf 7584194609)) (lf 6862900447727854010392))) (node (node (node (lf 40134926016521) (lf 9150548914451132366872) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670225) (lf 1116992771602710582) (lf 3288670225) (lf 3288670225)) (node (lf 1098999269854716114) (lf 1157554859760517188) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727732019293) (lf 8560199059796312801302) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1237139) (lf 85770229383196) (lf 1237139) (lf 1237139)) (node (lf 12416524441) (lf 116556554960980) (lf 12416524441) (lf 12416524441)) (node (lf 138003407790235) (lf 738672804676943880) (lf 138003407790235) (lf 138003407790235)) (node (lf 3359035) (lf 9002956971651933814852) (lf 3359035) (lf 3359035))) (node (node (lf 8043618171440365453450) (lf 819747499614322728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 738667307118895116) (lf 1613893) (lf 1613893)) (node (lf 2023655) (lf 909804095509004300) (lf 2023655) (lf 2023655)) (lf 7895918111459421437968)) (node (node (lf 127005338443943) (lf 837765195719196718) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114897932) (lf 1157554856673509398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867061) (lf 1107967979624251412) (lf 68727597867061) (lf 68727597867061)) (lf 7379454317788934766616))) (node (node (node (lf 112709673787531) (lf 7526983236581629083676) (lf 112709673787531) (lf 112709673787531)) (node (lf 133053390684306) (lf 963872583160873018) (lf 133053390684306) (lf 133053390684306)) (node (lf 122609976631447) (lf 1157560358258262098) (lf 122609976631447) (lf 122609976631447)) (node (lf 115457138711704186634616894) (lf 7748371185964799000602) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 47282624069655) (lf 7600842271570151194654) (lf 47282624069655) (lf 47282624069655)) (node (lf 8389107771) (lf 119855224160346) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 747687700647411720) (lf 6241755165) (lf 6241755165)) (lf 3391829)) (node (node (lf 8117414157133615939724) (lf 1116985074618597416) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503794311) (lf 141296773791758) (lf 15503794311) (lf 15503794311)) (node (lf 128108541313192) (lf 7453223273088327909388) (lf 128108541313192) (lf 128108541313192)) (lf 7527109330774125920272)) (node (node (lf 57727112224777) (lf 927837188266770478) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214671) (lf 1157540563290570778) (lf 5302214671) (lf 5302214671)) (node (lf 66528440148023) (lf 1044925280483049492) (lf 66528440148023) (lf 66528440148023)) (lf 7379481339386699038744))) (node (node (node (lf 43433863667727) (lf 774704906270769180) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 981894678385999944) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 76967156219912) (lf 14564384981) (lf 14564384981)) (node (lf 3457297) (lf 9224119724561060380708) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210760) (lf 837756400431480862) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341791) (lf 10804690952) (lf 4228341791) (lf 4228341791)) (node (lf 8523603999) (lf 1125991174495322120) (lf 8523603999) (lf 8523603999)) (lf 3408249)) (node (node (lf 87421577519247) (lf 819749698637578284) (lf 87421577519247) (lf 87421577519247)) (node (lf 15638143177) (lf 1157560353694859278) (lf 15638143177) (lf 15638143177)) (node (lf 130307900154029) (lf 909805195020632078) (lf 130307900154029) (lf 130307900154029)) (lf 79173293834256)) (node (node (lf 475182) (lf 95665834033198) (lf 475182) (lf 475182)) (node (lf 49483795300435) (lf 882795695575695396) (lf 49483795300435) (lf 49483795300435)) (node (lf 66528440393833) (lf 1062957271447273492) (lf 66528440393833) (lf 66528440393833)) (lf 6863008534118911098904)))) (node (node (node (node (lf 10134610055) (lf 9150485864056349065240) (lf 10134610055) (lf 10134610055)) (node (lf 516143) (lf 8043708257722201391158) (lf 516143) (lf 516143)) (node (lf 64327135158293) (lf 945847192018108454) (lf 64327135158293) (lf 64327135158293)) (node (lf 68177976049722) (lf 6125057705276382412822) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1187857) (lf 918820094212669468) (lf 1187857) (lf 1187857)) (node (lf 3825639449) (lf 112158642765900) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961242) (lf 82464848642056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3424553) (lf 9076743931454231822374) (lf 3424553) (lf 3424553))) (node (node (lf 102814874558603) (lf 86869875228702) (lf 102814874558603) (lf 102814874558603)) (node (lf 96718788214909369626001440) (lf 135250735710216) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105565) (lf 1126035154961088520) (lf 2105565) (lf 2105565)) (lf 684626316653428752)) (node (node (lf 98967590600869) (lf 1116987273910353964) (lf 98967590600869) (lf 98967590600869)) (node (lf 1053955576194228362) (lf 134151224066068) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16577896691) (lf 8560235084195285319694) (lf 16577896691) (lf 16577896691)) (lf 7822131139562495524888))) (node (node (node (lf 13624254603) (lf 1116976278525575192) (lf 13624254603) (lf 13624254603)) (node (lf 12282405011) (lf 918836586081779770) (lf 12282405011) (lf 12282405011)) (node (lf 1761367) (lf 1157540566511796298) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 8560235088593331830806) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1728659) (lf 6641584558137745408030) (lf 1728659) (lf 1728659)) (node (lf 8254890043) (lf 981902374027870294) (lf 8254890043) (lf 8254890043)) (node (lf 9224371956933029609626) (lf 1044917583901540360) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440961) (lf 9076861041537218084932) (lf 3440961) (lf 3440961))) (node (node (lf 51129237069845) (lf 7600959370658021179432) (lf 51129237069845) (lf 51129237069845)) (node (lf 46184589230149) (lf 1157516373094875148) (lf 46184589230149) (lf 46184589230149)) (node (lf 66528037642313) (lf 1098955282677137420) (lf 66528037642313) (lf 66528037642313)) (lf 756683909751963664)) (node (node (lf 127005875364007) (lf 7822320302841473335342) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629963) (lf 1157562553255018518) (lf 130306960629963) (lf 130306960629963)) (node (lf 68177774944308) (lf 882790193923571732) (lf 68177774944308) (lf 68177774944308)) (lf 7895963151853741735960))) (node (node (node (lf 95118293082253) (lf 8043492070646436053020) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987297813) (lf 981886981670387770) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650839) (lf 1157560359734657128) (lf 16577650839) (lf 16577650839)) (node (lf 1056889) (lf 9076545766473557393434) (lf 1056889) (lf 1056889))) (node (node (lf 118209782210711) (lf 6862999530218191224862) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 136347898577016) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 1044925280483049480) (lf 14832853149) (lf 14832853149)) (lf 3408225)) (node (node (lf 34636696870935) (lf 1116985075021316136) (lf 34636696870935) (lf 34636696870935)) (node (lf 126458200178888) (lf 738678859104550926) (lf 126458200178888) (lf 126458200178888)) (node (lf 15906726091) (lf 7748380185467472363532) (lf 15906726091) (lf 15906726091)) (lf 900799098767605776)) (node (node (lf 89464347826477860678565896) (lf 8043735274921919152174) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14966972559) (lf 1098966830100152346) (lf 14966972559) (lf 14966972559)) (node (lf 65978684325942) (lf 1125990074983677972) (lf 65978684325942) (lf 65978684325942)) (lf 7895990173451506008088))) (node (node (node (lf 113809185431691) (lf 783712104586002460) (lf 113809185431691) (lf 113809185431691)) (node (lf 65425170161703) (lf 109959619510344) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368585) (lf 747674506507681800) (lf 14564368585) (lf 14564368585)) (node (lf 3424537) (lf 9076680879959936892964) (lf 3424537) (lf 3424537))) (node (node (lf 972878685320454294) (lf 8043699237328807100446) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341879) (lf 90170758299656) (lf 8523341879) (lf 8523341879)) (node (lf 14967038159) (lf 1062957271447273480) (lf 14967038159) (lf 14967038159)) (lf 3506553)) (node (node (lf 8191210140627843104918) (lf 837764097012875308) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 50033081294923) (lf 88521021014036) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307833036972) (lf 1098956382188765198) (lf 130307833036972) (lf 130307833036972)) (lf 5829873772398985314328)) (node (node (lf 7315234853) (lf 95665968349230) (lf 7315234853) (lf 7315234853)) (node (lf 120410953392339) (lf 945846090358997028) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440295481) (lf 1044946171204288532) (lf 66528440295481) (lf 66528440295481)) (lf 7822239225953552613400))))) (node (node (node (node (node (lf 9799024774) (lf 819738703521300504) (lf 9799024774) (lf 9799024774)) (node (lf 130304812884133) (lf 963869284760207412) (lf 130304812884133) (lf 130304812884133)) (node (lf 133605092909203) (lf 1098968477689872420) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775554793) (lf 1062964968028782612) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 113811198713999) (lf 819740902544556060) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639143) (lf 954875279644983372) (lf 12416639143) (lf 12416639143)) (node (lf 16711884953) (lf 1098955282677071880) (lf 16711884953) (lf 16711884953)) (node (lf 3440925) (lf 9224281854147646013476) (lf 3440925) (lf 3440925))) (node (node (lf 50029859676187) (lf 927828392173748254) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 107762944606216) (lf 12819325087) (lf 12819325087)) (node (lf 761945) (lf 1062960569982205960) (lf 761945) (lf 761945)) (lf 3441021)) (node (node (lf 270365) (lf 9150503889449974857772) (lf 270365) (lf 270365)) (node (lf 120410416455883) (lf 91270269943828) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523472943) (lf 6125057700878335901710) (lf 8523472943) (lf 8523472943)) (lf 7600761203478323494936))) (node (node (node (lf 1368199) (lf 7896134288639582126104) (lf 1368199) (lf 1368199)) (node (lf 12752117926) (lf 963870384271835190) (lf 12752117926) (lf 12752117926)) (node (lf 119311307530437) (lf 1157560355305472038) (lf 119311307530437) (lf 119311307530437)) (node (lf 138004951417018) (lf 9076536757075279380502) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 82209907429036952849072140) (lf 8043735265026314502172) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 981897976920883278) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 111055640625160) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440941) (lf 7748542345840383574084) (lf 3440941) (lf 3440941))) (node (node (lf 102815008776331) (lf 7600842277067709333544) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548473) (lf 1157503178955145228) (lf 1548473) (lf 1548473)) (node (lf 1925351) (lf 8559928838321111941132) (lf 1925351) (lf 1925351)) (lf 7895909104260166680592)) (node (node (lf 30239724216359) (lf 7896026214343152943150) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710789) (lf 141304022384660) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880275) (lf 693636807732150292) (lf 16577880275) (lf 16577880275)) (lf 711652312329994264))) (node (node (node (lf 1155085) (lf 83571340443672) (lf 1155085) (lf 1155085)) (node (lf 12550856851) (lf 927843786141843514) (lf 12550856851) (lf 12550856851)) (node (lf 65426781003799) (lf 1157559258209747018) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523833463) (lf 9224434968838395494422) (lf 8523833463) (lf 8523833463))) (node (node (lf 1237015) (lf 6420241643651337650206) (lf 1237015) (lf 1237015)) (node (lf 12819325083) (lf 117656200806486) (lf 12819325083) (lf 12819325083)) (node (lf 6241869901) (lf 882790193923571720) (lf 6241869901) (lf 6241869901)) (lf 3424585)) (node (node (lf 85837127537679366701088780) (lf 900812292907139112) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14228717765) (lf 1157540562351046668) (lf 14228717765) (lf 14228717765)) (node (lf 65978214719528) (lf 9224047653772882788364) (lf 65978214719528) (lf 65978214719528)) (lf 774698309201002512)) (node (node (lf 1035927981531652230) (lf 7896125293534955274286) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472097464516) (lf 882790193923629082) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136355885498580) (lf 1098962979258581012) (lf 136355885498580) (lf 136355885498580)) (lf 756688308737998872))) (node (node (node (lf 918828891648401546) (lf 6862945485923151052828) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416622757) (lf 1116994970491748410) (lf 12416622757) (lf 12416622757)) (node (lf 5973401625) (lf 1126029660020228204) (lf 5973401625) (lf 5973401625)) (node (lf 3482023) (lf 9076680874462378754074) (lf 3482023) (lf 3482023))) (node (node (lf 7896026202252887867526) (lf 7379535385880762466334) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107357) (lf 141303082745889) (lf 12685107357) (lf 12685107357)) (node (lf 6376087639) (lf 882796790993436680) (lf 6376087639) (lf 6376087639)) (lf 3539297)) (node (node (lf 34636696838159) (lf 7895990184446622285868) (lf 34636696838159) (lf 34636696838159)) (node (lf 1646665) (lf 1157532865903755278) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 9076680866765797359628) (lf 68727060930605) (lf 68727060930605)) (lf 7896134284241535614992)) (node (node (lf 127555698237606) (lf 963865985285799982) (lf 127555698237606) (lf 127555698237606)) (node (lf 7583965261) (lf 1157562553523453978) (lf 7583965261) (lf 7583965261)) (node (lf 135805995245751) (lf 1062940778772611092) (lf 135805995245751) (lf 135805995245751)) (lf 783709906502271000)))) (node (node (node (node (lf 565257) (lf 8043618169236979400728) (lf 565257) (lf 565257)) (node (lf 129754989961356) (lf 98964503134260) (lf 129754989961356) (lf 129754989961356)) (node (lf 1089990970819895442) (lf 1157562554194542628) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9445854497302006923448) (lf 1126027458379579412) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 113811198828687) (lf 837755300114546716) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802505322663) (lf 981896877275037772) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909905995) (lf 738668406630367240) (lf 52232909905995) (lf 52232909905995)) (node (lf 3359007) (lf 9224317882944665042980) (lf 3359007) (lf 3359007))) (node (node (lf 49481915809819) (lf 8043744273325080887326) (lf 49481915809819) (lf 49481915809819)) (node (lf 860289795624386718) (lf 141301337702408) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 729121) (lf 1098993765584617480) (lf 729121) (lf 729121)) (lf 3359103)) (node (node (lf 1319069) (lf 927836089694666796) (lf 1319069) (lf 1319069)) (node (lf 120410282221707) (lf 111061479538708) (lf 120410282221707) (lf 120410282221707)) (node (lf 8456355886) (lf 8560027918612425900046) (lf 8456355886) (lf 8456355886)) (lf 6420178589958019465240))) (node (node (node (lf 2751668233) (lf 927825094578389016) (lf 2751668233) (lf 2751668233)) (node (lf 3288719377) (lf 1116992771199991862) (lf 3288719377) (lf 3288719377)) (node (lf 134705007206597) (lf 945863682545041476) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732084845) (lf 9002893895968383074326) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10738606222) (lf 981870488995971100) (lf 10738606222) (lf 10738606222)) (node (lf 12416622761) (lf 1117005965608026190) (lf 12416622761) (lf 12416622761)) (node (lf 138003407855819) (lf 134148203380744) (lf 138003407855819) (lf 138003407855819)) (node (lf 3424565) (lf 9224281871739832057924) (lf 3424565) (lf 3424565))) (node (node (lf 8043492070650799079562) (lf 783718702595293224) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2105529) (lf 1157507577001721868) (lf 2105529) (lf 2105529)) (node (lf 16577798375) (lf 738667307118788620) (lf 16577798375) (lf 16577798375)) (lf 6346391609265000529936)) (node (node (lf 3624255527) (lf 7527109347266800336942) (lf 3624255527) (lf 3624255527)) (node (lf 44535388872717) (lf 1157532866440626198) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990867) (lf 909809593067159572) (lf 1990867) (lf 1990867)) (lf 6641584554839210524696))) (node (node (node (lf 42334217707533) (lf 6715326497336932417564) (lf 42334217707533) (lf 42334217707533)) (node (lf 102266796671122) (lf 954865384040333370) (lf 102266796671122) (lf 102266796671122)) (node (lf 16577667287) (lf 1157552661676752978) (lf 16577667287) (lf 16577667287)) (node (lf 8523833407) (lf 6125057707475405668378) (lf 8523833407) (lf 8523833407))) (node (node (lf 47832447049751) (lf 774706005782396958) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 119855224062042) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1098962979258581000) (lf 8389369941) (lf 8389369941)) (lf 3391821)) (node (node (lf 103914386186381) (lf 9150512894450206359592) (lf 103914386186381) (lf 103914386186381)) (node (lf 13893181575) (lf 1157560353560641548) (lf 13893181575) (lf 13893181575)) (node (lf 136904835670185) (lf 9002704739286475030540) (lf 136904835670185) (lf 136904835670185)) (lf 783705507516235792)) (node (node (lf 26940786663433) (lf 918829989951537198) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 1157536165243994138) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 882795691481792532) (lf 2023543) (lf 2023543)) (lf 6641611576436974796824))) (node (node (node (lf 25840603766799) (lf 7527046286976412385308) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 9150512912042392404040) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901705) (lf 1126035157578367094) (lf 8120901705) (lf 8120901705)) (node (lf 3375377) (lf 7453232293481722200100) (lf 3375377) (lf 3375377))) (node (node (lf 48929945346057) (lf 8043618172535514284062) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 141296639508488) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1062940778772611080) (lf 8523604055) (lf 8523604055)) (lf 3482023)) (node (node (lf 86441664369572614550798358) (lf 783720901618548780) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 99135754527527676485861384) (lf 1157552657113350158) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68177238007852) (lf 738668406630416398) (lf 68177238007852) (lf 68177238007852)) (lf 981863891926204432)) (node (node (lf 3892690988) (lf 981880384600621102) (lf 3892690988) (lf 3892690988)) (node (lf 7583965201) (lf 1157516374705487908) (lf 7583965201) (lf 7583965201)) (node (lf 1117028513516011702) (lf 909834881834975252) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 7600869289869380583448)))) (node (node (node (node (lf 303125) (lf 7896107267041817853976) (lf 303125) (lf 303125)) (node (lf 4228243495) (lf 918834387863830582) (lf 4228243495) (lf 4228243495)) (node (lf 64327672045651) (lf 1157532867514368038) (lf 64327672045651) (lf 64327672045651)) (node (lf 69827377979451) (lf 7231817313704694988822) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7600842271574581174410) (lf 8043681221830785957916) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3825655861) (lf 112158642667596) (lf 3825655861) (lf 3825655861)) (node (lf 50033349713947) (lf 1044913185854963720) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490079) (lf 8560199068592405823526) (lf 3490079) (lf 3490079))) (node (node (lf 120407194837147) (lf 981871588641816606) (lf 120407194837147) (lf 120407194837147)) (node (lf 499761) (lf 141303082745864) (lf 499761) (lf 499761)) (node (lf 2105567) (lf 1099008059235991560) (lf 2105567) (lf 2105567)) (lf 5829855753602429288464)) (node (node (lf 3020234789) (lf 1116987273641852972) (lf 3020234789) (lf 3020234789)) (node (lf 129207314768011) (lf 127554154201108) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584161873) (lf 8560172033800502018062) (lf 7584161873) (lf 7584161873)) (lf 7379409281792660979736))) (node (node (node (lf 40134926082057) (lf 963853891597418520) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703081) (lf 100064014860342) (lf 7583703081) (lf 7583703081)) (node (lf 1098997070630109380) (lf 1157559257807093828) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727732019261) (lf 9002920917566147346454) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161207443) (lf 85770363600924) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 116556689178708) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675210) (lf 747680004065902600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506491) (lf 9076743947946906239044) (lf 3506491) (lf 3506491))) (node (node (lf 8043618172539877081226) (lf 8043618178033072422952) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734412161093) (lf 738678858970333196) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 945832893064839180) (lf 16577781927) (lf 16577781927)) (lf 8043492064049366286352)) (node (node (lf 100616656707719) (lf 837765196524503086) (lf 100616656707719) (lf 100616656707719)) (node (lf 121509793849541) (lf 1157559254720086038) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528305913909) (lf 1125982378402168852) (lf 66528305913909) (lf 66528305913909)) (lf 7527028270378879615000))) (node (node (node (lf 95118293049483) (lf 7600770212876601507868) (lf 95118293049483) (lf 95118293049483)) (node (lf 133053390700690) (lf 963872583295090746) (lf 133053390700690) (lf 133053390700690)) (node (lf 16577650899) (lf 1157562557281550418) (lf 16577650899) (lf 16577650899)) (node (lf 2105473) (lf 8560027925209495666714) (lf 2105473) (lf 2105473))) (node (node (lf 47282624118807) (lf 8043564129339985739806) (lf 47282624118807) (lf 47282624118807)) (node (lf 4094074925) (lf 136347764326512) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 882795691481792520) (lf 8389369885) (lf 8389369885)) (lf 3424597)) (node (node (lf 990895282853224588) (lf 92367299149864) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 15503909071) (lf 1157507577135939598) (lf 15503909071) (lf 15503909071)) (node (lf 1117020816129196200) (lf 7748371178268217606156) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 8043618164838932889616)) (node (node (lf 57728185999369) (lf 9150512897748741242926) (lf 57728185999369) (lf 57728185999369)) (node (lf 6375989263) (lf 1157552657918656538) (lf 6375989263) (lf 6375989263)) (node (lf 69826975031351) (lf 1062939679260966932) (lf 69826975031351) (lf 69826975031351)) (lf 7527055291976643887128))) (node (node (node (lf 42884040622095) (lf 7527055294175667142684) (lf 42884040622095) (lf 42884040622095)) (node (lf 65424767508519) (lf 109959485194312) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384969) (lf 675616911396012040) (lf 14564384969) (lf 14564384969)) (node (lf 3490065) (lf 7453367401470543560740) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107194376) (lf 837756400565698590) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341883) (lf 17247141896) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 909834881834975240) (lf 14967070935) (lf 14967070935)) (lf 3424633)) (node (node (lf 122608365592731) (lf 7527109346167288709164) (lf 122608365592731) (lf 122608365592731)) (node (lf 128107668906181) (lf 1157562552718147598) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906717900) (lf 945833992576466958) (lf 15906717900) (lf 15906717900)) (lf 1116971880747565072)) (node (node (lf 1417261) (lf 95665968250926) (lf 1417261) (lf 1417261)) (node (lf 5772050515) (lf 1157532867380150308) (lf 5772050515) (lf 5772050515)) (node (lf 66528440393817) (lf 1098986069003108372) (lf 66528440393817) (lf 66528440393817)) (lf 7379517368183718068248)))) (node (node (node (node (lf 11208351879) (lf 900803496679899160) (lf 11208351879) (lf 11208351879)) (node (lf 385039) (lf 9150512902146787754038) (lf 385039) (lf 385039)) (node (lf 64327135043605) (lf 1157540564095877158) (lf 64327135043605) (lf 64327135043605)) (node (lf 69277487677498) (lf 7453223278585886048278) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 9346855575561) (lf 918820094346887196) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639541) (lf 9150548944137946316878) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439179) (lf 84664140333064) (lf 121510733439179) (lf 121510733439179)) (node (lf 3506473) (lf 8707908129171172032550) (lf 3506473) (lf 3506473))) (node (node (lf 120407060603019) (lf 86869875327006) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564861) (lf 137449758998536) (lf 1564861) (lf 1564861)) (node (lf 1810593) (lf 639588114242846732) (lf 1810593) (lf 1810593)) (lf 5829873768000938803216)) (node (node (lf 11544101029) (lf 94566456721452) (lf 11544101029) (lf 11544101029)) (node (lf 1053962173263995018) (lf 141303619682324) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16846332147) (lf 8707809036785230168078) (lf 16846332147) (lf 16846332147)) (lf 7895918115857467949080))) (node (node (node (lf 10403045515) (lf 83571206127640) (lf 10403045515) (lf 10403045515)) (node (lf 16308953269) (lf 918836586887086138) (lf 16308953269) (lf 16308953269)) (node (lf 65426915254355) (lf 1044946175029739594) (lf 65426915254355) (lf 65426915254355)) (node (lf 114852675792889672658419772) (lf 8707809041183276679190) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29139004497941) (lf 6715371534432717832222) (lf 29139004497941) (lf 29139004497941)) (node (lf 8254906427) (lf 981902374833176662) (lf 8254906427) (lf 8254906427)) (node (lf 9224362949183415074970) (lf 1062931982679457800) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473729) (lf 9076897070334237114436) (lf 3473729) (lf 3473729))) (node (node (lf 33537051025421) (lf 7822320299542938452008) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747322053) (lf 882794047046451212) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642281) (lf 1107962482066096140) (lf 66528037642281) (lf 66528037642281)) (lf 6420241635954756255760)) (node (node (lf 819750800968704134) (lf 900815590502498350) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 121509793849485) (lf 738678859909857306) (lf 121509793849485) (lf 121509793849485)) (node (lf 65978550091828) (lf 909811792090447892) (lf 65978550091828) (lf 65978550091828)) (lf 8043537104443686584344))) (node (node (node (lf 112711552868493) (lf 711654510547943452) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363464596172608667668) (lf 981886981804605498) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 9076798002144061571222) (lf 1126027460996972648) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056881) (lf 7453367395972985421850) (lf 1056881) (lf 1056881))) (node (node (lf 118209782145159) (lf 8043591150937750011934) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107757) (lf 88521021857818) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1062939679260966920) (lf 14832804045) (lf 14832804045)) (lf 3440993)) (node (node (lf 52228882915351) (lf 92367433465896) (lf 52228882915351) (lf 52228882915351)) (node (lf 117661570236550) (lf 1157515273717448718) (lf 117661570236550) (lf 117661570236550)) (node (lf 16846250187) (lf 8560036924712169029644) (lf 16846250187) (lf 16846250187)) (lf 7600977371862391160848)) (node (node (lf 101716168335525) (lf 954858786031042606) (lf 101716168335525) (lf 101716168335525)) (node (lf 122059683872910) (lf 1157559254988521498) (lf 122059683872910) (lf 122059683872910)) (node (lf 69277219209270) (lf 882796790993436692) (lf 69277219209270) (lf 69277219209270)) (lf 8043564126041450856472))) (node (node (node (lf 96216999387271) (lf 783712105525526556) (lf 96216999387271) (lf 96216999387271)) (node (lf 65425170161687) (lf 8043708269816829296716) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885013) (lf 882782497342062600) (lf 16711885013) (lf 16711885013)) (node (lf 3490073) (lf 9224254832549881741348) (lf 3490073) (lf 3490073))) (node (node (lf 972878685320454294) (lf 918821192918990878) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341871) (lf 141298250317832) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 1098986069003108360) (lf 14967038111) (lf 14967038111)) (lf 3539321)) (node (node (lf 8191210140627843104910) (lf 837764097147093036) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 49483258363979) (lf 84671052595220) (lf 49483258363979) (lf 49483258363979)) (node (lf 15906472108) (lf 1107963581577723918) (lf 15906472108) (lf 15906472108)) (lf 6198808653873847435288)) (node (node (lf 7315365933) (lf 819754096684089396) (lf 7315365933) (lf 7315365933)) (node (lf 118211795902611) (lf 1044925280483049505) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306077785) (lf 1098989367538040852) (lf 66528306077785) (lf 66528306077785)) (lf 7896026202248525037592))))))
set_option maxRecDepth 524288 in
private def p29913 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4e269856b0d57080c1da86ab0dca1b4a35cc6b91f371c443874f998016003432b86610f521e9c3d282db0b6a0a7c13286ad0cc61aec18e82f702193e5e32b86610f521e9c3d282ff1f2b0b6c14f88bf8b6a22fa0bcc0290206034c7bd80c700da06340bc817b061a0c7c289850102a61e1a7c9c7d500e6204a7c8c5d30bae20d2747ce8f092e3a1a45ec2d1052e0c7445e825e9f1f1f9c039882e9f171f4403987fa9ed7001c1b98f63804e079a797c7cf00e61fba3c3c78100e61e1a45fc265063a22f635687050d7515f632e84250daa198c36e86f50a22112430140d382b6040c0638029005602840c5806d0016002400680d30c2615f414a8321064e3da445e878b055e0aa43c887931ee60b347ac48bd864e0c8415a88bd059a23022bec0d31e5e056c063802d005200ac050818b0016003c004800d117e3dec3c587970afa2cb46998d2f16562ca469881e11ec60ccc7b5879103321e3416e8f8b05ba0cfc3cc84d5029a1a2433386a9040615ac3d34f6b85de0b647b5879d09a2053434286630d760c7414b829f0f261e941478f858906183a7b5c2d905de11f419f879909aa053434286630d760c7414b829f0f261e94147860e9ec73e1413481a28afb00a4063815b005a034c7bd857d02b6031c45f8f7b05821e54182821f11a515f601488bf0272002c0068f6b1ec63dbc171857c9f1b2fdc5f983329ec709a47b14f6b80520274005800f001a3dac6e78f6f1f0a01ac1dd8dd109360b040874f8585ca15f27b7cb83170a0cca7b5c1a3040a3d8e3098103059a15f6160879481a73cbc0ad8103018e00b4014802b00da002c004800d01a615f41908f691a821e2c69781df1a61350619680c71ec515f60698f2f02b6031c0168029005602840c5800b001e002400688bf1f0a3dbc3c587971ed61e3416e8d411a5e15f47c5c79d09a2053434486670d52080c3d185670f4d3dae7be8d411a6234ee16485ad051209422bec78d1ed61e643d3856b1a76156c2be4f8985920a242d6825681f3031c07c4f8582b6031c7b7878b1f0a3dbc3cb8f7f0f220b6459687a70cb6135c0a6868b0cd21c2c32085b10b7216d43ce87a508fa3e1e2a786109f0b3e045968d2f16523e0e13483329f03068c6974f7f85d2066459bcb39166e0cca7bec2e90332082a7bdc0c71edd3dce16c8f729ef308341e28dce9ed711f419f8f6b1bbd30366068c0f06653dde0c88f530a420cca7bac14d04ca1a1c37c86ae9edb16942964f63856a3d8245fc10300da06340bc81031ec604247b648bd85a60a5415882b5055622f445f8f7385e21426284825e9ee30ba41994f6f832203e27b6c32300da05ec186851509f614047a987df00e620a27b5c1e106f13da60c681789ecf0cfc1bc4f658ab614b27b1c32300da05ec183830d0a2a14047a987d3901601cc3e94f6191863d7e24280fa9eb3230415a87949e9b1a2c18e86690d8138565c38b89066525163e28f5512893836013800691a7234c7aa878e81a73cbc09c815b005202740058f4d1c1a000c00280bd00c601947ac8e150b5216b40694f598746002c007800d1b9e0eec1c18dd09c2b0e8c014838302b6002c007810f05763d640688251033238546f7855f0c4938561dd8de1038a149c3124e0d82b600a40058f5f0b5216b42d780d39c2a383422380d29ebf3d340ad802901a2095c15d810e9ebb07dc7adc21f03e13d6670183bb1bf53d5e29c852c9e9b087c7a64f4782b63d1a7aac191090a03fa7a9c19101fd3d4618282cc81a309d40684f4f840a0cca7a6c10903e93d2e29c836483db07dc0f64f49831a0c1c0bc4f4787aa01e2222c445088214427a2c28101a13d0e05e8dd29e83196c26b831d029a1aec79fc7050d093cf618e86ed0dde1afa79dc65b0cbe15ba79cc5a90a593cde12b85a90b5a385279ac26d04a13cce10c81f09e630aec78e4f2f80563cb610c81aa8a131ab435786630cca1aec343831d0a120532795cab30b062aaa794cedd13993c9e28e851706620c9409284bb016e05f2792c9fd13ee15944e74f238a3a145c05e80b909753c8619282269e3f02f40034f1d843207d278dc3cf07093c6622c802501d53c5e05b80069e2b006c61c4edf886a2892768ced11dbe3c4e2d6852c9e230eec1a44ed19dbe14a47684f0f88320fe2786c43d07f53c2e2dc83f89e1310d41a34f079862003c5874f0586e61542781c21b03e13c061dc85769dff08840d74efd98d6106461c4ed19da2189277dcef70aed100e20180069df307dc0f94ef787460e0a77ac53f18813bce2eb89fa9de317545584eef80723baa776c66104da172276ecee11db93bae010800692ab19844ae89550b0624b276fc52b0ab6157c76886271dbe147428b84b90912069419282270a56149c775821b070a06941978325079e0f545b880211dd20d946328459176a0a4c14089a90b0226b2775cedf0912069419282270706086c77081f09dd3198422b85ea9dcf09d4772c0bd04ad3b8e28b80b7004a11641b280eb07be022c0034ee18ad215ac4fa4edf8a3a145c25c852b188a086c0f881f703fa2fe405e8257033e09d40e481a89dbb25b42b2896a9db727b44f88ed98b020e1276bc28103593b5600e80069da700e40034ed185763b1a767c201075a260a766c52b1d9711642084ec98ad215ac5664ec7843607d2762c5370bd9) (q (ReplayFast.packedGroup 6 0x186c17b87b10bae1aac32a87af0e1e0acc33687c3037637e436d8465067e144426387b6828f0c8403682af05520adc3f6814f03163cbc7c586ab0fa5045e063806d031a0c840c084ff09f613940c58147018e01b40c683210302140427f8295055e0aa408b832102ee000c3f94177864205dc00087f282ef0c840a7c421000d045e0c58f8f0f0e3cbc7c582d905fa1422068c4e7031a031c0168029005601b4068830d029e045c3da87ad00e61ee4280817b0222044c7d74117829e03441858307064a139c0c680c7005a00a4051818b00da002c007800902ee14040bd81110226045c7d7882110121fdc40c8659068614943bf881d0ba606da3bfc47f08f220541f988168a9b06640f4434389c2138c0a883431a6505de0a780d1063e06342a6851302ee054a2a6c02909ce0344186800b06163e2c7c7802d1f26053c192818d018e01b4007800902f60444089854d08ee120c7c881bb06e237e235ac1bb06a6001a2f8cddb1a7e0664033454d8a4a05447b5414f81a20c1c17784e701a600a4015818b001600240a7877f0f8e1ecc16981450d0619b435a82c30c2e1f120a7c0d1061a0c2c183832505de139c0c6815901a6031c01680290142062c036800b0012053c2f785f10a0215340bd45f1861a0c2c183832505de3eb22f7c7851042202416981450d0619b435a82c30c2e207a2a6c54d0172002c00780091f623eba2a6c09d0016003c00485251ace17bc0008f370a9a153c1a585f09acf0274005800f0012359c2f7c0b90bdd359e014800f0012000401d8f370a9a0dcc0e38d671e8a356a7d6c18b1f163e4c7c787d30f0e196416981450d0a198c35d831d05363dcc2a781e9090609b47c34f73905601cc3f1414f81a20c341858307064a139c01680290142062c036800b001200340a78fab0a020d2c7b94fab9f5620827b9c0c7031a05ec0ac800b001e00247b9848303763ec47d7800306e20d340e38fac9f6300ec1b88d329f5f0d3c0034f73813a002c00780090a4a3dcc0018f370a9a153c0e381bb06e63eb6014800b001e377c7a28df89ee717bc000803b1a660dcc79bc34d038e079a2f7c13509b601947b5414f83163e2c3e987871e5e0a5c7b940d189ce0634063802d005200ac050806d0016003c004800d1ed2060428a85170a0203440888113022a053c1758332888b158429641bb8bde14a42f841b79e6e186c30b8838829f062c0a787af0f8e1ee43d980070cb201cc35587ad0f6206ec14985a904a9053e0a786590fda1114410414f8316053c7d482550b52001c0db8292829f0ccc0a78f6b9ed634ca222c54f1f0e183c2ce8254828f1dfc3e387bf0f7a19642658445028d034600680090016031c068806d1ed206340c08517013a3dc440883331e9709a469748118076018a3e6c54f1f0e183c2e187c98a6a17ca36cc5a50bd512763e480730f990346063806d031a060427f84fb09ca139c06980290056028c0c5800b001e0024006849d0fda03443d7877f0f861efc3de82d90db10346063806d1ed202e406847ed8cb2197442246d9899605142328d40824f19ac37340d1801a0024005809d09ce01b40638f69031a060428b8127014200a428084ff09f6144c0ac8135000200ec0218f811a5e2cac69a8333059e081c1e586d90fe603443f647f3844a06d41b247ed83163e2c7c78787052e1aac17e8f4110211b663f987ef06fa1fb224ec0c700da06340c084ff09f613940c58f4b0f5e1dfc3e387bf0f7a0b640a286590996111634186850cda198c36c86dd088a127430a87c49e9701b40c681810a0213fc27d85170a263da404e812701723d2a7d5c6591f531fdc3f586ab10113d2e09a80010076010c7c08d331a5e0ccc10383cb068a153c7a581e6824f06340938fa105ca0cca7d0c0631f01139e0c680c700da139c19081810a2a03ea7ccc6650ded3d360a38d418a221a1438286dc89cf063407c43f3898a0fca0bccf4d0289034e063802d005200ac050818b00da002c006810302b6034c0bc83211ed235043c582af05520adc3c887930f4a1974355810c8987130c26e84e10f421e741f9c4e707e522f619f80668d570bc445e44218366089213fc65d04ca1ab433186bb0dea0c7413f860282f3034c0ad8103005200ac05080a30016003c004800d1ef605e43be878b031e3e6418f842102a61384271879d0f321e9c7d081990f1a0b7c3554fa18692373a355c6ab0f45108e0c784e300c20552210cf99063e056c0148009001e002c051810301a63dec0bc877d031e1e440a984c309ba138427187a10f3a1e643d38fa10cb616e408686190c821c1c38486650cce1b5c3688423092e0eca1f9c46307e614442108fa78dba3e9638286d48dc719a437185109f43056c06982d102193e7e32c88bc9f33056c014800d0012003c05180a10056040c0698f7b02f21df40c7878b1f320bac0a984e109c63e343cc87a70f1a0b7c36946ab899a15a435546a78cc21e9c3d287a3099e0b7c2d9846b0ace109410186d70df21a9a7c6c2eb1efe066403083491f193e660068009001e002c0c580a3014200ac014802d02b6034c7bd81790f2e1e2c3be87911f323e8416782ed0f1a1e9c36987991f461e742dc81a303d23e7c6ec4fa3867e068c6e74fa1831e0cca7cfc54f0b993e762308477090611f43cf87a50f3a0a7c2db84cf0af9) (ReplayFast.packedGroup 6 0x183c2ce83090f910be6037818f018e062c09987cf05f2118428a851b0a4211dc241847d0fba1f8c3ed865d053e16dc1f9857d0fbe13343eb83870f8a0f2402c80611f5e068c387c11b1ca10be6037816703160be43f1865d053e1f94284c2db117d05de14f865d02ed0be6037816902ce063c330854f1f0e183c1bc85b10b9e098c3ef87e70cb20be43f24179801a003c00580a3014200a401680d1022603e40bc821301a200a4261807889cb06c411644c38f5216043d142b9831e19842a7833303d20bb40d141798f22031c0c5813311a605e47ce87a682f31e447cb818f06961e7c15c84c30f4a19740bc44c38a9e3e1c1bc860f0b62173c13187a90f42196427582ff0f4e0be616d84c90c2a0b6632a86410e1e1c4438042b986961e7c3c8879305721e9432e86ab0f2a130c168c2e7031e054c08c811d1f5d0ae62a7834f1e6d09ee211879882f305e4261852482f30a7c32e84e509f21e843d485d105fe05e43ca817785a2186c0bb4179831e0b9c181833281f3063c07c414f829e12e2089c0d101a600b4014802b0142062c005800902260a5413d82d90f6a230c43482b10572059c498817912850b6614a82af056a0adc3f587970f0a0b6440e427b82260c840688029005601b413d82f90f1601bc11587ac890f197c3e042f9865a0ba60638f5e84f7044c190829501a2034c01480a100da002c0078009001a0abc15482b5056e09ec17482f91a5e077c11242f9813a01b401d881100ca0c9c190822503be3de2174c18b0efe0ba403782f90efa1e440bc87a485d31e3c3c087cf0fc60b660b3817985b219740bc42c780e601c43c7427b856a0aa41578321052a062c0368db903be36ec11282190efe1e043e7827b05b21422089c0d101a6031c01680290056028c0c5800b0012044c16387b5118621a47a9816908c21204243893f1286134432e8f4c858f044c06880d3018e00a4015809d00da002c0078009001a3d543c5806f00e21eb43dc82c716822cb46998d2f165206840cf826305d204c47a2c30506652d06006800b018e3d543c587b9058e00ec032822b06460c94182830902621ec427c84db019e149423b87bc8bdf167c29642c796fa36e45c081a1033e0ba419983090f62033c1a587bc82270344069802d0052062c036800b00123dec089879700de059c3ea85ef0455051611281b11f51044e08980d10016003c004814506460c945a08d331e8a098c16381309e8b002400580d1022605145a08f7b018e00b40148133060a04c405c812d008634d4797c4891a5b0f541c24b4180760b1c05c812c965713e42924145828a044c04e800b001200343f08811165a2ca41998145001a0024005809d02261f844088f4a828f11f421a4133828e139a098c133000a04c23f0c19905d23dba3c3c4f70a491abe59f8b4106651a1e19f84df0791127627c828e828b051405c8112851f0e1c1ef414780e601c446941459ef6044c06880d300520284005800f001200340a2814704260c1424e812c828f0c94191814700762cac699828f058e098c09841479f5e0a3c32c8f8e828b3dec08980d101a600a404e800b001e002400681450426051c24ec03b1f020bbe0fb81f0828f04b47d082e51ace2e345c58332828b051c01d8b2d1a663e04594833305ca04c40a2826389f21f1412fc4d909b60d220a2cb2d16520ccc167818b0f0e051479741479f5e062c3c38f2f05b205160a286870cca1abc12f8263053e16c47b9866109063e1a089cf7b01a2034c01680290142062c04e800b0012003424e800505de1e5c03787d5028e001408987e116ff0c141848faa85df127400280d3013a002c004800d05de051e6dc81471a59139e3cd806f0fb10bbe273849d000a3dec069802901420274005800f0012003408981f71b7a34b45bf806507460eec6df8d490d720a3e177818b0f0e3cbc14782d9028a120c3428f730cc60a7c6e0c6bb06391f865be8db917023d3c696449d9ef60344069802d0052062c005800909ce0bbc24e879700de1f542f7c3050bdd1276069809d0016002400687e11b7234b40cc806300d600f41d18dbf093a1ae61e78380893b034c005800f1b7a0024696809d0fc200346dc819900d60f14031803d0786139c7bd80d1005a00a40508371093a0c141848dc51b7e095c13685ad0b5e371c6e58dc1097e18bc24a8838893b06645bf832505de031c0c58787093a1ae416e8303028a3e2c342866304da1aec7c3831d05363dca6b3c373000e06cc0f347e19ef6034c0058009001a36e469681a303ee08243f08d49842607c23f9c5910b191f8600580d3001e36f40148dc506e6370c10f85910fc11f4e12a85af0b4610d23e8c0cf0ff50a3e19282ef03161e1c79782d9028a1a1433186bb063a0a5c14f8f8b1ee6153c307828f03cd139e069800b001200342738b7d1b722e047c147c586e214923bfc79300de1f4235cc49d0fa607ac46980710fb1139e5be8db9170234b40dbcf4f0345053e205840d0b5612f20a3c19900c5045e0f181e90a66071a089c06303463522068c0d3018e00b4014802b0142028c0c5806d0016003c004800d031a139c068829506423da40c084e509f613fc2808117022a044408981470f6a1f1c3df87bd0f66196417b861b029e0ab415387c30f5e174416881778caa1ae418e414f8f8e19643de83f30f76))) (q (q (ReplayFast.packedGroup 6 0x2ec051c03f000d028626e811f02a900b6192851702fd00ae016802900560284051818b0016003c00680d301a2044c0c780f9052a0cbc09981450f161ed40b3816900e21ee424381770f76053c23085150a3611dc24187bd0f86033c1f987b10f7e0a9c3d785b70afa13343db83870f8a0f24030805903361c3c7d74177865e063c270847d0a4a0be427e87bf0f8e1ef406787b1055a0a9c3e187af0ba205dc3d9834f04fe09ea0a2c06d02f2051213dc4e104f509fe08e8119000d09ee193829682f30c841154145855204cc163877f09ce051403780cf0faa0d2c3ee414582660b1c27382a90efe0adc157832f064e0a540c587970f221e9432e86ab1eb205143ce846b0b6e09fc16b878d02f211dc3cf83f30afa1e84266812104f505e61a582f90f3e0fcc3d04145858e139c27082d08267063c06382b5055605140998933019e250423d80fa828b0ad40c780c71ec104ce0c782e881f3044c06880c7005a00a401580a10146062c036800b001e0024006813301f21e2c3da806f02ce05a403887ad0f7205140bc86570cc225143e1828f061e1eea147c7c1165a2e145c6833f033e1edc1048565173505e6175818f090e0a3c0a7847702f10a3e175818f09c211f429284fd02f31ef406787b106120cca0a2c0c70f5e051432b8661128a3e543e141458f5e1ed424381450f76053c230851508ee120c3de87c307e60a7c2db87bf0afa133414787b6829f1eec17c834b0f7e0fcc3de41458f6a11f40c780c709c2149427e87bd019e1ec418483330f6a0b3c17687ab128a1b4c7d187b68267044c0c780d101a600b401480a10146062c04e806d0016003c004800d01f204cc3cb806f02ce05a403887d51026051417581790666053c182830908c2146c41088090fee033c40b847508f2205440e85d30f9220643c782b9023e0d6400342b98a360bac14bc18f02a505e640d881f064a2cb45c08b8d0fc200ec3e580670ace0f145cd414f85d6063c19983050612208440487f7019e205c27e814f103a174c0bc881508d61f2417c881882f3063c2708524829f063c0a78179068614920bcc3471b79053e175818f09c217140a9860d017216a412b4145831e1fac5bf81450666195c330881f1f2a20720a2cb7f05ce207c32d814482670034004800f0016028c0508029005a034408980f9031e034c063818b013a01b40bc82eb052e059c0b480710572118428a851b0a4211dc241847d026614241998305061206ec2e182d90ffe20dc4068f910f9220cc3c7849d029d0b6618481bb0fda0bac06784c3100e200c3c7849d0ba2053e0a7811f0be104ce03780c7031604cc3ee87e30fb619741f986a70fbd0ae6038816902ce062c04e806d05720b6432b866108c613941a5882b105a2094187c46b061d1396272866103761ad43ff88371f222e8a35ac661019e201c3d488028b871ff4067883088c70c945968b81171a1f8401d88bc85b30bac0c78333060a0c2416c8463069620bc40587fb1056174c35a882508d61f243c3882888c70bac0c78333060a0c2416c87ed0a120be423184c30ffe20d441b880d106220cc2358f910f91130e06787fd07e62002231c2eb031e13840a98157007602e409b42d98a9e3e1c2e285c30c1e16c41a585cf105a20bc40588250cb60b6215cc16900de031c0c5813306961f74067877f0f0a1f6c23182b90cae19843f287e3061f16cc26785111f4e109215cc2f90fbe0fcc32d87e4852f0bac0c5809d00da0ae42728793052e145428d8477090611f43cf87a50f3a19742ea83f303761e843c787a7029f063c0aa814f1cce00f46b3429789ca1e4c261879b06961e7c14b87a50baa0c3c3c9879f0f4a175432e82f90f4206ec1f987990f391e1e26e87868f931964262861b0f4714443d186548d6b0bac0c784e10f32054c0ab803b01721ad216cc2d50c2e133c16c47a7823e359c6fc47a39f361b6a3ccc2eb031e13840a981571bf200ec19f85f08b87153c7c385c30c1e079c0da85f28573062c04e81330572145428d8477090611f43cf87a50f3a19741f987a10d4f1a9c3c7c2eb0f03063c08d81528d4f1a9c08f8fae8d4f0bac0c78155029e00f47d742b986961e7c15c87810f4a19743c2879d07e61e8417c83250d4e3e343c6478585d6063c270815302ae00ec11e8fae8f0319847c385c505f21e743d087a70cb60fca15cc34b0f3e1e4c14b87a50baa0ae4187c1bb17450ae63c9834b0f3e0a5c3d285d50cba0bac0c782f90f420fcc3ce84e10572054c0ab87e10076019c0dd833f1bf10be60c7879885731384168830e852f19843e64179801a003c00580a3014200a401680d1022603e4069818b00da05e40b3816900e20be415c84610a4211dc241847d0f0a1424272818f0f021ffc41a8831052e19742db86ab04fe20341678f448f03033c40187fd0cba0a7c2db83f30afa2004266849d0ff1142641384e50fa10ae63c782b90f020d2c272818f0a121ffc41a865d0d5620341738305066606ec41b85d31745142606788030a121e8c40381bb0f5317445d147a3831e0ccc18288070fea17440bb88010f3313745954509853e1974167831d100a1aec2da86630d5a099215cc4e50ff60a5c3cc82b910561974284882c8f330c144178f9f10151e3e3f7834b0f0b1fc406787e909cb0c2427247818cc2153c7c382b90696) (ReplayFast.packedGroup 6 0x28cc51b85c31432159457383e709a6198451a8657065e0c941b9878d18b214fc49a81e70a72071c0cd8047076a1aac36786630ce21b7428880830ea608e426680a681070cc4057808701060ba20cdc5c314320cc4058819b0ea51a0634085210f1a28cc51b85c3143215940bc851d06620cbc5cd81010866201c0768bb5016e1164073478d946628dc2e18a190aca05e428b8331065e0cac1928021004a0d4c0c08f77176a289c47280cb100d173629885528b8728cc2e689350d0228dc2908331065e1e342b385c312e91e363308a351466173449a853f0f19173634081790a421474198832f065617343c8853b06f2079c19f8027144a2e6c0808807018203b44438bb502ae01640a987978166001a3c8c5cd0f1b05e462c868102f2003c1b98c348b9b05e45198a370a4214742b3879912ea14243a985cd079a0de402380610a76221c3c58a250d561e343bfca3705c2135c51983ef0472062c3308a350cae0cc43bf478b946e0b8426b8a3307de08e40c58661146a195c19885b308d61dfe30286f50dee198c33286850ce61b7c0a580a70a22040c0b1806d005a23922e6ca33146e159c4ba87990cc228d432b85210a3a0cc4197832b066a0cfc51285b308d6133c2e6853b0c0a1bd433186d5084a040440380c10efd173651b833f144a198451a85b31466159c4ba832f03d206642e6859118b51a060bc8661146a28cc51b8521065e1a0429d853f126a2c5c1bc81e90ace15944ba8a1903320cfc4ff85cd0b6a2c6a0cdca33146e15940bc8b4b009a066c44346a78086001a0b5c0c7146e195c28b8331064a135c170851102960c740b5810302fa2392340c1790cc228d45198a370a3a1e442b3856512ea28643cc87970f160f34023805f00c21d4c443818b0472135c17082e70ce2198c342814b029a1a9c34047998cc228d42908331065e15f23cbc661146a28942358a370b6628cc3c885651432159c4ba81790cae0cac30286f70cca19cc589850916361d4c11c85cd0b8e0b9c29482110f2706642a942e7808e017c3a9818b05cd1e460bc8b168f1b16c421d478b82f228cc51b833f1432159458b4681820605e43308a35146628dc32b85210a3a0cc4195843b02a616c444386050da204ec37b85670aca19944ba8a190ce60f3402f875304720b9e1f780aa82f305e43308a350a4214742bb868105ce11ac2378a25142a0cfc2194787893630f23c2c23907de166a387c2db0c890b9e34081790aee15e428e833106561c3c173877f910e01840ab42e785ce158c3308a35146e195c2908331065e1b442bec2a50af91c3e3308a35146e148428e85b10b663b7a368c2e109ae181432286f50d6b1c1438146ab8cc228d4353c47304f6201a340c1790af207dc2d780bd04ae17c615d81f28b8714243a980310afb040440345098662017c05844e5898627fa243c5af0a590b9e1738a330cc228d429f89350a7605e42d780bd090e094a266c06d0455121e197854d0af10b9e5198661146a14f450a817905ce15e42bb8487078a0cfc51b8661146a28942d9828e890f28cc3308a350a7e24d4197832b090e130e0cc8272893b19ac34044878cc228d451b89ff0b6a314c290851d086230dc512831788362e7a173ca330cc228d429f89350a7605e42bc85a305af1984197852d0b9214e4167c19903c90a562d185c682f3198451a8a33065e0a540bc853b0a7e07a449a417982f20a54330852b0ab60b5c2e385b10a4e15742b185210a3a0b9c2a8831708660f142bf82cf14310c5e02385b106560c9405e8257059a040c3308a35146e195c2908331065e04044038189054a11cc30286f50dee198c33286850e061bac18b8121110e135c170814a862f28cc51b8657145a1044264834b0c8a288c18b83e10b350b9e19786610a560b5c2e385210662121c215810103d20de458982e7100d121e6208c610a3a145c25b8c4f092a28b20bcc6610a56156c14a82d70b8e157451a8a330a3a145c195820b02f215fc1e486870856285425b853d145a0b666308c41092a313a14ac6610a56156c2ae8a35146e148428e832b064a0b642d885b3144a10d405e8257059a0a54231c03f1dd511865d185f517310d0e2ae85270cc2154c2a881990d0e15fa16cc343028a0b621f9c53b06f10d0e0a2828e861f042417cc61917cd0ba651184f311c90b9e50a803712690b662ad852b008e158c3308a35146628dc32b85210a3a0b5c0ca820912ea15fc11982df04060f14354843b0cce289438485b3099e191216bc32f06560c94139825304a20b4605c82cc859f28cc1f38a3709a6011c3308a350cae1474198832b0b8e0b3c443805d02a61d4c05c818b0472095c090811504f628b4472880709da11cc28886e10cce19d4053806d05290b3e26986570a4214741958325030e0b8432287090e16199c33486d10d160ed40a58335020610cc1668ee482f3198451a8a370a3a0cac10585790afe149c295855d0aa20f2419f85c7144a16cc0bc42b9969607ec60142959466145c192822b07be26b42c28a22851f2e7c0088b4c84f71484198832f0201066e28e83310656055a0bccb4d0656302410581fb12e9044e2d5811282ef16b416580b904ad053e10d8c22828b168c7764133807e04da096c2cb0259044e31184b31da103e6192802700420892069c45906c903460128364819f)) (q (ReplayFast.packedGroup 6 0x6543308a9b153a1484198832f02221d94057803900ba227c03484d705c20664501829f02ce02fc3634167830e3dd202ec331015e01b41118047032a0d0c54e8a970cae148428e832f065601744c582330ace0b7c5738b1704061a8c354866d0cce1a3c38481011736054c322882301da040c2818bb502da05d4481411184461474198832b013a04440cc806b00ce00ec0a941118a420cc41978a030d8e198454d829f153a0b6c11181950a3a0cc4195847302ce02fc44f81530076044433186ad04c104463308a9b053e2a7416d8a970472062c32b86bb0dea0c74302853b0d3609fc0038a4102220bd448141678cc22a6c239829f153a0b6c54b83ef0472062c1118047032a195c28b8331064a099435686630ce219ec35d80a701e60c7403680c702ce060448142238686198454d8a970a421474198832f0656088c29f894b0a1606645018157113e040441180bf0b222e6a34dc32f1ec5142e54b86fb0eca0d0c54e851d06620cac4c585671696012c28542238a3a0cc419582230d92142e0ab889e84471a6c28586ef0686198454d8a9d0a421474198832f1296154c29382230b662a1c21a80b102021d944118031160a2c5c089862f1641088e28586611536252c15186ef032a088a34dc50b0dde06543308a9b0a3a0cc419585b102ae227c364894b0546088e54e832b0a3a0cc40ab889f05c2135c0c38521065e1bec3b286eb152e0fbc11b8a9d0cae0c940ee869b0d3a198c33287030ce61af432280a9063a01b4111822d1e491bee19880b08d931b245018343153a2a5c1988199131602c426687648ddf198429981e10aa51b261a1866115362a742da86c9028a318a364ca9d06862a5c1958567041e262a285cb4900222e621a1c32b0afe142c1a1857d828a082a1a1c50b0afe0cac364820b0cc22a6c54e85b3150e142c2be857f0aee0d0c3308a9b152e06644a5853f0a420cc419780b116261d94375c0310d8d1b262be850b0afe198454d8a970dd606644a585770a7e149c2a98c5a8afb142c3308a9b153a2a5c290851d0662280c36485b5169a1bac2bb81a10ab61574636857d0dda07840588b1b18b61d9429e809f14d62dcc1bc803f003e0d2400380bb08691bb61928227184a086c4e746eb969a004c60446c98cc2172429585768d571a14382867a8a17198454d8a9d0a1616d43558a028a1715fc104832f0d9207a4285894a8d9315fc0238563152e195c28b83250a7615dc2ad855d0d92227c02e8765031608e41f7859b0de219a433b80a700da08ac1ef89cf00e62a12364ca9d0cae147428b832b064a061c26b82e10c8a1c2c334868b0296040c16684bd14820424548450b8afe158c3308a9b153a2a5c32b82a3046e14fc364805d113e135c17086d10c8a142c384859b0dd3199c37646c98cc22a6c54b853f046e0a8c2b186570a420cc4197876507de166c37586650dee181423986c78202208a352c32f0d491aae197857f04121a9619586a18b6209ca2bec613153a147428b832b064a0b3425e8a410c322a42284c32b0419133609c81f70ace012c0358b4a85cf18141b786fb03371bbc3644179841215e20b5c01f000d020e19781e680c3198432b85210a3a28dc5198a35010628541f5846f0a7a066c266806112ea08cc2b3859b0dd61994363817902d60dba0bcc179008e09ec4038083142a0cc401980b10ea505e65198083142a0fac3308a350a7a28dc03089750ace195c119859b0dd2198c35284cd02f2318c2da89ff05be0cbc1958203032a09ca030c4cd1466198451a8083142a14f40bc8a37065e0cac2be85b513fe018450c856518b209cc33081990ab105ae19a843a80c3198451a827b100e0a940c48083142a11bc51983eb0a121a84023806100be221c3a9823905ce19c433986750cc6199433386850cfa1afc370816b01e91a862848661146a28dc2be85b513fe09ec40382a51466020c50a853d08de0fac0bc851d06560f341088335032a06641b789350d9a08dc0ee85c38cd61a822bec661146a09ec40382a5099a28cc0418a150a7a11bc1f58179146e195c28e8c630c0a159437d8a190cce1b24284836f0b860cd41e6450984f6201c0418a15006614243a944cd9466198451a8083142a14f423783eb146e195c2908331065e16c426689750466159c2cd86eb0cca1bdc2be8604899b133433080830aa214a42e4855902f20cac340c1990419170e0238a330cc228d40418a150a7a11bc1f58657054a181437b86650b860624339888700ba1d4c11c80aa8b87011c5198661146a020c50a853d08de28dc32b86d10efe15943a9805f1431139605a8006899b28cc51b81790cc228d40418a150a7a31642b28a190ace25d42d8846f0a420cc419784cd008e017c0308753110e15f43bf44cd9466198451a8083142a14f451b817918b2159c4ba82e98656083a0cdc083068e28dc3308a35144a16cc5198083142a14f40bc851d065e0cac0cd8a19079a011c26682e918c6159c4ba805f00c21d4c443878b05460a7c2728934899b14740bc8a371466020c50a819b14320f340238661146a14f41978c590ace25d402f80610ea6221c3c582a3053e24d42a689fe85d319842e385290aa1066e2b283371869020e0bc8661146a28cc51b85c3143215940418a250b66318c1a48c350b8e1684628841b1735020e340833502f2) (ReplayFast.packedGroup 6 0xa0e2d8853b0c0909fe3308ad90cf609fc13d884084ff0a7c0c38473017e03ca08dcadb0cc22b64023827b1082062423982a50506283c16f86ab05be1f3448e87b904f621040c4851d06620cac0a98103007609fc375800714ca1c0408d82f50cda2b3c34784ed02dd1bae56d866115b20a0c50785b505b61ee432b803b04fe001c532811b159e132430c86408da3062426b80bf02990b7e13d88410f9a24740658ac7018e0a0c50787110f72148428e851706620cac3f0845f017a001c01c803b0f9602fc5c0815b16a90a0e3e6891d0e221ee43308ad904f621041528473008e2b6c290851d0a2e0cc419586d10fc20b7c0a285a30dd6001c01c803b0f16054c45b84d705c21e6c0608ab70506031c06580c9158e018422f83fd04762b3c3138a6505f3041c17c42838656147419887b904f6210438887e105be1bac003803b02a622dc01e85b10f9a2474023828300c20a2c11d8bab020a2992375c0b5017a08f43e486eb00c10b7e3e6891d0f7209ec42082df0f66001c05a823d0f8e2eda3d9c7cd123a1474198832b007200ec01e8b7302a62f7c0ad88b70f6a2eda16fc7110fc21b443e6891d0f7209ec4208adb0cc22b64290851d06620cac2d98ab7086a02f40038ed3007600f40a988b70f661f8c082810714ca2b3c11d83fd00c20b7c56347e397ae17d45f1446188c22e7a3f0c6610a6e0a343efc5a90bd91e2e198832f03d202bc4ac80310ee91b46388832f06561bbc13987110a6619842d885a30b8e15441b987110dde14ec3dc866115b209ec42082a508e62b6c32b85210a3a0cc41958433017a001c01d803d02a622dc36885630f160f1c02e47dd8a420de23cdc1890f351bae3308ad90a42145c5dc845f0dd51f6e330842b0faf16842e347d581661f4601d80068cfb1be433e47cf8662021c05747cd8f221ee43e1c0070f83145c1988325016a02e40be46ab916e135c05f814d0d5603ca3dfc6bd06391eee58d80ed173d1e4619880390f211c463dc871109ca0cc4192803900761f0c112802d13ee2474037877500aa014c02e857f06861eec611471184f621043df87c10f861ee40038adb0cc22b6428e833106561f2450785b50e222e7c05f80b90f97054c45b471184f61efc42087c10f861ee400387c90cc217242908517065e0c942ce85a10526117c38847c98a2e0cc4192823d017201840be80c912391f1e06480608f872b6c28e851706560c9401c803b007a2d8c76882cd097a2ddc5328619159d1f063df87b904f6210428b8331064a01b40c0891d0192056c03087c1000e00ec3dd8bc48f831474198832b047a02e45078153170202fc45b47bb864a01b410c87ba8f7f3c845d6821b13ed1ee63dc80210f7b0cc405747bb845a27da3dcc7b90eea09ec1ac884088430c94210435980060004330851706620cbc19280250042009c0c081e7123a14c41ac8551158e3ebc0658aad00e22d5a3dcc7750006000413d88410312011c4ac8031046a1aa43dc86650ce602ac1f18faf15591ee6018866115b20a9423981890cfa03d43dbc0c70006000428b8331064a3ebc0108aad15e60604038891c8e232b1c06680608d63126c567435986620d641a98aad015e29e43ba803300e22bca141cadb05c2135c0c386570a3a145c17d828302961a0c345866d0cd21a3c385816f0c8213b430984bd159d0a0e17d866115b20a6c56d82e109ae195c28e8517020e2b3c25e86131da2190414187010e221ac23dacadb05c2135c198802d123a031c3308ad90cae147428b8bdf16e6041c0b08acf097a184c7688641184a1c04145866d00c21ac414d82828f670cc4016891d15b6198456c85210a3a145c2d885b30b6a2adc50784350b5e11640758411051608ec25e8a651da204145e247b186620cbc29080fc8f5f35040a547ad8dca19fa3d5c21b18411ea610d8c168f4f01040b540358a8200d2148c2910bd90536170814c8e1f16d4387477f8cc2171c29585788ea71d4c29e877e8ea71d4c53c454d865e1532101c53f04051e9628881710f3a1b6a3cfc5110ceb19f437c86de8ccf199c33a479d8e221a3a3cdc0f70d560532364c6610d911e661ef83648f2300ec01646c988ba17aa1a1c3430d922b6a3c6c0b10ee91e2e56d850906851dfe2a189588ecb30e41d38c488ea714fc4a34035806a2c4a376c66115ba2b6c290837914fa14f40198b128dd7175456346c98ad2267a363c9fd0b0a2aca35dc32b041615fa356c2a50da11aa6330855915b221044ac8a790a8600dc58943438aca15ac4cd42df819217545dc405d80ba0d0c54b8a9d05be159c284898a8d47311c24a8c6c85bf0d0c02e82619806005c5cd423380ba0d0c54b8a9d065608444c585670571088e3358678840700c4589405d80ba067c0a28203044607dc3308a9b152e01744a5853f06862a74119826118b218bc63082df0d46273c19282270456007c01c81c5047a001a351c66115362a5c02e894b0a7e084c10f821b16de3084285c01f03850b7e293852904cb17c431242618cc201742e642338cc22a6c54b805d129614fc62d86ef0dd9080e0d0805d84460d0c3308a9b153a2a5c290851d06620cbc195805d0b6216d42d98a03150e06644c58567162e04440808153086a2e6c411803b017a03b40338007176a059e00e80ae82230cc40358069007202ba02ec223008e)))) (q (q (q (ReplayFast.packedGroup 6 0xcc40aa811b0cd6051434281fb14be225408387c311ed07ee19581450a3a0cc40aa811b03f622c43e185e883f70cac105832f064a042445d88750c322d440fd8c0c8d0b0cac1058b3317ce2f040fd899f132a18644bf466b8b3e189a2bec33f0799046e195857d02350e460858be685f3147428b84bd0972156c2d5862484ff19ac34c411b84fe010428e832b0662046c0aa85b10cc2145c19283910a4e14ac2e386850ac615fc2ad83c90d0e12f416687db06c201f4045808d061e1a3c17c86a116862ccc5a381eb092e297a350c0a50cc2195c2908331065e040402587790ef61d7438e853d08de1ab217cc99f119e265417c897e8d1f21d40f588948d0b010428e8331079602c41d7439180821474195833102aa15e41e5805d075e0d0c336807d00f621fc0528585114909fe28e832b0662046c0aa8325015a09fc02283af07160e44115868f0af21a12347c51d06560cc40aa80a50d1e22ec2b388748d1f0cc405680a50d1e159c3bd89fd1566012c0398b268d1f02944c7858512dd1a16192822b066202b45a58b71043e1d4443f804b12dd0ebe02e857f06860eba336cbdb169604ec5cd42a38a7e0a8c334cf3d0b35199645c853f10d9198e052866114d214fc49d45e98212041448b44c386561aec108430f861e21fa224c2c103e50c3e4fe89f1061e26e216fc10917cd046e28e833106560b7c01f80ad02ae046c02e83af028a1aea1d7c32b1696083c1acc2950e5601443a34295809a013c43a411b86561474021803f0796046c34382950afa15e214ac5170a4e0f7c1b0427f865615f208dc6610529029628e83310656046c0528157116d029608d8331065e0cac192827f018e02c47bb87751082029402e804d15de03b459640fd8afe0d0c5a540a58cc22b64192832b065e09fc0638f7710820cc408d80b10eea03f456d80a506b216cc2da8ab7141e1a1c53c86a900662bbc02584c313350d66052832506560cbc13f80c71eee1eec42040a5823603f428e83c90796158c3308ad9064a0cac197827f018e3ddc42082a508e60cc4058877515b60b8426b81870cae148428b85b10fb6191438186630dba1bd430185cf08be2b1c2238449168e2c3c052851082732f3c1d68b3281fb03f409c8acf096a3c8c192832b065e09fc0638f7710820cc408d80b10eea03f40218007075e17a4018835912b117a6198811b01621dd43db827e875f0c94195832f018e3ddc4208331023602c43ba83590d510a0e290851708be14d41b04139891203f4021827f018e04e428b8331064a02e40978eeb030108ce105857881fb09fc063811b0a2e0cc4192817d123a03f4567810709da2ccc2f488410192018411980bf141e0a0c5f3855f047618a2141cadb0c3208ec53242338cc22b64152847315b60b8426b81870236195c19881490d0a198c33d86dd01ee1444052878c81fb09fc063852106620cbc07e8233064a145c13f80c7066205f448e85210a3a032c0648ac700c20a0c1d78ab707fa12ec22f855f0bce1892141c23307d20a0c55b83af81822e02119c3250a2e09fc063833102fa2474195815f020a29941d78ab70bd2210406082330c260b322f4c27f018e1ec21d7c3250a2e09fc063833102fa24740828a6507d21484197828301fb03f44204283864a145c13f80c7066205f448e852101960324563806107fa117c2f4828284672b6c17084d7030e046c3308ad90cae0cc42d9846b0c821c0c383870b0cc6199433486dd0dae1a2c2888425029a0ebc1198387155a0f8c3c643e986560c942af82cc8507179c296427f95b60b8426b866115b2195c197832b04fe198c381828307d2158c38786450d42283a1f4c28302360cbc19583250422266c1f4866d03fa2cda336c3e902360cac14182110402266a1f4c28304fe198c3818adb05c2135c3308ad90cae1c3c32286a5141d0ed60288b4a85bf158c28e832b0086083c1e5834300b90a0e13f866315b6198456c86ab0b6216d450783b50d1e046c19880b10eea2b6c26b818704fe198c34286ab0b62198456c85b5141e0ed40a6804d04660b7c55b852105063d9a1dac2df156e0cc408d80b10eea1b3c56d84d70a421474197866d020210ec4208335067e017402683e90d620ed2355c27f0cc60b7c55b8331023602c43ba87030d0a2b6c17084d70cae148419786450ac61aac0808841017e283c336828306f20cfc02e804d0d630d0c577819900622562336c331065e14840808841017e283c08d80b10eea29e4354866d0332012c4cd46ab8662046c058877515b6135c0c3851d029a013411983cd067e1a3e53c8331023602c43ba8521065e040457b803310810b7e198811b01621dd438186d50d0a2b6c17084d7030e198456c86570a3a16cc23586450ac60b7c0a68425009a0cd41e6823285bf1484198832f01820b7a336c331023602c43ba8521065e2bbc01982df82022102141c6ef0662046c058877504fe198c367868515b60b8426b81870a3a145c1418335067e017402683e902962cf41d981031da20dec5a884bd0d610a0e290851d028a10ea13fcadb05c2061c08d866115b2195c290851d066219ec37a827f141e09ec4208473054a03d407980c101622adc3ba80310066256453c82df032a06644cd804b0cda0de4141843a8cdb08c419a833f00ba0fa436942df8cae0cbc195827303d2) (ReplayFast.packedGroup 6 0x14f40b38ed3000e00fc0aa84031175059e04e80370a42147405e8f08813b198456e80a502ce14fc4af80370662148428e832b013a02f405c827b086a0ecc0a988471576030445d409d865e198456e80a502ce14fc4af803500420cc4290851d06563b4c00380b1007e055445d81010766211c06080bf157602745084167806a0084197816712be079c29c8b13006a0cc4290832f1732040442380ed176602d4145800701c202240e3416782ce00d401b866115ba0294198851d0392067c13d884704061dec058805f1da60d2405e814682871984062c5311e0901fe29a82e6806b00d403f825d06e600dc19885210a3a0cbc19582730202050c21d8a11108e03145cf425d806a059e3308add014a0cbc0b3853f03d2257a062c0c5157501fe01a866115ba029453e853d00fe059e01b8c5b18020cbc195825c80ff198403f40ff96e62dbc2fa8b74813b0cfc2a683ae806b0cc401a816680ff14c42a8403580fe00dc19885210a3a145c1978101108e00d402380ff14fa027457b8b9f0062257c1d986ef06e62e2421d8b8d157610645ca80bd0b5e001c207803b007a3b4425e43b3806e198456e832f08c21f840f342e78b4e3ba204ec04701fe29f4198832f0a420404423809d00fe00dc3308add014a147424888bb01822aec21d837307660b9a07fc331065e14840808847006e198456e80a50066130c58d80ff15ed00d6198832f0a4204044238195006e029428e832b02ae156445d80c1017e2aec508843b0cf2012c026899f153a066419f895f052a00d233cc3350cc22b74052832f064a2bbc261803114fa257c19f8f7f01f915665968af7013e2d52274c3bb007a0192261c47307de08e40c5853d006602ac1b786790d8a1b32248c3310a3a0cac248442181761f421d9c037065e0cac45d80c1017e2aec508833f04e60664035425d973209cc12e8a1081ff00dc290851d066a107c07f4143806e198456e85210a3a0cbc1958273087628442db8aba81ff10ec55d407f80fe29f419885210a2e0cbc19280af0ef6009c01280ff0302211c48f803315e601bc11689fc80ff0d3c03f8ab281031b9433b407f814a0c942c289fd004e08b201bc66115ba029432b85b1006e14ec1d9827b108e062415284730c0a1bdc37c86730286011c03f87bd0ef608e41f780ab006600c453e895f069e2acc21084c280ff050c023866115ba16c41d9827b108e0a9401b853b0cae11cc30286f70df219cc0c480a500da05a43bd807f01021b1a0b4c23907de029a0a1c3b300420ecc37d877b04f6211c0a1802502d1130e2c289fc82d305a404f8b5501da2d5a0b4cb2d01da2cba0a1c6fb0ef602941f7832b0a3a0cc40ab88bb0cc22b742d8827b108e0a9401b853b0cae11cc30286fd0dca19fc37b86f90dbe062428b832515e62bbc57b80f50286031c288818102d2247a1d9c3b30cc22b742d88331065e14840808847054a00dc29d865708e6181437b86f90dbe0624052851d0656046c1b984c306962acc1f085a30b8e10cc1fe83ff15aa001c274803b0a22054c26588ba898700dc1d9837302361484330851d0a2e130c2d185c7086602f4003803d00720f7a26ac59d0bd50ece330832f006e15642a88533028a078a01bc33107660cac28e803702ae12460a983eb807619b21d9c27b108e198456e80a506621a6c4af80210406059e057877a806f198456e80a5066200dc13d884702ce02c434d877b05cf080c4af4167806e09ec423800111760cc41d9816714fa0fac01080af00c9059e13d884707660cd43308add054a16c40528657066214f41738b99006603b43bd816717650ece19886ed0ef6008405740378cc22b7405283310a420cbc01b810106f2211c53e86ed0a7a1dec5cc83b31626046c05780ed00723c5c5d943b38a4214742198699157500de3508a110fb60ecc53e80a50cc22b7429e8c4f17320cc4290851d0a2e0cbc0808b13108e00dc01980ed12be1dec5d9854d016202bc0888ed3077602cc62084b917ae125c56a43b38fb60cd43508a111176061c2d8866115ba029432b83310a42147428b832f0202211c08d82a508e6011c1f58a9d02220f9c26a854d12be14fc1018b991626313c302877b01da1bd437b805317661c1437c80070d9e1b7c05983b30a222f5c1bd849109722b521f5c7db0cc2147428b833f07762aec2e380c10b3e2e545d38b91096e125456a42e787d614f423782e68d43198412c85a30b911a665cc8c330836313a347c59d0a5e14b2345c51707bd00d601a8a7c8d0f07f4600466589ae0534332864483f7116407140fd81fa017208dc1fb023619b605c80068293135c17086450292199638585cd8dca1a2a261c52105d30d941af853106f10a5633085cc83f70cac19281fb059a029428e8ed10b3e0a5417483430a5a157c2ad83ca8687149c29c85310af20d0a174c59f1da20ba42ad852d0a7214c4610853b014a3b442cf82e90ab61984343851d06560cc40aa832f064a14e416b8b3d1c2a04ec3324343984216446114295852a0514261429580ba1474195833102aa15fc1a1866d16960a5437d872a8d0f2ccc0a286868bd317a4458889502162192343c013178117a62f488f7020e297a342c59117ad100e5a48bd702762e620fdc1fb0a3a046c33085170b4619ac312855f0b8e100c25c466b9e46001a0fdc51d0656)) (q (ReplayFast.packedGroup 6 0xc3c16f867713b2274c13289b085bf0c3c16f858113d91a9610f807a8ab30cac19282cd00f601b4115807d008a015c33a44918a4e147428b832b097a0e3c01e83b58aee083a101cb3d0402308a050c33100da00b4050821912c625a446389611dba042c5ed40a198520ed45e2407d80f601b4192837b00fa08ac352803b0ab2028410186c7043e12444ed89d90c2a274a224c6cd131d080e352803b0a4e0cac107857707461b1c1c040a180f601b419886a5007602b42ac832506f608ac03e85270656028409586bb0af2080c36386cd09221124367c1eb0c2e2762366c98d0b062592363c3d500f51aee35284890076149c1958efb041d1a9603d807d0a52149c1c88f2f0c451a6610f81f4872301b4192822b06560b341c883d50893087c4d8439186f6147428b84bd066201b4016821f07aa19dc4ed89d913a6099630b839080f7149c198851d0a2e0cac192807b00fa1a6401c803f0082022c0aa8b43179e14e460d8ed1059a12f462584490bd20b042bc8c4504020992224c699008207dc01f807b00fa2f3c2248c4a8d3301ec03e85290a4e0cc428e832b064a2da401e804307160e540568b2702aa2d6c2bb8623041e2dc45bb82cd075e08041dac2c104cb1ac430a897c80fb0f3c293851d06f61a2c01c803f00fa022c0468539069a0ed42bc83cb04ca0d147688c17167a308c1a183a9040226121dac5270656083c044857684cb0dec28e832b0662055410183cb0a2e0c9416684bd076a099436386990eaa222c51e84cd147d1a661bd86bb09361ab2132c3b506f614741e581eb04ca273430b86ce876b0dec28e8517097a0ed435d86ad09361ac21dac37b0a3a145c25e83cb0da61b3a132c37b0d760b04356408987460e0203dc5290a4e01ec1da803900822d0c1328579188a080404442658a52149c0fb808984ca010401f8bcf0a3a0cac198803902aa145c19282cd097a312c33a822701121a6233acbcf18960b0428e8517097a19d43238c490a6e306c10d8679936618544db4675814a0c3c2c28a48876b01ec294852706621474195832504562da401e8043015a2c9c0aa83b50af22dc410086750cf2188c1c783af00aa261233ccb5b06560c945bb82cd058225844bf858712f119d61ac8edd0b0e160c4c643b5865600f45938527041e15dc1dc801516cd01ee29485270d4a19e401c803f00f6189431182bb09120e0c28e832b0662055419283b50a72089a1dac5270af20dec0f98675076a0e1476e85811696014443e43b58b0e160c79588a30ad60ed233ac5270af20cc4058820280f714741958331007200fc0aa85270af20dec1e58517064a0b3425e86d500ba1b5c33a82df0b0e01ec04486cc8ceb149c2bc837b0a3a0f2c02e867509211b5e02e8a8d0b0229fa36ac37b0a3a145c25e86ad0d760b0424d8a4314b2160452f46cd86f61474195833102aa080c1e58517064a0b3425e86cd0d9e1b4c36a86150c3628fa36aca8d11322a3c26687628da725dc30d89828d9f0dec28e8517097a0f2c5a88be718d23b3c10089770216232a366c37b0a3a145c25e832b066205541e586ad03e21aec160849b0d8f29644468a5d099a1d5a35dc13917b51ac64bd861713251ab65a883ad18d119e6352832504561ab401d86b10d4a0dec192822b0d5a00ec5ad851d0a2e0cac33c46ad8a4e15e45b8837b0a3a1a6c1e58b27043608041d689628d4b1a9401c803b0d5a1ac6768869a8d5b1a9401c803b16b60dec28e851706560c9433cc2cd097a2ddc33c82c10936290a352c1f706f614a4293851d0656083c2bb83a307921a9413281f71a92147401f832b064a0b3419881550a4e083c2bb83a30d570dec28e8517097a0e0c1c082df85be1aa62c3858501490b7e1878581136a21f430d82de8d4b0dec3308325008a08ac2ac8b77070612545b687db0a6214e429a8b6316ea03fc10d864713f51a863a4875f00ea1cca34dc53916c51a662f485370cff191c6244679864a2d6c5bb849b0a7214d41168b750c8e02942c289f089232d44293851d0af20f2c63483ad092119de48589070b06235233ac6151505156629485270c4a04ac31144c3951e2a342b389828923017454080558b0226042b38a8280a71e444ea8907155601bc3b4805500a62a042b5898c88c326ec538858314d9100e0c380c1054203da1d9c9ab1de627a2173c1a90b1614fc2ed425d89b614920abc18f02ad08ce170864282cf144c1e5415388ee13f429240fd803a024204ec2a508e6144433a80f2806f00f41cd403581fa00d401c809d117600dc775409d8656147419880350072054c05c8eea806f027401b85210a3a10ec55d8167018209ec42340fd813a198456e80a50662148419580b10ef608cc54e80fd041e09741bc857714fa157429e8c4118660ea45a440fd953a267c02780fc84bb14ec1198a9d066202c43bd818b013a00d403680a50cae0cac19285630afe1e1410585770de21bbc2ae86e5044e19dc4fe81690f520ea410d8c1a84670cc4058809d006a148428e832b064a0f241e680410aba00841ed8095044e14e41b083790dde08ca04ec1430139080e28e832b041e0f2c1d74167806e198456e83310a420cbc5cf8101108e059c55d85b7142208f405a87c1146e2dec064891e82cf00dc290851d017a10d204ec0350cc22b7405283310a3a0cac010809d14fa) (ReplayFast.packedGroup 6 0x185c55546a58c8e02921adc02d0cc21b3c2f6402d86b600b2187c90b00de1db2173c90900de1daa089c66102263bc403041138ba2175c50f402d8a7200b2050c6a90d4900b60168325014201b4112830f0a4e14c429a821f1842317408986cf05cd1aee62486bb18e119ae4da8581137100b619280a100da0894187802d017a087c33586f68ec717d42ee46a58d4a1d8c2a1853f14d91d8e3308aa90a8229ba173c531061e0b5c1a884590dee0b9c630475f89620e823a9c5b313c919ae1aa8006896b0094003430f861e0d6e29c853101050c3e0508539043e0d6c0368325045a14d4298802d0a4e1d4c3af830f18ba1de41ea8c49074212d4335430f8a6214e429a80a100da0c94116835b043e1d4c187875f8cc2308461387790eea1d7a335c753014214e410f806d064a08b429a8531005a149c3b1830f18ba1bdc1aa877907aa312433583a08ef3198449389d70a7e2752187c0a10a72087c1ad843d00da0c94116830f05ad1dd633085d10b0227ca3b1c6611842309c61486470ebf02944fd853f125d1d4e0508539043e0d6c21e806d064a08b429a8531069a1bdc6108c5d0d9e0b5a1adc5390a620cbc0f3835a896b12d4768435b814214e410f806d064a08b429a8531005a14a429385210a3a145c3af835706a20d6c22f86f718421d4c1ea8c4107423cc4312879709751d4e29a853118ba14e461080a100da0c9411685290a4e1d4c4ed475f814201b429c8325045a14d429885290a4e27ac3768c2118ba1d4e323875318c11d763a8807111b51b363668aa08e6b01cc03a87348def198437b46a58cc21a923aac1c903551d4e33b86248def1bdc381892d0a7a24923a7c9d50ace2762173c64700c20b9c610828117651d2e3a5878717a91d2e24c8495179d1d2633080a515a614fc4a947478a3a145c25e80bb096d1cce32385e88e572e8c00b8c0a8e3b0294566861714b11c46317861c8cff19fc1988a570c2a295230fc6470c3d19fe33f8a508e0b12641fd46f78cc21bda369cab113ae160c55440a18a720282366ca1b0ba62a7a345c4330b8d099610981f4814314a429382650c461894016851d0a2e0c94345822700420b2c36684b907b60282366c0bd00421b32345c5290a4e09943128b630cef0b2c76845598cc21562132c53904c90b9e33080a50ea61a2c2a08a7a84cb1b4c1328325044e14c429a867716ee2dbc5b18b750e0a086c323827505cd19de29a80b9005a149c1ed80210cee0e82382c5350a6219845b78b6316ea086c32382d7014a27ec1a8853d13851bb633086ec8e0714fc2a089c08def27cc4958543137d1bd60598ed48da714e436946ed93d224a429f89e68dd7160c0fa46d38a6a1b4a36bc21b035d1b563548a450b062922369c325044e0cac16682650daa2ddc3698b5a8dab00b429383db00420e8404d8f27000d1b4e1608b6316ea086c32389b88d9f09d40d746cd805a001a132c53504c91b1e4da861713e91aee4ed89d90d5718541c246a5929a253c29e893c8d1719843a9895c8bab086c61443b38c8e163a16bc66107650996132868b05ad0ece1d985d50ba617444d345d58cc20ecc03085d513d5007600e817501351a6e05289fb0a7e020c497468b804200b43364677805a026c094867685af0c945bb8b750456191c16b821b0d350b5e05285290a4e19844fd853116de03fc2c8853f16e224bc16b85788d0b31ac62a87db187119fe55f8617158119e615d81f48cef00b4294832f064a095c76a82928ab32b5c4ab854314ed0cc630d8619006909961328330899b19d4553861715490cc628e8517097a0cac19282cd0662312c5e782c1099a31042ac867900b115661928227036a14dc33f8662899b0c94299852f044e133462443318a4e0d0c198851d0a2e12f41958325059a14c429c8535044e01643238c6518ba2f8c2c882c10ced133632380588663149c198834318d10cc60fa8be70a3a145c25e866106620c9429885390a6a31841138c710b2227b405289f3021617442e988d913ce26a406e817c88470b040fa434385de15e2132c21306560c941668527068609942bb85790746108c3554343843614e460d42658a3a145c25e832b064a0b3426682650ab2086c29c8343178a19de24d8a588ceb290c5248615148d1566160821b0a722f12266c32b03ee083413281f30cc20b0410d814517b62f145ef85330a6e18bc3f1868515ad099610d85391851028600387c1013501f602e8a3f0c2a28ea03dc3a7179500b601685290a4e189415d869900f500b603d806d064a08ac03e85270a3a00b401d804316861a2c10f80a10af20f2c6228f2504020ed2050cf5d00f5016601a89f10c3226e2016c07b00da0994293857900b200b429c803d064a08ac1c5839506560b3419880ad0a3a05541d780a1040600142948257061f09d477f402d8a3a0cac198803d02aa01b40568325059a08ac016838f043e0b7c18783b50e9621e44d886cf00962d42016c51d06560cc40aa806d015a0c94016822b075e087c1da849113aa27643a584cd10f112462c0874f00e223621dac96b0b02259202cc52704ca15e41958325059a01ec036822b00fa2f3c3458c4b008a311410f867505823b7402c89ae84cb01ec036852706560994345803d07160ed2132c49106560c94166833100f601b4016822b0a3a156401e81550d4a))) (q (q (ReplayFast.packedGroup 6 0x66c3af8569070a162424b85d10a8a1ed472b475f804e14e421e836306ce0d941e78447004e14e40f881f3070a084c10f82bb0912125c0e1875f0392110a3d9ce91180a301c0eb402b8a66009c1b9802b06c210f43fa46dd8706209c0f9419b803a07f40f881f3057620941d686dd074e1f1c3d9843d088e066a3e3c1fd0dba07cc15d87b303fa07c44128213087a14e4013836303860d9c0e48443002e1f1a36ec1fd03e220941d186dd0ffa10f401546dd83fa07c40f982bb042614e401381c303921b7421e87b3900e0fea36ec36306ce1ecc221c5910a9109e6732841d1b79085e097818f02a214920e7c41d07ed066e299802706ca0f3c1c28497001a32e463f82a3198d00ae013881c803b00ac00e821b105100ae00e802b033611a41d38bf117ea086c21f8443039e335a0cdc19b003b00ac309821717d22fb473683a710320f4c1e8801d07063874245844707ee105420c86dd0dc63e64385880d0b2216042ef85d904f21812406c5710ada07fc3204217805607f40f88825074e2032015c02b0336085a414c38303ea209e24481d18576189a0e7c1ab039e07c40ff81d0842f085c10d81f5057611a4410c383100f122431346298a620dcc1b046278c5214ac313475f9cae388c0598d8e88d3086c0f885691036163210bc613042d09de2eb858a842f111c21e821b03e207d40fc81ff04ee14c41b9881d06ba1adc1e7821684ef110c21f84690cbe16442c9856917fe09dc1c144698b16175c0d7419b83fa3c0a03bc37306c20f3c3af83808057066c2348021004a361c70e8cd507aa087c015807688d307f4010800d1eb632420cdc80710420cd40cd8e730a6220a20cdc48f17da2fa42c8865308d20db40eb81f903fe0e041c183d10916066a247c48f07a60e12234c5fb0a8a11a41fb482197da2fa419a843d087e111c2218e1d103a39cc0eb801c903b14c440e41d78b220db432981f903fe075a00ec38107060f3c1ea8489092e361c00e8e4e83af0eac0eb4653843a194c2c5436d8b2207cc0f8856f0ae20bcc10a84d305aa075e1d2819b824e1b7c2fe819b0a8a151c0eb836c900f201c2938821104d201e403882690530dcc3fa8360904f07f40f887ff104b0e042c28570900f2084294880703fa20940f9480783fa201a412c53103fa110c21f861307460eac1d2800d1e7633b458085910db60d142b786b506ce0b5432088238bea1512410c447087a07f41b283cf070a07cc0f88489092e0aec10f8821104602cc0068cb6904700346624821801a324235bc021004a360213bc48b04ee06ba10cc21905f70a040d742c3801e328210bc385092e085a13ec6970639085e03c81af070a0bec140848f058605bc34b86b683a30eac1d28277035e06b410b81d1024d09de13e8277024d207e0068c92903b0dcc1b1481b86fa0fea40cc3a707011fd61e787f4902f0d1c1a2847509be149240ac00f19a91fd61c083a30fea0d02409ccd5001e39b2406c00d19cd202e1b38413068d202615d827504ad201e40384890705201e0f982bb0c55201624b838307f2200e1d1880188260d223ffc3a30ffb1fd41a447f983ee1fe40e4819e8ff709d40e481c48ff30e8c2b4834506ce15222ddc3a306920d1420983670b7516fe2fa85be8fef002c6e341b784da09bc69d81b68feb104c1fb47f1858a09523f7c3a70fdb125c1c1426f84de077c0d043c387860d223f5cc83001634e23f4c5dd04ea07140e4854b0a8e0d9c2b486b906c11f9620c841d1b9d1f8e73d841b1bb11f5613a81c68f9b1b9c3e5c385087a0f3c1b247c98162024a3e3c3a71be51f0e10981c68f770d9c1e783608f73167c31547b78dea38b23dac7b11c451ece00b800d19551ec614581768f37072410981c2803b00740598679842619e23c7c26d0f1d1e5e0fb81a28f2308041d685728b7717d42dd85650a891e3e2d682cb0172095237ac03f0de91e361b3875f87460d12387c5ad016a095a37cc4891e351b9e24b83fa854700943ea4237846e0a8a248c587092102760c4809c8ccb061c33244e7830e3d020a4c18702910b1e16384e68dcb010c3af440388da100a119c65b04651b8632e870e829b061c0a646c58cc23e1a302c65d0c09052e0c3814a8cab196432a46038cba180a31fc65b0c7d02ae0c580aa814f062c053459b8cbe166a07bc18901ed03ce0c480f281e3062407840f5831203d2320c65b0c81191632d86448c7b196c31e46438cb6190a346c6c50d191b2e37286ca8d2f1b9434b46b38df21aca288c6e70a211b7e37085108dbb1b7c28846db8dba1442360c6db0a210c76360831c8d7f1afc18e416d830a05b20b7c18502dd05c60c281708153062c0544173830a05ca3c5c6611f0905a60c581688f0b197c3c240d3804a034a364c02d0d911e1e3548f2a8163064c05840ad832602b20aac18f02a906060c6818082fb06340be41018322040207dc19101f51dd62ae8f008c231984308460f8cc2183a306c6610c191b0e05b8ecc82f706340bd417f831a05fa057c193015d137626e878e8d7b076c18e86bd0d3b1be434e4127863a144409386c28edb125c1c24175863a1b14361413380420d92059c0b302ea04ca00ec03f0039044e08986a905ad1b360308a210c2a287233ac4890709044e08986610d99133633a833109991b3e36780a48ed718bc62d46cf948a) (ReplayFast.packedGroup 6 0x6de4a2801d03b206dc0fb8201033e07e60e4878f0cd907661c080b90f3506de24781f11e7620941d3837d18223a541fd843f03ad04365d98bb1066501de03b801d06da06dc0fb81f903fe068c0cf81c9017207644a785910ff2151c41486530ada0e041c1865d0bfa17ec0f584c907a60f440938185030e04345e847b3843606aa0ecc805117e07642218367068e104c44a41d9816a09b470c8dc30f6639aa0dbc36d003a06543098f3b03e607c415d821b043a085441283a3075a0eac1a4834506ce02e445f81b70b22110c2dd85450ade17f416a86410e0e1c3434e817503b2002c5c941b79ad23a6c6268c4f036e051c12f8626917f0e8c1a283670692104c40283f707f2111c1be894d016a38621b6c945003a001c1b681f70402068c0cf81c90f1e22fc01c8947100a35a42c8854704da17d46b54947928e09b42c885470bea353a45fc8bf100a36742c8854704da17d46d048bf9b0609b42c885470bea36123c7c103007600fc4a385910a8e1e3c2fa8d2886db0074003894503e220941d6836d12b200e44ae88051ad216ec2d688bf04da35aa4aec9470b5a22fc2dd826d1a9d25660f88825128a00744ac8d9d0b7616b445f826d1b4125661d1834506ce0d242098945100a0fdc1fc8d8306fa25321b6c1f1043600ec1b649578c821ad46e04953888e0fda4a7ce05001634324a6c5910a8a17442c4494b9b62002c65e49479a4e00fc6a6436d83e220941d68f3b128a0cd401f8d251a4e34845918539091e0db421f87b4928b0f5410f8943805607c21ffc629103a0dcc27e8347068a0ffc21483cb12833b4c1ef493f817a103a49ec1f7034609641d1856b12770d2420985c08f2f1e5c0f949359ab600e46c8470f835e09d4140870f1c5524ce0058de292632d1c5a28332925b2f545e98332925317d42a549278eaa242a492c1f103ee22e248ec755003a242e177819e8fe316b413487f0921309640d04907807e19b2469c53311a5240e72d80191b7523960078cea81b713fc06d845e80ef14c403b48d383c2070a45fc1a304aa07dc2f848b983460abc0f3489587020fdc1e7843d06bd204e13682528f9b125c3e6480d887a0d923d9c447039d1e6e1d683a71ab63b4c6c846b786ce10f41b1401d803a20343d981f100560f543cd82fb0d6d1ece10d821f0f37009c0108d8680570e042b4858c803b00ac3d9801d101a07d415d882103e208041d38569017a16341ea88be805700ac29c8213038e09d444a87b3101a0e9c3cd47c7874e1644221854706ce11bc1b081d7079e19442c447b3902620a440981f1066a00ac29c801d101a0e8c2b4858d079e0f4c314836106ca0d9c21e87f50a8a1f1c2fd87fd0f65204e01585390426071c13a8813112b0e04445c3cf0b0e221e1b28875887a177a409c5cf003a00ac29c82130386071c05e81c9043e0cd42d5880d075a204c29d85910886151c1b3846f0bea0d841e783850b121224328840f08561eca409c5ab10260dcc40e862911160ff429c85ab081e0b0c213842b069622dc2a888139b1e3b4c6ac402b901a00ac43a83830912204c0e8c1d103e9204e10d881290eb00ac00e880d074e39b405e821b03e215a42c683d5074e0eb445f402b90ea20a443a81f10402007440683a30ad216342c583cf07a60f541be86590056225405e8629101a3b4c6ac880d1da62cd419a81d70bf6221c2a3489584522d745af834506e220bc4f6402b90ea07c42b4858d07aa00744068d87017a00aa43ac01d0b56203410d821f1b0e2fbc5f580bd00560e0c244840f0852109c45c402b875a3b4c6a8401d901a007444a880d003a21d4738853917f62ff419a802b00ee3a242c888290b1a0f3c1e9836103ae0d9c2fd854480570cd4406801d10ea39c429c8bfb17fa084c0e181c7039209d4469843d0bba177c2c38651070201dc0158e8891a720741b18e89119f0d9c2214875901a007410d81f10402355c0fa82bb10ea363476988c799b6002c7a1487580da3bfc43a82750e1d20360fe81f10436087c406802711870084416cc91001635c2406c80d017a07f40f8821b108214e43da86f9887a1be41b2480d83fa07c441283a7003a086c4068e93042614e43da81c3087a0724006836306ce20b42218eb0901b07f40f8821b0426007440685390f6a070c21e81c9001a20741b183670886343245fcd531da6362245ec8bd001e002c6e748bd99ae006465048bb8b56103c206844b105d22e6417852508a60b0a45bc2ad0c19229605e8254912b225473c48a38036005c6f8489f84ea176a44ac00f19b5222e207834109123bda443c1d318f521fe085807890eb363410c8e2090db10ac1a346f98df20b0a434c4290691219666a800b1b9921060068017194520de15b860c906b0e8c1a4483386ce0d12418c017191920be25084a90a4920b61b98cf890570dcc1a2480d801a33aa3fec42b06910b0e2d584108337003c647401d803a00640cd82c28fd30d9c1b0401d803a066c3cdcdcf0016335a3afc0270a720e9c3da848f0fd200ae2fd81d6803b0074015875f003a009c29c819b07020f3c1b083670fea1644414879b0a911fd66ea800b19b91d7e3af87fe8f8f009c29c85f50fd11ed60f881f304260aec0e382750bbe161c40383848ebf00740138539087a0d941e78381003a009c29c843d06c60d9c1b283cf088e)) (q (ReplayFast.packedGroup 6 0xb6602f802d0a5a156c16c8c710bea1d7c1c085db074615fc0fb81f10b0620cc2a242d9843a2ba414786a90ebe0f4c0fa86010bfe0afc16c861707cf16044fa42d98cae029401a85990b2e18c43198126851f0e041c283a306623be42bf421d8bea191c2ed41f9805a195c5728c4118ba318432380a5006a18c431985db0bbe17e42fb843d03f20f3c1ea836500422dba0fcc381070a0ecc1f38493043a0854093405f8a5615dc1d1828f0d52017c1dc8381012b2c340058b9080bf00b416c83ff004e14ac2bc85770a3a017c1e4805b0496001a02fc2d9004e0a3c02f852b0aee148428e85170782025410f81f885b30a3c02f87a905b214ac2bb86610a3a145c1dc81430b5216b42d784b70d46309c6108c1b1852307c2fa8647092a2b4a351c21b051d0b662d1828f0d52017c2958577074630dc1dc8381188d0a3e2958577005a198416c802707fe1d4c1e28733006a27ec08d86a30a5615dc3a983c5051d1d4e02f87530b5230e432385ad18751e665fb800d16111d4e01682d907fe017c330803513f61a8c2d18c368d4716d411f89a485b3017c29585770cc2148428e8733006a27ec2d686a300fe16743a9851d0a2e0ee40a184b713e20b6434dc1430cc21a6a351c6610e6627ec052805f065e1a8c61c814310423172351c5ad0e66017c29585770f320ee40a186a2904314fc0f3892e8d47147428b85a30b5e12dc4f888210d46314a410c66113f600d42da85f5134a318412180588f3319844fd80350a4214742d185af0ea730dc21887528e6716b402f852b0aee0e8c2d485a30e6630ec6388c6d0772050c6258c610bea1d7c1c047338b5216bc16f805f0a5615dc28e85170c8e30e41dc8c49096e125476d434f93660c5e30b89ee80bf16bc02f80270042168c19a852b0aee00b433085210a3a145c21885ad062e1f544ef89e113c61ccc4f283df070e0d3c4ee8551137a185429e8c60862f168c3cc831718a51e6620c841f172919ae33589b08e6727944ef858113a1025602083db0129045e19781168cdb27844f185b513410b7e62a864718ad017e02f82df07b614ac2bb838b070e16b42d483c10af207dc336851d06560c940aa82cd03e2087c192851702fe2ddc5ba873316b5101e10f8b7285bf147419a85210b4616bc21885ad0a5615dc02f83c106560c94203804300820e3c0aa82cd05be133462b8c6d16ee106410f89d085bf1aa416f44078b5e145c29085a9005a0d94272845e80bf0cd429585790aee00b4290851d0a2e0f2402f805b000e101c2d487c1016a024422f879890370cd400d88bc880f001c0168517064a108420380b702fa0d9404883de8ff331843238c5c8fd3009c0f147d5843e086c5b147c7878a08242bf439187222dda3dbcbf9001a2c3237dc3a30afd025637d809482571e1c19583250b061854367812b15451ed64ec89db06560c9430b86151362274c095c2cd0e8e04ac003479b8c2e07d23c7c55b06851d7e354866113e616044fd470f8a3a0f242bb46538b02272a1dac5fd076a25ba2fec6a9131a160c4c740a181421bda230c4610d5226fc2c089c28bf7007c04145bb97de30042c4c21b0ded161e2ae839c8b0b0ab4307448f89b212f2245c041000d10fe176820e882b2404082889c87ff009c0e3430d861a05fa15ac2b502010f4623e847506b909de2168371068d07fe2c8857083f32d945b38524836f06dc015801d128a07e40f88201124e07fa0fcc945043607e4412820103ff24d478f41f9817a1e6a0dbc02b0ac60dec1ff81f9003a00ac2d581f103ea07dc15d819f039206dc77381a8836f07e44a183d5003a00ac2d581b7105107e61bd8563003a00ac1ff821f043616ac0db882503ee22e40cf41b787460eb43fe81b703f207cc49e87f91d4107e61d1834908261ff415d80bd114a3b4c12c8d5f0b7e35820dbcd950b76364a015c01d036e00ac03bc1e111a6084c485402b803a00ac03b88e503a3086c4934077805601dc749821b03ea0aec387402b80560e9c1c1848903a200ac1d383830916206424781b70436087410a88250b0a07fc2b6865b0b0e0f441e7853111160d9421e83f70bb2003c20a829b1602049a015c1f903e200ac1e781b70a620d9421e81f1005607d415d843e83f301dc10d81d799ce002c6ef41b784ee06dc1d3882903f220620dbc27700ee06dc7588c2f185a16442c4858d10520f3c1e981d70bf614e43f485448b1330b46178469842614e40e381c304ea072444587c7070109de03b81b704ee0e9c234882884ef3ac46178c2d1d26164410d858b105219440eb85fb04ed11a610d88e484ef151c0e98cf883f314e444582130fa906de03b81b703f209dc29c846900560f3c1b2843d0dce20a41d38e63178e2f243af44698a72084c0e181c7039209d444583810ad20e9c1c28589092e19647318bc70f8d09de0f88825074e14e43da843d06ca0d8c1e78367070a253424b8e6283f306dc03b853904ee07e40fa802b05760f3c1b2843d087f206c41041f984ee080429c8945003a084c0fc81c286db111c1fd42778a7225140f887b50426209421e844703860e9c1b181c906ce110c3db8d96836f01dc0db836d043607c40fb801d033e07240d48829043607c42b4827708d10db6481848f092e1b9c1c1843f074e304460a81d71d2907662c88822836f01dc0db821b1239) (ReplayFast.packedGroup 6 0x111c3b1454587e60c3c0bc8059064a089c115801f068614741f88517096e084c0168521050207d40f88497057607dc5f38597016630ec22f866d06c50c3e1f9859918ae151463687db061d15161f9859918e205e402c82130bea07c42a5854503ee07242bf83a3070217fc2c0889e8b330164109878e82f30d0c2cc83f318960d0c615855b0baa05e42fb459986860fcc625855b0aee0f145a18009161913360e4890887e716641f984cd0576099402c44cd86861a6c2668c490bea191c2ed469b8686016410984cd188e0bbc336c57f067e1dfa2edc69b0a3a0d0c30985170cda12dc2ed85af1dcd1a6e1a184cd18910fce1f985988cc71a6c33143f38a420fca351cf2100b1198e33183310e911a6e330869b066218545318a670a7e24e234dc71d0cfe14fc4a88617126d19fe3308ad10c2e296a336c66115a60cc453446018a42145c05e80b508bd0b46195832505a117fe01683250456089c00f81c48bef006c5fc45d586861c3a2ccc3430baa0d0c2cc84cd188d16662fb87db0b3117de016805901f20d8c30983430a42147428b832b064a12dc22f85ff0bb217dc16645ff86860164192874b0bef1bd411545d9947229d430b8a728bab19842668c490bea191c53d45998686016410984cd1856311c17785978afe1dfc1d184130679133602c821303e207d40fb83311dee15fa249c0590fc23c821a1c55d00b2084c1a1449182b601e2231c37906c1101e1e783db080e0eca02fc7e1183d016602c855d00bd118620c83f6879319843364317817a1042086c3d50ef1017e02f802d0a59016602c810d00be00b4296855b061f30ec0078b2085030e141c186a900c104ae0fa811b8d520e12030c06103e10166309851d0a2e0c9402c864702360084012802707be1ef40c087d50256160424889f516ea185403f84b713d904ae309851d0a2e1aec4ec807f0c2a12dc4e9411b823601643098517120e0f7c14086a902550a0602c85170236241c1ef82810f7a191c309851d061e16044fa861513da12dc094807f09222dd2187c5170236241c1ef86130f690a0632386130a3a145c14086c70b02133435d82f980fe12da140c6a90b061b3a08dc0590c260cac19282cd05f2028c198861514c6160c4db40a38e3a160c18b89b280c307dc37d40598c26017c195832500b20b34051806102270084067406180fe184c192832b059a02e4016851707be034c0c0811304760ffc03087bd02362d8c5ba828116ad044e28b8325030200b4197825304ea0a4c0138365087a044c14ac0af0237046c3ae89da82371aa418741138bbe2dd2051c613064a0cac02c82cd00be00b433085210a2e0cbc089823b01460084012802707be06047a980af05261f542f589db11b61f9c3a8835300e211840198af28147147428b84b70172028c05c8035021a158c01685210a3a145c1ef857906ca0a5422f828d0faa1f444f889a513b60f2408d85b500ba0df462342958af200d405286570516036406e87d50fce236c4f889a513b6062423984f309921b841f0828f8d6a1b6a089c51d0c26145c25b83250656016416680b9014a043402f802d0cc214841ff85ed04a6044c22f80250dea0f7c3ea849313e2276c3e883c90b32017414a892f06fa3bd2089c05f0c260c941958059059a02e4330802d0bda0ffc231851d0c26145c25b83df0faa044c4f88c49092a315202cc05f005a198402c85ed04ae3b9405c80b50ba9016601685210a2e165c14780270516016422f836507be241c2eac51d0c26145c25b852108be19fc3a58a5f05822f8c5ea844717550166147802d004e070c086805f0a2e02f445285990baa0be402c86a9128213322eac10d005a009c0e184210b3314741e48f7d0afd0a3e2cb8613005a147428b832f064a0a4c012828f0436016425e84b701a6033c1ef428f805a306c1478c1b0c26147428b84b7183e016424a87d514be02cc1608bc48b2f184c28e851700fe0a3425b80590d52086c2cc43178b060c5a147c0d3079e0a3a16ccb2100162e9a0fcc7ff0701043602f802d0a5a156c0a186610a3a145c197832b064a0b641ff85ed03f2310462e8c6118421eac32380610502043477184b7189e12544f841f9805a0b641ff866100be17b4296855b03f231246388c2704361a6c14785810f3627d20fcc02d05b20ffc02f852d0ab6050c19781f90b2e1a6c3238c6d1852051460781e5039a25542e989228b2f0b64016805f07fe14b42ad86a9043617520fcc661005a017c2f683ff0a5a156c2fa875f03f2124c01085f70af200b41ff8143065e165c16b834b0dee24940f24597805a165c0d385d90bf31adc2a545f78ab617566148599851e306a2cbc6470ba915e63af86610da5124e3af86610a2e0f7c3ea89d685b3017c016852d0ab6198416c807f0bd60a3421e827509261b5c60d449389261b5c614449387a61b5c60f43d3892a0fea16cc27500be00b4296855b0286198428e851703f20b6462d8c4118ba31842e487db0c8e08ec25b828f0d52016216cc27503f2017c016852d0ab60b646368145181e005c5d342d980be00b4296855b04ea07e416c83350cc2147428b83d318d61a142e487db092a0a3c11d84b70e3a1aa42c0805887a7191c016828f079e1aa434d85df004e203216ccc47028a1eda0fcc05f005a14b42ad814303f20b64624821d1895))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1640168c450106009c1b083cf01b2084c0c5c1f5104e0e120c3c1f5104e0fea06cc059188a020c0138367005a0d841e78363038e09d421e80590cc21f842d68c650cea189c11d85c90ec6318a041c06106ce016429d8661064a089c0a780d90e06020c4aa40d980b219841928227029e27ca030c1e5031614f405280d909d601ec29d8657065e01845758c2903ce2c8423184c9030d018624486270356018403f82cb1da22f1424b8c1e80c30b2c7688c27028a17d403041ab8cee306a0c3c46f0a860dac37181ab035a1c4c17f818683cb14f40c5853b065e07942a1832b00b208344908367064a089c49585bb03fa053a0c5c53d014a0364275846f0a860d9c29d8059005a195c28b832f0656009c1b0828303d2083423181c3124213243e781210e7a011c0c583ed0462144411180a700da0f7a141c28304260d9c016802706c20f3c03d8059057231a44a18c4a85730364244862705760994141c367005a009c1b0851707be009c01681c706ce0d841e7836301b2122403d82830c4e1f8414fc0590656180411d8007034600e41074283804e0164016865718d2312c57585610a5a250c2f3846918e109ee2e78654830f174c32a41298b4a117a090c2b903fa080459c40f98a3a0cac01c803f02a9023628b808d07bd028629d802d02420d8407c80a081b3016406c8c450a8614f41b3853b00b200b41c283cf02420d8401080f916e2087c495411598c617d463240d98a7a0d9c29d80d90ab215b408a8385079e0486016832f025104561b383a3022903661b38121074615ac1a280d90237046c0f8416f98960e9c61d412187060482094cf6306c1048603d8c4b0a7a0d9c02c851d02420f1c1a384130252311c3ed83f9187904a6209802d0cc217d42da8c490b4a17b42f5843d02520fd461e412987fa061c313412186ce04561a280d998560da4586407b86ce0164330851d0a2e184c1a180a505f2036430b86150c6a18dc317807b022a04841e38a8d096e04a41c187d7188d04a628e8059078e145c54684b7014a00b4330840102f217ac54485d107063122090c3470252048420983350fb605bc21e83f5070630f20b7c0a5005a198455e85d109aa0fe434241298c26147428b84b70fb604861c18c46822b029402c86610a3a145c5658a61152612f4090812907960f1c08188b31232011c1a3830109ea052c0bc868304f62b0c3ce883d019605ba03dc2f901b218bc1a183670cc20e8c2b5807b132e0d1402c832b041a05142ea407b81b20d0c05286150c26147428b832b064a01ec08184bd059a1c7203dc36706860e8c06c8345014a01ec2788115014a1aac615411585f20d9c1a183a301b20d14052807b0c921d9431786610a4214741d38c4700fe1674345407b85f20d9c1d180d9068a01ec14f846f07ca18d432b86db022a3cfc141429f95c20e9c571407b80f62f3a141c61306ce0d0c17c80a501b2185431a8637050618bc14f8369074e2c3214fc51d0a2e12dc052802d0cc230ac61b83ad0b42171c0a581790bd622a42e8876485070e8c455834502960ec41d68c2a822b0be406c863508de195c1f286c10f3a1b8c1d1862f0686029430a861306ce148428e851705060a7c25b871d068a04543b289110c9617440b78abd018e117a14fc0d905f20e8c1a180a50c2a0d9c197832501760a7c08e811502422444180816f068a031c3b285d314523834149429f87460be406c862f0686029430a86170c260d9c330871d068a1d942e88a53080a05e42e38a4d066e30da141c6fd0c260164016851d0a2e173c301829b053e0a0c1f984b685071c7451481878476282206cc2f9068602943098367005a198432b851d0a2e2b5c2378445096e2b3419884eb0e96298c081856d0ade0e8c1f284c7068a03640c388b5022a246c14182dd8b5217aa0c3c18705ba01443d742838cae145c0c283010d821e740b8816f00da031c1ef82830f0e03e477040d98a3a184c28b84b7159a131c3a58103014a13ac3308ad70cae14843b2864b0ba617445188ac508be031c06c80dd107e246c0c4816f04ff09fc28844458cc20d0c56b836705f200b422285990a5a16842b683a3068a1d942fa85d5988e0e9c61b45998c2601642b042f98686184c02c802d188a166417c8acd092a314435283f318c90be633083430b322b5c052861300b2147428b84b705f231942fa85d118c62b142d081790b8d0be628e851705f1166602c8c45068602942a2c6150c2e04aa1a1c34306ce14f42c880590c26158402c802d0a820e1424a852d0b5e3142059c02d016615e22a0c02d079e02cc3af44458c26016401683f38b4e11121a1c0590b223112030cc251da231b202cc05901f20fcc1a1851707be0234030800689272c4c0058b9888c70d9c33085590a8214f44ad40618d460164016806106ce03e41b187e10c010fce030836700b200b4059c0f906c10186030814301662c4c03083f3078a00245a443f380b2084c177857e80c30164016852107e603e403083cf08c5018605983f30686018462043f38d461bbc3cc86a30dde006c187c00f15fd0a060d882268167124c05941798a3a145c1fe84b681671664059406180b2084c030838081670c3c1f98c710a3a0d0c1f88517096e05e402c8213064a151463685f504560a040fa854b092e0aec0e48be70bfe02cc13a8bbd0b2f) (ReplayFast.packedGroup 6 0x31a40478c51005a0b5c1c283cf06ca018606c8c6300c20982050c4b30596189a047c09500b201f463480a11806023c0c386a903f21122047c05900fa31a416b8095005a10f41b283cf011e053c0c5408f812a01f402c8c69011e319416b802d0145028602c808f18ca01f463482d7012a00b40a28c6301420184051c43d088e0d945da83cf05161f0c0c540a180b2023c03e8c69065e0c946118ed102ee0b2c149862705461224050406180b2023c63282d7005a1bbc62c80610bea152c3fd85dc811f016403f8c5100fa31a42d2802d0cc217ac21e87e1029e061a03ec05900fa050c0d3851d00b201f40a183c70c26025428b832500ba191c187808f0eca0ea403f84b702f21254113811b0145023e187851d00b201f40a183c700ba191c3098517011e0ebc25e84b700fe044461c408f861e147402c807d02860f1c02e864f0c9a00b43308551012a195c192848d0936185454a8a990b06164c2c089cd150608b4047834b00da2404545818502e2119413f43af80ba0c945468583044e2722187c51d00b201f40a183c700ba191c37783af061e2fda02ec36b00b90ebe03e86ef0a3a01640a183c70c26145c19583af041a0dfc25b807f1e290dfe1bf8983132615944c843af80fa050c04a8495075e01fc78343af80fa050c78a437f83ee3b242614115822a0dfa050c09500b214741e58383075220041fc407d89260254050849509120cc424d80610c260b5c0f9807d0236198c0e4844300b2150203ec4930142016428e83cb00fa02c4195820f065e04840cf81e707ea055c1d743f5865601641078121034602541be851d07960cc4244861305ae00b4330861508020b4411d83f5000e071c0468aae880301643ac8a63009e07945a543f58656016410781210346184c16b802d05a208ec00387e1038e166404685d30d9901f61958059041e0cc42448661065e017403e8615088a2a644c481e903ce068c3f0823b0b32174c50b417980b231441d38c3082370b5c19583250a85028604a861305ae147428b80a1097a12dc202811b08420ea208dc0a10c260b5c0168095080a0e141e7836502f220d2088c07f05ae00542108b4e814302541c1809500b204440508c51012a0b5c0168385022b0f3c78683648143100408d82bb0141044624982d70c26025408883a900c215143ee85d88223016428e832b080a0e8c088820f01620fd415d840102ae04541d743f5880a0e8c08880b106560164107851d0e3a055c1d7853f0229044620283a307ea124c30982d70a3a0cac1a485450cc6108414b81110a9a148428e80bd0fa51516195832508420b32202c38301290fd604a82d700b200b41d1840506d631441a4841307e910161d181151002101208ac493012a016419785450576198c33f81e903ce05143f081148a8b151430e4405812a0b5c197832b064a0eb4202893108020cbc195832505820fac4964405812a0b5c01683f58f960fd2200c1f30ad6187216bc02700421f5417782d685bb27641c0856513a90b5e01380210b120cbc1928225080210f4202802505ba0a4c1f387d505ad0f9e02c83e6880b100421e8021064a08942c4800100b21474197819f004a0b7405781e70526050c1e380670faa0b5c2cc44018b7600842c48325044a101420087d50dee0d4c37645bb80420c9411285890002025402c802d0cc21474197819f015e079c2a8814306a60f1c03383a90406086c4e34401805a1984197840103c6154a2ccc05918ca08045a74589804213c22b7c0ed17310b76016866105b9156605289f50c2a27b22a3ca5d020a22ba2a1c2cd05a21f422a0cbdb08423142263c4c7152514fe2b486b08a7b041c46543a9865e0cac19283a9075a1abc1d383a980b230d41d48b4a8a170a2c07044f18a2e0c941ef822b076906ce0d9822689ab16041c044c78cc22a642b3898688df01640fe8c6288d301640168213043e053c2858b7088c7009c0e24449803630d2222c661152a252429f8a98880b0cbc3f4440180b21a1c62c43f38f02001a1f3cc6503fa302a1f2c03507ce27621d8cc5d0b2215ba1b5c0a50aca00d21b4c0a5006a16443b5434382b6043a19bc1030a3a145c19583250c26126416084bb059a297c375871c85f3010c258839e819b23b447080cd0f290ae630a88f6850700f400342318daa19aa10ac03d07760e720f2c5690ace28fa0dbc059005a145c195832507be08ac5b885790b22029455589d50d5608543ea808915020e941d583ad0ad60ed410680af0ed2029c013867103861ad40cc8a050b6a0b6c32041ad80b20cac10781ab8892087c3a741a7986a00645cd416f965a002c57740a18ad21c7203dc8290ad607c2030c36700f601840b78c4b0d7202820b7c05918d20e8c1a2816e8167009c1b14083805a19843ef40618356020c0d3806106ce00b428b80b307be00841b1843d0b2215043f98547042607240e181b7183e1b9c0d641b78392084c2c441ad978a0e041d683eb167906ae28b836700c202cc1ef80210a82020c2c8802d0fe6151c109821b0392070c60d41a7810601841b381ab005a145c2c8854101660f7c01083630fe6151c21e8213039217740e181a7183620640db41ab81061644041802d00fe01841b385170a8e07242a080b30fe60f7c109821b0042070c61340d98b5619842e385c907fa08ec313408386ce)) (q (ReplayFast.packedGroup 6 0x1fc06580610aca2b0c19580590ad6265c1078095074e0e8c16b8521065e3d4c042807d16120d1408c8121069600e403d407d8312198402d807f019601842b28ac3012a0eac1d683a506d601f416b865701da03bc08b891909ea043428885cf0d1a18040a68007024203e44594117818e021c330805b019601842b2832b00b215ac4cb820f05ae0462086c4f506021e8a043c0cb00b6031c030807d0a420cbc7a98b21021a0216330808480ff032c02d80c700c201f43308521065e01fc7a98b21174e03b4042c83d0aca210a03fc06100fe0b5c04a802b00c2032c16b802d087a0d9402d80590cc2145c19583df010a15942b4899d041e02f401c80d8810b018406582d700b60164330832b15ae15ac4cb80bd1da6083a03fc43d0196016c063806100fa1984290832f010a119c220808700fe1d940a18c5d1ea6164441e408798ae044462a408580fa10f408b82d7005a0d9403080cb06d613bc04a83ab075a0e9402d86610cae145c37186df0e26199c32a831506020bfc1ef806d014e02142b289f9010e1dda042c661123202143b9411795d62ba4088c02d0cc21b62065c111012a032c08b83808197147402c811105ae0f2c0c281211da6031c08c805b0cc2246408d808d00b6031c3308521065e2b0c0658f531079023601686610a42147428b8129011a12e422f8627048e17b2046c005011904a629085170b5604a2090c05b0a2e0c941ef822b0af1046e052866105ae031c0c280590a3a04441e5811900b6246418084f500fa02542908517065e040c2108f53107a032c561845f0b9e1954389869702e202261ea80888233145c192818102fa046c7694117818e1484197851d00b20f1c02d8f530286018433085910b022c4c2b788448223016c3308a9300c2017426a8094821b03b45d3408385ae145c4a0405b80b6036405e80b90105023e0058c9880f7025403082d70136084c03d4083818e044408c805b011e048416b8095005a148428e85170972189c123808308be04ac08b8365021a071c1e7808701120192090c07d01b20b443a3813117ce02f403e8c5701b200b4330812102de10f42f5824b037505be3738094824301f462b809505ae00b4290851708be0d941e7876c822f0b5c01680c70a2e148422f8365079e02547688bc50eda307a056c89911fa041451d408f8232016c06c8111011e1d1c1688131022d023e063805b01b2023405c832b00b2083c28e83cb00c20b5c04a802d0cc2148428b84b90c4e0dfc12385ad0bda117c0958365092e0f3c0d3408d85ae3c7a02dc08f0222046402d80ad003a00fc02ac32b00b2083c0308517064a0f7c1158055164e0804278405580c202541ea81ac803b0cac02c820f0a3a0f2c030801d0c4e122402a816f00bf017c04681e51479023620a856711fe041444d405f92ee21bc08288ca80ab018404a8139070500760228ed106560164107851d0796001404a806105ae00b419285ad0a5a18841bf81ab00be089c04687e100aa2f8c09c8b330ba60074100829f12e101561958059041e14741e5805502de06da02ac32b00b2083c28e83cb00c2025402a856b0ad20df4555405580aa23fc083889a80bf0cac02c820f00c214741e5837f012a062c090849700fe017a090c32b00b2083c030851d07960dfc1958059041e14741e582d7005a05bc0db812104060a7c0e3416f80c202541d6816e836f14f4437418b80b214741e58061012a04e40c5838083570cac02c820f00c214741e5837f05ae0254016866106ca0b0c2f583cf0256125c0d3c139070104ae04a806105ae00ac62a40ad815a045e03e8b5100b20254356851d0a2e12f45f383cb00c20cac192820f059a0dfc10080ff021625da02dc11900b503fe42588cd0212232202dc039007603fc02d810d81fe3b4416b802d0a2e0f7c1b280c7012a148428e83f10972117c31382bb0fc22f145b18497068503fe28b83df00fa0e4404a405b85ae00b401c851707be0d94192822b00761984768805b0b3e171c2e480ff021a189c0a2823b022d043628e851707fa12e207fc3250456145c1ef82d7012a00b43308553038630845b187d50219016e01c83250456145c1ef803b0222023c030809500b203fc02d8509023a047c029858305b9047e04a81b716c61bbc5b7411d812a1aa41ea858103162d6c46c887d06fa041409540ff864a08ac28b83df00c2025402c851d076a04740d383d5078e2db40a1807f01fd0476192822b0a2e0f7c04a80610e9e1e1c2b583808233147419581850232047408f8296834f1aa476e818a823b14741958627023a0a5a0c5c6a90ca5061e192822b0a2e0f7c030809516b60f540d54119830a0b5c0c38627000e14741958119052d061e16b851d06560fca0c2c07d05b102b6030807d012a016428e832b007600fc10783cb015a1ab45a88b7702f308044658741024b01c41c0412385ae016428e8ed30795046e09281230c4d04460638517064a05f40c0803f0f82036616b80068147052c0b486670d11023e03080a50b22025428e805900c201741e38143014a00d42b3836b00fa1b74630406180b201f463482d7012a00b40478c510146018405e86f88147016461180a11da1018602c807d18d2023c62885ab005a0b5c03081c70cf23b92030c07d00b231a40478c51017a028c24480610585028e04a807d00b2) (ReplayFast.packedGroup 6 0x8fc145845f176a111c7858a0680bf015401a80a505b20164195832500be318c2b3836912fe08343778227184a020e10d89b880bf198402a8a69006a01ec1f885210a3a16cc21a8a4e80ab01142d482d9008a191c02a85a318d5015602c82d90c8e319403d83f1003a0c94317833717c6010c05c805f0576020c042808713320f9c0f58055000e06cc0cf408780b231940168661065607dc10687930761021605c805918ca0b6431785210a3a1f4c044408385b2017c15e82bb00f60fc4323833717c602e402c8c650c5e193c326802d0cc20cac2c185930b2a020c2a981c9010a093c13a81a9184e1bbc0d8820d07ce25b2042c0450b62016463282d90c5e007457486570656096411f85c10b7a104c2358efd082e049c788829b041e16644b9405f808a016416c864718ca18bc19280850486298c2c1805f044e26da042c07b05b2191c00e83f1066e2f8c021805918ca18bc04280870cc20c94044858300be089c4d183c90b6e27e2044c66115ae28342db8ab4810f00b433085510b62016463283f1008a14ac16c801d0a421474218833f073e1224388408580b20b643238c65008a020c1d88a6303ee0f9c12181a280f701142d7807a810716443fc407b80f601142d482de80f700d416c8059008a01ec628862f0b46314a03dc5af008901762a3891480a7041c4494045808a014c02dc2d900b202f405c8c51066e2f6a029c059008a0074029814f043e1e9c5b8405380a6016402282d915ce195c19281f505760afc15e825704ea016c1138c230af2015403d861713b60f8411b81a880b709d402c82d9005a1f841458c650c8e016c00f888680b7016428b832516e208ac0c0829480af26dc4dc86151365014e02c804500a60514631802d079e0b6402b805b0dde1f8462c8c65043a0ecc13a8213043e11a40e385fb16e1016e02c814f0b1e1e6c16c405780b200b433080350c8e31942f687e104ea308c0a781ae80a7016402282d90656083402980350c8e31943f08f21029e015c4b64053803a00b42968059065608341c9805300af01141e7805905b2015c611814f07660d6c1f3405780b200741e787e118ca0ecc10f83db16e1014e16c81f30662185c4ca4045805a14b416c80450662014c3178615014a159c00e805d0712015c02c832b0106051402d408385b2016419583690dde016e10685fd03dd015e16c8059005a19841958325044e0ed4106814506d230942a9821b0ea9014e16c804506620074192805300ae089c03d838903da3ca202bc05305b200d432380450662122400e802d0a42145c192805b01061f8402f855914c62b1411582d108be010400f83db06c2103c02b839a8107014c16c804506621224016866101060a4402f408385b20074192855914c608ac37a83e880b7014c16c8045066212240168661064a10f42f5805f0ab208ac00f843d005a016c1b2405f85b200d432385910ff21bbc1f381ee80b70b6400e83250ab20f6c115405385b200d4323801d043e1e1c02987e107b62dd2029c01d07b61f52022c2d9003a00b433083250a5a016c02f85ed0fc209d41138045028a014c03d839300ff27bc2c18acc80f71e1c1f2405385b218bc36b8c24808b0c9402f87e1044e198401685ed05b214b402d80590656083402283b503fa2fbc10d83e50c5e185c029405f85b200b4296805b0c8e1cac16c805b0c8e0074192814518d618bc02f8acd1e460e5c1c9878707ca0186113816b0455017e00e83250b22160c2c087f90dde089c4ec839313dd016e00e805906560c94052803500ba159c1c4838d154e2654354820d13e2051411386ef06d1015e1b3841307460cfc19e8c3880ab1b1c0524053805a14b41958059041a198402283b5046208ec2e4846f1811011600e838907260dfa00ec18500b6007403d806105ae025402c851d0a2e0cbc1958325000e011401c803f041e014c1d6813900aa12e4498849706fd015616b802d0a420cbc22c80d3011604040714053805a0b5c03d8007008a00fc2d6852d0656016401c820f01f2018402d805d003a025402980d30d86022c310805f1666080402a4053803a0b5c03d8007008a16b4364832b00b200e4107806100b6017404a80550402014a02ac4d51309014e04a806105ae00ac5a7404585ae01ec003805b003a018428b832507be08ac029804500ba160c2c089c50aca0f92029c2a300a9011602d805906563b44022807f041a015c02283250a2e05fc11583df00c2017408e8053023d01fe28e802d003a145c1ef80d309720b5c1b2845d00c2016c04a837f030e125c095405b803a01ec091809500c20b5c016851707be016c1b280d308ba00ac5ba405b8112025200ec07b00b6025406c807f003a048c0448b5680ff016c0308095064a0eb41d38b2f175e00e40a1808316ae08ac5d983d50b22014a00ec05b00f6036404a8517064a007401c8b5707be08ac1ea821f13890076030805d0a2e0c9403d80d900fe05f402c86610a3a0cac1078155003a131a03fc05b00c2025402c851d0a2e0cac192803b007e0f2c597820f03021ef45ab83ad02f101ee05a807a80fb10741fc407b80b6025403082d7017a02e4046811100562ee202dc661018e016c03f808700f62b2403e80d90172023203ec05b00f61984195805900c2032c56b8569133a083c01c812080f7031c043866100b6))) (q (q (ReplayFast.packedGroup 6 0x5a409d809c821b0cc40f28191101e063c44681930eae0634477827d0a460cb40c18343065e0a8414e8937140229642f483ef09ea050c30680950a8e173c51c84d708e204320a1c191101e063c446818d11de060c2d885c51496151c268846d02850cc60f2865f14b10cbe0f2836906860cbc0c8880f031e22340c98757031a23bc13e8523065a060c194831d1b821efc04086b50d3a0cf449b8031066218442a3853b09ae08cc0ee8a59032a0fbc2b380ab12f6011c108433d83ca0da41a1832f04fa0cf21b4c18d11de063c1adc3010bd10d0e0c781e5111a063447782e10a8d0cf60c8880f031e22340c98757031a23bc2918183063a370435a833714720cc404a43378f5a02042388324866316c42a384d70c810cbe0c9875705d308e452c41e584fa064c0c68183031e0a7c174810505a61cdc0f285050a1a141c236847108e6243447c891305e217a4187832b066205d2195c523031a0a8414e88c511be171404a430f8a460cb40c687150e1a19542e7860d0b620cba178c18d031e0bdc2f441e5831a0ba4082818f05e223142f4829f0542064c0c681050e6e08d401882d30306196417b81e5063a04ec04080ab07de2442178c18d05d204140c98737053e09f40c1818f061e0bc41898299054a238c489891107de17a417985cf0bca243c27786550e260ad437142f3831a063c08285e903261cdc1f782d30a46060c45b82b5122a189c2d88c6f0c821c2c32886e285e30ba4082818d06560bcc17888d711c606c4199c323044d0cae17481050326063439b832b066308e4488432b85d204141878193031a1cdc169829f04fa148c0c181750f7e0c74386867d01020c9447c832b122602542d882b5065f190448a432b85d204140c68183061e0b4c48881750e1a0ba4169810504fa06340c78329056a245411986410b6a159c46f868101fd0c9601983ed062b03dc09d80aa861f0634186c65f12210ba60c782e9115d0796018823503ca03da174c18d031e217417a829f05aa0ba445682a508e6189c0c7818d04fa319c2f4830d031a063c42e84f50cb6064c3948183115608e41f78175024e1bfc31c860485d3063c14f827d0c4e319c1748c5f061b164445542ed8b8a229a174c27d031e064c3948b1f006600c444b854f10d50b7e0c9818d0e6208e447842dd831a063c47981071121014e0c6818f00a50b660c6818f03221e0c083879485af05a409d80f285a322b40828912856b041426b8914853f06340c781910f4204143c4427d831a063c2f4829b052e223452e82e111de13d418081930eae196452c858304720fbc02b8191101e064c3ab818d11de060c1918227045601b40b98a13036224dc01882a10152199c35f417381920a6413e8172853706340c7861b0c2e017214bc18d031e1854029c05311e90a565e68b31075a2f6210ac3bb02aa0852148c2a705250a3e0d5803484ff1f943f1426b8562098e240810084c3087c2c6425d85661714308424b885a10bc01a424787720e7a121c55b0f7108fe13685a30b9508de05d86e5096214ac208423187760e6a116c51505d108762af862282370c0c0d1811b0341085e29883730aa904b605c812c840b064c0c78064840709b40d041fb804a03820fcc193031a024e01083db012507be0c68191016e07ea0f6c6070b9107ae317857283cb19f43df41bb85c219020dbc2af054e071204cc2090345025e04b8001013106ce6b7815b1b71037605e85af01ba095c7a4830702fe11540d940dd8b5e02f418580dd02fe06ce27d8410835f12641fc41ad87760d120d5c47d08ea0d8a0d4c5f30bda113c30841a78a260f7a0c5c20700590626102802c830f01041ed839c80b30d2c02c834509be0d1a0c2c539004e03e41b2847706f105e629981c482df0f04104806682d70de41b14157890611fc1a3405980b213f41a38475006905561a4839f068a11f427c84d90069054e1b0836500b713dc02d414f89fe0c320a2c4950709050e1478640827313840ab412b83460abc0cf40f9804e03e2094c1e1033d048e0138364824314e41ff411f890a0ad202dc47700b504761db804482370aa408c40dd8616037427f818082330b940164117831a064428541118b5e103207cc53906c103b627e803481d316b412940e585da0a5a06cc4790c1d032e23a83fd08bd0296283850d0a1e185c17b8956812b0adc362408d8772161a045c5a304d60942044c0e5000603a2043c0af00c9007600e8f70810b007440b407b803a085a030c01d1175017e00e882e80b7007412e4059803a054a02ac01d04c5011600e87c4806b0074292402d8666007600e80350abe00b47894035808a168c02a803505b20164022852b003a0cac192805b05760b3412485a90086017c3178c6500c2187c1d98489079e0e82030c059005a084c0a7821f038e007c5b8405f803a0c94195805b059a010c02285a905760b642958c6b0c3e122420383a080b70b6402a8035014a016402d8c630ace0da40f8821b184a1bbc604800d1635016e16c8055006a017c1988059008a0074192862f05822f6c2d4805b00863194042806105b2015401a80590c5e01ec1f880450a56007401686610a4214744fd85b30bea0ecc4f28c59079e10c42a8833f0739021602a803505b218bc02c80450b52319403d83f1005a148428b8213029e087c5b8801f038e) (ReplayFast.packedGroup 6 0x2960c8883b031a063c0988257145a02d40648ba88147173c0c6818f02622f94191819100d6020c05182bf0c2e20e448a84f502e21a4c3598227034a0a3451582990509028e0c6818f02622f74024832311de223452e830109ea135c31981710d223cfc0a5804b009a25ec51d82270aea16a47ab40838b46020c035818d031e04c45f280a50292084c0514149829206340c7813102d205744f84169843614e45e1415d831a063c09886170c8e2f8429b81691785028e0c6818f02622f940358083014a052415e82bf02ba06d4036816d0a0613d44588acf0146012c0f841b5864608aa0aec18d031e04c45f2815d122d05b60c6818f02622b7c0c18323032205b441d8acf047205cc51681bd044d05b60c6818f02622f940aec3230c8e089c29b8be0829301242b1832d031a0644477880f14be13d41808a5904720fbc0a481710d2a199c37480a90b3600c42c1853b126e26cc0da81e682930634477832300da01bc11589b2814b020c052808300d606340c7813117ca0af40ae814882d3086c4f74149809216c40c6818f02622b7c2b18329032220ec4588ad509ae052432280bf0e16282c2e6826d0296011c025820b1329057605286170a5a06340c78131009215745e683850b022b32052c049031a063c0988a5f14b214b42ae8ed91799020e0c6818f02622f9419180a5178605740418615044e086c4db408397860c8c113808282bb06340c7813117ca186430d80a517860c8c113821b13f902960c6818f026202945f24125865a0ca4191892d092a2f342ae8f56814b168c024818d031e04c4196832906463d5c2ae8bcd092a24b405288a4821b191c2ef40ef8aba00f41e0839e80d706340c7813117ca064c086806a814b09b40ae406b831a063c098806b17c9012602480a5031a063c09881930c4e2f94077810d821a186430a875a821b1d6430d877a81df02940c6818f02622f94024806b83261d5c3b786170ee10126052818d031e04c4086804900d62f3409280ef15f504961d1839f0abe2f941028bd90326063c1948b31041e0134100835910e2185443940ef807a0104598809f16b101ae1d18193031e0dec14a806b03ee019401c81db16b101260c6818f026202945ec810d032601240fb8201166206ec0314049814a06340c78131021a2f6428f804903ca2f341e5804715f60e0c0928adf09da15cc2b884c90306063c0c883ef02d219bc333879d0dbe05b40b880ef06220bd4051878283cb06340c78131014a07945ac81f1042301040c9818d0426024400f821b1785079608681db80de07c2024c0a5031a063c098810d0652076c598820f009221ba0edc205037700e401e8b59024a2f320b2c6070aa105765df801716f9053624a838282870f541c0410d8c4e02940c6818f02622f94086813b8276186430b891682770ae4477410d831a063c09880a517ca245447a861b123d03061098193031a0f3c04b807316b10296052814d0a52149c09d818f021a03040858193031a042438f885f07de08e432f81910efa09f4291832d10c618ac2f484c905aa319c17b85910286317c239852f0c1a21820a6c13b031e0434060810b03260634084871f10be0fbc11c865f03221df413e8523065a147c052886309920b542f4862705ee319c2b2858110aa215c0a1846d08ce11c4239885910b6214c430833f0c1a17841e383890a59050e0c68191031e1df429181830d82049c7cd8299054a195442788610b9e22da052c13b031e0434060810b03260634084871f10be0fbc11c865f03221df413e81830b62218c26482d50c821c2c371846d08e6216443085c5109a17a414e80a4827704340c7818d02bd03060c9818d02761cc409e810d05b2030416e8473030606340c7813b10a2132c0ae85e909d6144415281930e620b7c014849d04460c52060c15d031a04ec086818f02860534060815f89d617a20aec18d0276196c47a414d831a04ec0c78851021a0b64291832d08da119c23888eb11da239c2f482df029a0574307825d0bca2374470805305b602fc14e82fd09cd057616f818d11e2050c0c98731064614ec2a788c100620a8405586730d3a076c0d28583044e23420a6c18d03261cc40c788510a3e011c026857d11d1050e0c681930e6204f61f788f0818304340c6818f0276214426581830dc61b6c288870b0d3e3cfc111849d11e204340c6818f0276214426581930e620b6413e8523065a147c11c813d0b62184430680530a7614bc11985650ace23a407f80c111d6050c46e829d0da20c94023857d11cd050e0c681930e620cb41948143008e02ac0188273033223020a1c3290a3e08441e68199067e1552060c18d03261cc40c78851065203042dc814d11ba011c10881950332230401882a103b904f60c6818f10a206ec47a413b8326063c08681070e46223c1f78239031a17a432c813b09da0b6413e818300a6189c2648c670b22317c09e82dd054a11cc09386e30c761bf4302413d8326063c3918b1f006600c4444854f10cd04ee0c7818d06b504360f28a5903220794407810d14b60cc40c7888d03261d5c0c688ef030602742a340f382760fbc11c8127063a04f40a080810f5a05a40ad80f2827708e409d409d847211cc15282e1013a04ee0b2816302be0c7404087ad05ad027617084d707de08e423982a5024e14440b0815d0446)) (q (ReplayFast.packedGroup 6 0x5d404082fd00d5020632c818d03060c8c0ba82ff05022342018c05d00ae00cc083818d021223cc0c8879503261cc426580490ac6063c4608031010216c412185e900a60a5c17086450e0e19f420188eb0b8a237405f8ba48103015c02e8033021206440c681070f2a064c3988031046a23cc02485630a460cb40c7860d0c2214bc09e80810156012c02680ff11d215d429680530bc617842d2813b019a02245dd4081831a064c398832d0a46184409e853b046a0204378807f8b3623c2019c05d00ae01242b18193031e01fc051803301060b64391809d01260fbc44740938326063c3918867006208d404980a8813b064c0c7872310ce00c411a82a1031a214419685230c2214ec2b181830652056c0b0888f0cbe1e1405286f10de61eb42e180f103ba065412d82731101024e0c9818f0e46219c11a832d0a46184429d80810de2166c4474083865a148c02e80a30c2214ec02b818d031e042c424885f031a06440c7805700ba042c3be81930e3e00c411a82a10092158c1f787850de21bcc04085c30156004c0ee403380ae017403f832d0a46028c308853b0092158c04a80830326063c16c8723111e00cc4444083865a148c02e80a30c2214ec02b80490ac6064c0c6818f0322042c38f877d10be214c019c23907de1e1423880330de2020436580ab002a0dba03fc18d031e0b74085886080bb015c0c9818f01062234394809300b901b60ad81630f3e03d202ec0a7031e020c4468057031a217417a81930e520324281809d0bd201b403f80a90cde01747cd827a80ff06440c78789032600a4394405d813a063c041888d00ba0b5432d818d10ba0bd40c887890092158c291832d030619c404086b5063a18fc15285b10c1a01fa036c627031a063c02b80c9013a020c02e84cf114e134c056885d03261ca402485230a32147c036815b00e22eec45083df004a07bc1dc843281930174064809d831a063c02b805d0106027444640c9831e020c44682d50cb6029c0c6885d05ea06443c480570092158c291832d0306190c380870b0e1a3e6c0ba82a5053a01fc44185e909ea195437185cf08da0bb430640a7831e020c44681930e52029c02b409d8c2e17a2041c0570106032407982f1013903ce0c680570106041418640c98326063402b8083020a1cdc049c239012502760c6805701060414169829f0306063c04e85050a0e11b42398471121a01fc47c832b0bd205d414d830e813b063402b8083020a0a7c0248563031e027414c82a511c601fc2f4805d056a0a6c119870b019213bc48785e505e6024a064c193031a015c04181050e6e060c05386e2813b064c0c680570106041439b82d3053e060c18e83370192027407982b5024d03ce02b8083020a063447c818d00ae020c082818f07ae24141a5890f09de17a204ec18301060b4c06481750e1a064c0c68057020a1cdc0248563013a140c02e813b0c8503260c9818d00ae020c0828737014f0fbc049409d8d7e049c3338141014d020e02b83690106027406481930eae0644407818d11de01242b18183031e17a432c8a59047203cc0ba85070e1a191452e4083813a03240c987570322203c0c688ef00ae01242b18183031e0c6c152829d00fe28042f484f50106171402e8a4b09ae11b4322870b0dc60fbc52c40838632020a04ec5b103261d5c174808380ba296426b865b03261d5c0c8880f031a23bc02b80490ac6148c1968183031e02741f7807f0c220da429d87850de21bcc3748081010624dc04a8a390bd211c427a86de81930b8452e40a584720fbc33440a380ae028c02485b10ac606340c785e9031a063c428830109da064c3918523065a014c14b84c90c7a1c043848f9b0dd219542e7860f0a761e1444740a3809216c402b85630a460cb40c9818d031e0424085871f0bd2186c27582f710c60b5431f87010e123e6c37486550b9e183c29d878510bd024e0c6818f11560414488408380620a84055813f02e901fe02b807f14b5017602b818d031e017203fc18d031e0b42035c057031a063c50988e1020e221202bc0570b5a01242ad862a80af024c0c6818f02622f94035808300fe028c06480570c360292064c32d032606341948323043e086c5ac8bc30422007c5e68091092a001449680c18b4e115c20840a3831a063c0988be10c8e028c052c0570c3227f2051c18d031e04c45f08647065a064c1948323043e086c5ac8bc30422007c0b48bcd038e024424a8275000a24b42d78875082101fe0c6818f026201fc5f0864713e2030410f838516b208445e6407f831a063c0988bdd031a063c09885a900fe27c448b821b014a0a345e1407f80fe087c1a7407f831a063c098864d0c9e2b7c0c1819100fe015c477880f14ba08bc10d863302e62f0c1468a1280ff185c03f4093831a063c0988be5064601ac04182650126186c115864700da028c5f04093857a0afc0c6818f02622f74291832d032203245f0860d01261864318813b10762b4c239821315be060c191822b076601b427983e30f49024e0c6818f02622f84024832d03260ca4191819115aa211c56e85f5054a04942d7892d092a2f3411580410125049619182270322211c56f8183034a049477281b112be00c411a86bc819301240c6818f026216a40648ad506660a347728124819316a40c683230c3204ec052828d044d) (ReplayFast.packedGroup 6 0x3c3c1fb8489088e03bc69f423f847e074408a8dda847f34c46e682b91bd1054e6f381d11bad043e6f081d11ba103d61568019017236ec08a8dc8809306cc11f801904c202e413f852d0b52168c12685ad0092054c08783cf01ea087c24840f59afe03d44a94049866a042c024829684ff098405c8335002a006c007827f0aba156c0248d351ba20264120826d02160a5a130c095003202e46e28dbf0aba14b42d18260847f000c3e680b9036608fc29685a300320986130829a847f006405c80951b8a156c11f8dca852f37fc7018419057d098614b8dc680d303bc1e0820900d202620fcc55d054106ce15e8261053a02d415a85270a720acc0fc841b0366086c763842305760b4414f41f9866a0fe424480ef03f10a7615e8261056a006405a829d0aba0a140a9829f1ada0b4e160869885a314a431242b984da0262130c019057a098424b82d10a4e14e40d983831e060e8c15c42d180061f3413042bf89320b0452542bd812a006405a8db2857307dc2bd42ad892e1fb419d83f885430f6401a83bd094a0e7a11fc003092a08fa13fc095195908fe3e583d2812b006c04a423389320556160861e821f000c0028154820b0d840828364812b006408780950a6a14e412e8ddb022a3732116c0b51b69043e00c827d012a14e429a81d11bd606cc4a984130832043a0d9c0b51b5506be05c8dc8822b086c17d410f847e37a204ac115012a06bc40a4103888e1c1204ac019035e0254119810304fa0a8412e82851bba06cc1608499021d025613e81af054208cc1ed8005012a08b42af800306ca10f43828ddc846708cc0d7c019035d06d62708086835f09f408a82a1055a06d41428ded058206bc13f8de8836b006414a81b5066a0a540c283cf00061fcc10981c7038608f40e481a3088607dc19c81fe855b006405c82ac856b006413042a1854209f2159c01905390a8600c82a101721fbc156c00f193d0a8600c800f194d06be20c81ae853f02d46db41878abe3db2082c09507b604140c3429d816a36ba14dc5a91b910a6605c8dca822b074408a427f84da1e5a08ac01904ba006408a823282ab05541b2411584fa045400c82850206031c00183351bba12640d7870504fe10f419d85a306ca14b41ec83db07260e240bd81b311f90a5e20c8952822b0064119801904fa000c6e883a702290a5600181e1038a08f40d042858abe3c4a140c1b7003909f600c80bd001e32a213dc5cb0b8e0acc06c4261816a02e46d3425d816a36a212dc0bd1c650886110807884730f5411c424787ba00d2121c45b07ba0d920a9c003000a054a11cc2210fe508d61f8802a83b70f540ed4233817236e208ac4970229054e0c383db012a054a118c3a1073a0e1c07c805b012508be227836282a7054c1d0422d830e0f6c07c81050125088e1568610837b02d40de4215801633fa0f7c01b03dd081600982048423005c69942058022373a0fcc1f9002a00446d641f99a86006469541ef802a006469741bb837639420f2c59103a615220eec00f003232a20edc59104c106f605c8e168377003466341b5801e32aa0d4c1c3038e0aa40f4419b801a05c20c1c41d19fd05d600b800d194d05ce0058da882e3005c654416f8016336a0b6c00d0036005c65240f781ee207c6c4416989f2123a0b2cd75001632520b1c43d012505861b3843d0105057e115812082bb11641b1415587420e7427b84db0975052e159861080c7063c0c98062829311d421d406989ba01a20a0c3d908a608b2072c0e500cd04fe1818305024103b607683a0827b0c140e3413b85563d4a098c40d0822136421d412795e2002c5a940578516015a092c0bd04a5048e1608ec6822f00941ba845106c503fe26c84df073d03d607f80f51b4103fe20c80fe82231224059410b8872146c21b4109892a0fe2083c3bf0069041602d83a081ff107c6bb40f78036066a07ac419083635f2079c535035101ee01d807a81e300f410a40cd82aa0e72065c2e10cc903262978164817f157412340b38b5e0c5a056c0b71d9502ae01e8230815300f40b740a789ee032a052c0b5022d028e2d18f34813b00940f74095808207e2049c5390245020e29c80b28103120c04a407f817a0442036c5af1dc901ae2d788a480bb095c171827280af02d412940498982144c25f40338412067a018c18d031e015c2f4803100ae01740198109031a06440c7810b0efa11cc0c9871f0cba01242b181830c3613ac43184c905aa190c38586e307de217a029c0f7084a3e9433d40338062015c02e82d9054a11cc32e81930306063c01984ed020e1c8c447823907de01b4029806a80db063c02e80570066041c0c9872300520b62029c4c900a501ae0368511044602a2019c18d03261cc409e805700ba06340c785e9052e13ac42884cb00620b64239865d0092158c0c186e30e1608cc029403180ba015c02485630a460cb40c9818d0306063c0c88033020e132c08487310f2a23cc018806b012a1844473853b027a23c4238865f0f0a1bc40af86e280d7017402b8033020e042416f85b10066015c02e8109020e0634479805305c2132c02485630c8a1c2437487011f36063c2f4829709d6064c3988523065a01ac18986550b9e183c29d813d00fd01ae2d8803300ae01740848107031a014c17084cb0092158c322870d031e17a432c80310306)))) (q (q (q (ReplayFast.packedGroup 6 0x204428c832300e200c411283df007d00c629c805105e2063c0c984e900ca018c01c851907be024c02882f1031e064c2748031008e0f5417a404787aa2e3a018c05105e2063c0c984e900ca018c000851900720f7c408806f00e201cc291836106ce0c8c025822b038e08ec01883fd065a09b4126852d0252183c0c6804705ce07645cb8b9d0bea2e82023c051008e063c0c889d10fb227544b2887913b2275c2d980c30ace032a039c2f10326063c274851906460f7c115807b007f00fc0c68c1917860f540ad821f11a901c602882f1031e064c2748065033e0724796406f85e2063c0c9805109d201940cf881100c600e402585190a3e12e4018823b0a4609b421a834705e20cb4191815f05b10146028800900222bd2028cb2900162bb201fc03f05ed0136166806a8097063c0c984e9009501061ea876c807f0294020832d06520c8c01f8beb002e385201fc04100a200fc018804d00723cc416f404d809a0104196832906462cdc00b8b2880a302d425a404d8082004c0048afc809701940d140418082019405a803f00620cb40c68191034608ec11f80888083009401f80b50322063401880e104921394191832900860874166403f8326063419180a5007e012c020822701f9012e052803f009602d402685af09620c8c19484af059a095c13a8193031e3bfc5a98011164a13a4067404d8326063c0488b3b09d201c2025c0b5031a0644025843d004a038a025c191031a02d4025827503f5012e01f80b5009600f425a404b809600fc194820f0aba02d4291851f009a01bc353800705d60e3c10582b5068e0142037c001011a01461708295167d013605a803f072a12d2025c191031a02d40fd8323014a089401f8193031e0ba45b08b3b00960e1c1ca800701be2c0c04f87270e8a01443b0404b816a02940c9818d00960e3c00380df1606027404f87350ecd012e0c9818d031e0134350806f12c6012c43b406f80de01cc47d409d8326063c43d874d0096259a01fc0b5014a14640c6818f0a3e064404e84b9096e04b40bb8001007e09d4071843d09120ba41fd8c1c85d3122477f83fb16d50a560048b06841b083457a801715f90836006800b170506661dc8344819f0bb45b2409180122c0a038cc1300322e1a027c373068d01360c9818d0122013402780510e5e01d439f404f832606340c7872100ea1c7a026c18d031e013c038804d10950246048804d05e502460c9818f0e860144392407b8a6e0a340e34065812201940fb828d1a920482032c0910332007c032807b019e0ba203dc065012206642d580bd0419019628c85230122029422f819905fe16b403d81f70326063c1948539012608347b283cf000a0a54107806507460e0461f81ff1885083600f83290a723b4c10642ff8a3206340c7851f05d212dc05c803f025d066604885230a3202940cc845f07be024a0ccc0910a72009c0cc807a83b30bd417f800b0ab62c745888b1903b22c5217fc12700162c7458f83d5043e0eca0ccc1f703e207cc10982bb0386066403541c183c214cc0e042f795f2002c5bc42f580162c2a179c18d031e21e4037885685d31464194851f06460bca048c5190652147c191809105ea00e401f820f05fe16bc174852d0ab60bce16684bd00610ba617f81f71eba0bcc048800505ea00fc0c9818d0646089c04b83290072083c17b85270be20ba217fc09105ea00fc19183290072083c28c851f097200c416682fd8b5a156c31142f78a320634194851f0646064404e80e301c212e41ab803104923d9416642f59eba049a048cf5d05e60c8c1138193031a024409342f38042049a178c2e11716002c583420d9eca083a105c18d03220d441aa80b501c501ee0c9818f0652083410582f100ca00ec03d824d0ab60acc29642df85be2d7203dc5190a3e12f403d42f185c20ca4106820b078a2fcc00b8b8a85db003c57842eb8a32147c29682850b5e12ea174c06d0a6a3ce203dc0310a4614640c68329064601ea170c00f00322bd203dc2cd017201ea126c5230a320634194851f064616b42d784b70062093403d82cc85bf003457842dd8b52094a16dc5a310250b661b981e685af137c21a42d583be099c0d042d189fa117a0abc1570c1d09fe2d780bd060e09fa15fc2911ea50af608c81a285630ac4092429188f61204206414b8b523b1414884790295015e011805685730c241828321063e09cc2d1825682f70c2c073817a856b0d1421942b38a4e15da08dc5a304da046a09cc2eb0271015e02b828b0a520712156c2ad0566125c24c8eae85673ae424d8ea6855b39a473084951cbd0a861508e591caa125472942a19d1e126c24c8e8082fb0a24145817c853b0a240df429b8b5e24fa148c5a9051a14dc2f9406d80da0a44035429788be11dc1b0427f8616095a092c5af0249098600185a304da094c08dc11b04a9090e2d0800300b6103211fc02508a2040407041f98a52149c1cf840f0822137c23a80ec83db136423a84f70069016e1a3834900b6103a0d9c015001e006463a4189808607e20bcc5330529032e32d80ca82a7008412141178a62045a052c023014904ce010848a820b01041ed80210209043e1ed813281eb16740f64069800a01a2077c1e102f102560d081a303be0622024c3f10366012429a8539003203d404a80150036043c0a9823f0832) (ReplayFast.packedGroup 6 0x14d4001836308b6018207ac52f0c0e1a3c0db8557055e03d20e0c5af04da0c9200ec1c1003a04a207ec0fd019a3c7a096c0cd062e1ff4178812d06c909ee22b842b04f507b60138076824b33240058dbe80d704940f6806a864b0af416d432380aa090a18dcccd0016370a17cc459016e102a0c7c18f01c505a60b480e285570aec34c41ff83fe1e3422142238bd6088c2f94237816e116406980d10a5213ec11b840c81f7116405b8025009503ae08080fb05560c6a01ac0eb0069091e02184b105f20e6c361824682bb16bc05e815c863702dc78c43158a26145421a4047816e0094023850109f60342186c429047e05ec130810706b903ae2138371068100d601a831507b20c3201ac2810a4e14ac1a4842708520c6401a841107b2000c1b2404b809603aa126c0bb06360cfc1b8824d08150c7601283630a520644056431b89b6137c2054319884e0afa18bc42b0b4210220c5c5350b4e062c2f5428188a6112c140823f06910c5615f8398862700f401b800706a606b2188c0370505091e1ed824684f7168413d430f86e621b2140c3b70069027602182810aba010c04e839c850315741de8281019d0c364348034861716fc4058928860f34c40058c7c81a302b422c852901a1057629c840d02ba1042182c00b1bf10b1e1638d728603003c65c800b1b590bfe008801300123282171c25705c6094a17bc51509ee0de41ae42f58016381215fc4a7057d0b5e64980091a4508460058d10840b08141088d52854f077c0164161925205843b142558b3e17220d5c34705ae0d1207fc0ff08fa00d20aec02702b901b612a825700da0a9c18f827281bf129c24f811d00fd030e78e88091dfd00fe06f8252806f000c00283bb1e22030c01b803f03560f6c1ec81b50069030e00180730a4e0e4c0614189801631ea032c003045e00141b0818900ca00d412f839a85e7157c2f742f186e2112c1b141d383a61eca176c2c10e210bae0058cd885d3002c67242e78016330a170c1c5038e072410982e0845f0dc411742e18fe61eec2214193832606a216fc32103d10b660fe8f5a85a3125c03e42c78016324a161c21f0436364215fc49f00690af62e485cb08fe161215ac5f50bf21d8a06fc0df04ad057626c81ab02b90ac60f08462819702dc06542478176091a09dc5af0275052e146814a825b136c09641538a6a054a14ac00303ab14c40ea428f800600143e441cb99c6002c6ed417b80aa0b0a00ec305003905de0bb81cb02f50a0626d84f7006909f6163871b0e2e01d438c426184860936255803483f70f5443f8d2c839b000c0fd83628317115c1ec8535006a062c23f836300060732125c5910ad902ae25680aa8493008c03b42478962010c17c839b0a560f642078411025e11d42708034809f14c41b9855108fe013a0eec065069107561b981dc81fb001407e41cb839607546f24177995605dc65041e3817200c20dbc6070a4e078c2ab40df838e06dc06f42438822103c11fc453046f10a401a405388da014a0c4c535031107761b181fb06c1024e1b182d106c100661d68380801f08fc00c800f10360cd40d98237048632cc0498083004e0f3c03b837908fa01fc0ee80491f5e051401e8ca68487090c024827c848708dc40d82d51f121fc4016423f801e00641218c9d087a08dc1238539047e121c0ee42478032003c11b8027066a06cc293824703ba0124003803d0076329c3e68c9e848f006400783350366108464f80bd000e3b4c01e8c8d194e087c7a34243887a11640ee823f80920064007881b08c200c4657423b817a00c211bc019001e328c0e8881a826f00ec09b41b3836608dc65280091a6508de008800b18fd08c60ee8cf9001637c2113cc97001635e200ac015044b31cc0058d1e8187030c1b2420d8a6a115c04fc411081a0d9427c84d9013d082e2d38457026107ee27e806083f30dcc29884570b4e0d8c1ae8003009e049c20841ed8606068c0d082a900dd07661e1803482770afc240813b056107362d3840f081a127c2268034827b13fc2808236826b14e4231405981f20164041412f825e04f409a4199851604820c9c31f0455064627c83de806300c416d418f820200d415584fd01d504f6183818081bf0b8c182802c817f04f4037408d804e14e40e184630342067c18480de80a3023405f80510331063610087910c3207ca061cf11018602aa031c3bb00c5033621580cc8197032c22c802507b2102c07f809e8317120c01a418988b60d920bdcdcd03a637520bbc1cd194505a60bd817e82bb024c096c4f90069049e27c84d9023b109c01a404781c603ac2408046823700940ae41198b22162a083c40d02d2104207ec5a10856016a078c55f0209016e02d840c806300c408d40ed8062098202dc03100b5037e0188280819f00c407640cd8062090a065c03103f1030e01881ec814b00c415e409f80620a3a04ac031012902760188188812300c411840898062091a042c031020d01ee018824a80e700c407840718062062a02cc03100b101be018811880cb00c408e40638062033200ec03100390186018808480bf00c403040558062017a028c03100a901160188044806b00c401a402d806200b2025c0e3008f0aac080403f869a0d12018c20d00a20bc40c7819309d201940318039024e0144178818f032613a403280630072)) (q (ReplayFast.packedGroup 6 0x10e10e8028806b00a40218035004a02dc22c804d0a62045c08d8141057e05a417c826b023e0682021c4b100861b0c065403f8052010c05d8247096201342258453013a021409784e3019e14ac207813902fd00a60148165009a00a41f880d3008a00fc12d85af01fa01ac02f805b1c6e096471c8075082616fc71a403f81a600a401f806d00bf013402f812c807f034c2e78075009a034c05e85af00d609a401f802901fa02f42d7805b082601ac12c82191d3216fc74b40d38052033600780a799ee002c6f7404d82da00a402680a102dd01360b6804d01430a0406f80b280eb0334027406d9a12002c7004035806a0a0405b806d0a5202b418c840c80db009405b836502360e2c7d7404d805205d2025c5af01ba09fc09e84b1015a0602023c265024d00ce0068d0a805f04d416f822a805300bc01480bd0b5e0dec019804500d609a411282af008e04b4130803f0432070a01fc539004e00fc0468289054d011e1bd8029005e00cc05e80450b5e016c02f806b04d2011c0e18225084e05ec0538f310c4d011e7c482a7011900ce0148188805f06cc014c033017a16bc02d8427034a00cc07e837b009604b42d7804f008e1f1c05e805b082601ac12c802f008a01341068028805f00bc005818e805f326c64c85bf192d00a61bd80bd0b5e041c11480dd00d6099c02d813b03ce02bc0cf827d03ee01b4014802f0e5a1cec03a873880db3ccc1114047809a0dec01980fd009604b4158804705460aac036404786f600cc02685af01fa012c09680bd008e01b4050830305260c9c166406d817a16bc03640a181ce094a026c37b0b5e00cc07e804b025a013c29c8027084201343e380fa809b16bc05e803f050e0a240c982730099012e01980bd0b5e012c059811d00fd012e2258322806705b41bd80d30142069c019837b017a05b4018804b047e003c161842303ae054408880bd02da00c40a48f2f05350286019816106f602f40b6803100960c0411f80a103ae056c0804033817a05b4018823f001e16bc29c802702ba00fc0f6843d04ea0a240f2803303b608da117c49b05d9047625484a1023906260c482ff066d088e4a28cee83f30c1468041d7801e331c0058dbc82c3003c0eb412d8b4e115c29a81f9025a0b1c0b08003045e088a163c53508ae04b40fc85a701760b9a0b6c16d1179089611280110012323200ac01505ad0ac61588831191d0ac6006800b1add0abe157800b002231da157cc9d001234aa148ccf5001637b213bcdc50886370a130c2611912004465842618012002c69f422199e600246b1420b998a00246a541c3860e00440048ca2834f003c157417382e632d2069c0bd01a5063e6be8d7f0b7e35e202fc4570a6a16ac05e807f0062063c02f82e2831f02f401881c282630a4421d40eb83ce0682069c03104ee03aa025c0bd0b5e1164012807f026211f4130835e808b009405b8459008a14a4208804b00b5011601280b708b2034c02282f1034e14040c7419187a2082a0bfc43f034504061ea822081d7115c05e853500fe16bc1718190808b034c08d8025016e1164178804502d203ac0bf8100855f340c0058dfa806700cc04c8269054d09ee0868ec2846f3af43b18eba838702f429a85af0321011e22c807f0b5e02b4023848e82c30bdc13d4127804e14e40e381c304ea07240b0404b824e109c11b804a82230444696427783f2169c29880bd006206420e0c0bd038103ce14680f284c3116418e41e9804e0b82068c53903d1011e22c804680cb14d403240cb8196034202fc29500bd08fe00782c6841b109c11f413b817a04ea102c5a7041907ae29b81ea83df07bc102422f8a6a08ba12ec2af059d076629982b0834b02ec0ec40cd819a0692027c531009d093624d81548473326c0058d7e83cb33ec0058df283b30984251824281f715847ab4045804a1164178824d01f614044348044834b2074314845307bd054601d80bb0a260544251812e82ef065c0e98cda80c3065c190806103a633620b7c2eb1ba1054e0b78dd280c3065c030825d00160d2a030c34d02a601240cb8dcf0a76069465081771dae376c19c80611bae0d9c0f24153869a0d0c005849700fa065c24b8189117a3384198827719be08e41b68c8f19c6054c03d81d8869b065c463434b816a32d21a1c0b9042d0cc62ad83308683111c373425b816a096a19eceef1a6d0c36010881c832f065c3d9405f8a6216ac1b9805f084e0c320c8c4570182082c206819107a10cee006801b19ed0ce62d285351ec90cd62af8072830f14d40c343218642157c039833511790c8619a818985fe0624697417f864205fa19ac3350abe01cc0b64197832e3c0a19bc017001a31d219ac00d002e004c63a433386ce24a210ec5ab095e0872198c3c50aed07a601381e9052a07aa197c01f1da50cb60058cd0861f1fdc667414f861e053a195c3d502890ca624a836c82c705140b183d2864b16b47b24317801636ea17bc14f08ae169c173c40d05c7109c11142b78c1206aa13dc4570b4e0304083840d05ee123a10bc21704f505360a688030211085e0068017193d013e10b8f05009e20da13dc2e71b71053e13d812c81cf0b8c166832104e50386070814f01cd03ce2d480f283d30a342d48537026a07a415b85ec83d716a4146803e82c70f3c0b141b783d618bc1d1893a80c3) (ReplayFast.packedGroup 6 0x21c04480150abe35d46bd802b1afd021e00a8091010e023a048c00d04da34ec04880a3051a057a051c26d0b5a080c05582bd014502461368d3b012a07840bc819d0fe2083a043c00d011a02ac403807c805f0074017406984a206e41424015802a023c0068087009b04fc14480a2808309b404881a2802b0034020804d00d20052026c041016e009c29c818507be13f428a816a8083003401380770f8e0104006804d004e01dc2d88775011a072402c8367004a24a40178da51b4605346cd40b7804e00340ec88d3061208aa00ec2d502f20a342d482dd003a095a059c929044d017602c805d011902be14582da811f023c6be40ab85920b1415340a98342068c10382a6814301a40d9409f854e067a04ec26f006209b40bc809d1a76029412a80a3051a055a04ec26d034600c40bc85a303c609bc048809382ae1722048c0ed051a14dc05181c705ca3d42043c26f00e2067c0d18271054d002667680091abd02166ae800919d501ee0cb81d10041019e01e83bb015e019a030c03d07763c440d68037085e3ebc03d80ab00c101fe0048caa80f3009403c403380660dcc0d54065834603ac193820e80a70194029406980d202a477780ae80f300f4788831300be0eec0d68147021e06d2039c31502ce0d22036c06d002201ca036c06d1a7901d61d6818d070501ce0048cae80db002c643406b84d200b2032c00b001234da031c49500f9016e1b980c880a732040088ca88097157c03140419a4e002464b40338a5e0102017c2d501e5006e29c81e8802f00cc006c021004a006c00640138a520aac12b400d801a03dc4518027002600bc00b833b02c637ea017c0a1002e06ec1698dfa802714e41428027002e37bc3e682170172016a006c2b10336009c0ea80d10a72003400b801300ca00bc13a8053004e0344035806d009633041958cba80db34241958d1c8097009c29c84470096058c3e68c8b042e0a643e8406b862202846458c771912040c63c40538b5a3d94009800d03aa01ac00b806d00a632ec4a28cbe80db0b6468c4053888e0fdc2ee80d701aa0fec0ad82a5098a085c02980b90fa217d4641406b86220bcc6418c771912165c6434065816a0212030c0af01ca021a02fc52700e501760e48332805f00bc09040578a7200142af809107b2073407f81dc807f002c7044033806600fc026c55b011100fe0b6806b00fe0a5401980210a7203c400f80b9042e06a401f821303e207f40068d06806701ac0b6804d00ae00cc010814d02e900ce026803300af14e400f83db021e02dc07c806508ee036a019c0330172201410b403380663a1a02ac1c900ad013602a804d1ba6004c19e4055826602b410b804d003e07ac29c87cd1c0208cc701404d802e0082020c60906ee1542010c02502da01b402080211ce2017c0264021808201b4010805510ca017402f8189056201d4030809f19b901d61ea821b070a122424b8079042e0564165813680bf0dcc07a82b70189017603a816e8083010403688650436072c17d81728083054c010807502de031c05d82b10082085a010c05f00da015401085ad00ba21940c48ed300c21fd202ec373061a03d414a80c50c16179402e825280bf054c02f85310042241c10b806d00ea201404e405f80ea0154036802100be16b47b28093120e085c05981cb0682027604e8cd880bf008405a805e80db01d406880c102a601b410b816f092e34b415840c1818201d474080550a7216b47b28e8b004e00ac74640c180ea02b410b880502dd024e1b9830d0aa211e404940b39c3e389c11a8e24811316b47ab4075864201560a9807500aa02cc06080891cea393c1698d868183015405988650176045405c81cb0b52030c15840bb82e60a8c0c440b380aa020410b807502462192044c123042d0206010890680ab0154040806d8172009c0364081842e009c01f4055810201540448d8b1d0e0b4c10b4055817202cc01387d100a902ce05c80270d4d02161458199045604fc15c824e810302b4059804901023a1c10b82a11cee0b04068861f1d09020605a808507b603e429c81050a56034414681351d8a06143038080810b14e408783db0092009c14b84ff016e021473f40b787b60c4414740b3804e07ac0998e871d0a085c1508154815b009c48340a181721a9a04fc00b10ca01846ea409d9d06074c7374089804e05b41888188810b39f41198e5080ff007c02f407585d23772028c00500a101b63e8818880d700940a9800d004a05c202dc7d103dd01566e880111aa901360bb81971d1100fe29c87cc804b0094010803f017a081201fc0bd004a008476982610b5e02f4026803f00da016c03a806b084e0094214808904b2104c01080fd02263b4c121820d091201541af833f056601fc0088009195e16fc655407f80fe002c69c85bf1a7901fe6458c79190a0bb46434075804a0084106809e80db02f4012802100bf3b4c0c4404d804a008405e8ed30365012e0868d0a808b33a40058de08087379c0058cee807f14c40a7804e806b0c5c66240298392233a012c04d005216bc05e80a10096011401f8459004a00d201fc03f008600a405081d6807f00a4258803f016500d601a80ad01c601fc0e0849f0261011601480a1017a013429a8457018201fc11d849f03160642021c0430052028411f40438052010c05082d3034d))) (q (q (ReplayFast.packedGroup 6 0xfc00e80030046009c0158cfd1a0232e411a83291a0500ae01380230006007401f800b1bea37e46d68235065237ea011c0250461000e012801d007e008c00180351d663ad475b802b1d7208bc03a8e6107d6359201ac24903ca0074001803f006a3afc6fc801d00c60b4476087b11ccd00d600180930516008c01f80351bea08d46fd822f00ea36f41f58d32806b10742df804704b20aec01a403f804a07b400e803f1d4e3ab402a8003008101560128def1d4e38a422381cf00623aaa01fc027007e06ca025c8bd009601c2020c0250216007416a8041004e14e47568eab1d5237bc20e85f507ee16fc55c844704b2175c15a80551c5101c605080cc8097021445e8071004a021c730801d00963adc1268eb880e322f40428071025208240d94071917a021400e803100fa024a026c2d5015209a4038404b85aa012c026807080fb012401280870366026412c808b06f60ab403e83f9083a37ec6fc82c1008d022e13c8e630b7e399a043c1b30076001e0138006810b028c45e4033804a00cc027401d804a005c00e808681070204416407f83a2070a01cc097013600e4058404985aa012c026802c801b003404f8049031101f600781e480231fac008807e800b32f40028cbe8037341400d8d068007000c05740138006004a037c003065d01ae00180e08063000c018406980063bba02fc0030265015e00187a680a3000c074404d80061fc2025c0031f1101260018ed2800f000c00340458416125c042403f80060a0a01bc1d1008900560128014806b000c127402f802e38140028e06805338fc00b8e3d000b0164014808c800702e405e8003006a005c03b8005063600dc01f802f088e02f401a8017009606840e48005009202e4037804d00a2104c1a3836712520c3a028c03f006e254c017404d84f20fda017c0bd006a005c02581a1039200dc0028003005e01dc01f8049016a02e40de8e19009a020c70d404d814a24a2025c0bd006a005c002800300ee02e418d80bd006a005c1368259006e001401f80490172012c73282790b7d012e01a80bd002e08f4001804b013a067a025c035017a005c1368259006e001405c81c906160c3a01bc005000600d405e8017005e02e419681ae800b000c01a80bd002e00bc03b80b5009a00dc0288e41000a068c0d081f70392012c05481ff1c89012e0458005817a00d400b8003005e00dc05a8051045a013401f800504da3924402807d1c7212640088e4d00963512028c0bd006a005c16a805100d6015c10980bd006a005c17781a280af014401b80bd006a005c05a8057047a02541574057817a005c16a8003005a071c13480910a520942028c037009a00d400180b50512015c02881c700be0aba028c037016a02f401a8017000601dc0288069014e0a2401f802f05aa01340ab821303ea0b047258e47053e390c0e785910bea04642eb8a2e80af00dc05a8051007e013402b8213100a07d41608e3a80af022c12c8037016a00d40018069007e013414e8057100a38da053c0bd006a005c05a8037009a1f1c157408b811600d41448003017a005c0d1825103ee14a46a481c6811700d405e8017057609043cb4057806e013405e8035002e000c03b80b503920c2c4a54051817a00d400b800300ee02d401b803f009a023402c806f00ae07241b388051c6e24a471a4037809a02f401a801700d214e4046805903920d9c01b80510016022c49480a71a3616b47b284431a2d029e01b8233007d022e05e8035002e0144005803f006e111c034800300ee344c0e7803e80a300fc01b8035009a01641b380bd002e02340e4853900d2000c03b80510466383c02b88051bf9014649482330886384c1928e10806f014401a80bd002e0134001802f007e2014700803704c1014601f8003006a02f400b802f009a02340e4805906ce01dc0058d15100a110c68480511a3101a60018035017a005c0178083009b00d405e8017009a00d401f8049016a01a46d68e2f00fa125c24c8539014e0a14718406980d2000c01a80bd002e00bc01f804903f101a601f844700920fdc38283fb0dce122403482450482022c6fd8def0abe18b2034c0bd006a005c01f80490346068405381f703e60aec0458dfb0b5a01a2045c00b0305020e136808280df02f401a8017009b01340374035806a01ec0e1403580f6058401a807b006e0114402803e806b01ec05c8034807f01ec05e803f19d602f4499403f817a000c00b802f007e0844705406f817a005c13681a30b46000c01782d500ee00b403782bd011500fe01f80bd046102760fb80aa807f02f400b800300ee027405280b3039200fa059c0bd002e000c0cf81a103ee08f4055cd49037d00fe01f8d0d1252343a01fc0bd007e24a417a40a586ce0162017c087051a00ba051c1d102c1027e00f800c812708546fb407180e2027a048c31f064e09a4052408f804a00ac4a288c2811337a40058cf08067016c019408785aa14dc2d4828d05ba094400180bf0345020e04385a305aa024a00ec26d003a052a017c0ef04da052a00ac00d002a00bc041808f047e00340138059011a07541b381c9016608e2041c02f05aa168c13680870b92010606c878b010500be01381eb005e02e4020408782f200c200ac0270a7200540068091005e021c6d18d9f00560a146cc4087801a0054048802f004e) (ReplayFast.packedGroup 4 0x7440448005068a0d24415836706e2104c00780070016009400081d11d4610d4047825f05fa3a7a005c1d100020224415834506ce0d24209800f006e002c008819f03ee20147ad80831cb900460e8800101120d141b383490826002c41581c9002209742bf84431d49004600080eb05520142007c02503a2000474e8e9b001716fc2668928800f00040e882910692104c0848036800b000c1d1802503a2000401b8383000a20b40408069008900160008143006d000601280170062001c012805906ce004401d800f002600040e3806f002e00640e2801f00d6084c0e48077007a1f1c00e8049002a0094007801703ea006c011800b000a07ec6698cd10652332a011c02504ee2014017401b8036049400582c11c05007e08f8263068d004e008806f001e004c00a4019804a005c037812b03ee07c410f801480230094007801703b20074036801104c2009402e8016801f009400b800f015a01bc145805705120134018807302fa007c03b808d009206c4153803904d20f3c0d181f7004600a40f980190582051409240199a8e391c00c8e3a80470094007801d002e01bc144804d0062012400f808d039201641b3807704ea009402982610022111c494844304f5003e0128017011a077c1448015005a09a47ae81a28007003c45e80850096)) (q (ReplayFast.packedGroup 3 0xe00681950003000c010800700420744001800100d220b43e38005006e25140044007800201fa002c007000a000c02d8032800f000c000802103a2017c003800b00f2000a005c02103a2000c0008005030e0a443ba806504b200840e8800300020224004800f036d002601081d10006000402140058042000c00081d1000a017c0058089009e004419a800903a200044168f5b03ee068c0cf825903920c2c11040118002013c0e8808900be0a443ba81d1000220b47ad81f70346067c03382590392003c74f830b1d49003e0e880010c5e080449e824b1abd002e0e8800100be001e03081c2800b00c40018001006e) (ReplayFast.packedGroup 0 0x1ec00188410001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29913 : (runProg 6 (evenMask 217) (s29913,get4 s29913 0) p29913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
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
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h85 h88 h89 h99 h104 h114 h119 h120 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s29913 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4997,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1105 21),Z5603,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2115,Z6380,Z2115,Z2115⟩,⟨Z3067,(R Z7270 u74 74),Z3067,Z3067⟩⟩,⟨⟨Z333,Z5116,Z333,Z333⟩,⟨Z1380,(R Z5792 u120 120),Z1380,Z1380⟩,⟨(R u112 Z2281 112),(R Z6724 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3439,Z7539,Z3439,Z3439⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R Z5283 u126 126),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1582 32),(R Z5977 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2436 112),(R Z6846 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3873⟩,⟨⟨Z775,Z5473,Z775,Z775⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6176 u74 74),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u55 Z2795 55),Z7054,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z4907⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z5020 u127 127),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u55 Z1167 55),(R Z5685 u126 126),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2158,Z6428,Z2158,Z2158⟩,⟨Z3151,Z7313,Z3151,Z3151⟩⟩,⟨⟨Z359,Z5167,Z359,Z359⟩,⟨(R u32 Z1430 32),(R Z5827 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2327,(R (R Z6750 u68 68) u74 74),Z2327,Z2327⟩,⟨Z3515,Z7620,Z3515,Z3515⟩⟩,⟨⟨Z654,(R Z5323 u120 120),Z654,Z654⟩,⟨(R u96 Z1644 96),(R Z6028 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2482 112),Z6888,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4754⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5514,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1923 u97 97),(R Z6226 u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2927 113),Z7155,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4932⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5053 u120 120) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1286 89),(R Z5724 u127 127),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2193,Z6608,Z2193,Z2193⟩,⟨Z3181,Z7386,Z3181,Z3181⟩⟩,⟨⟨Z472,Z5197,Z472,Z472⟩,⟨(R u21 Z1486 21),(R Z5856 u127 127),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2347,(R Z6778 u68 68),Z2347,Z2347⟩,⟨Z3618,Z7768,Z3618,Z3618⟩⟩,⟨⟨Z680,Z5376,Z680,Z680⟩,⟨(R (R Z1759 u97 97) u114 114),Z6064,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2647,(R Z6916 u74 74),Z2647,Z2647⟩,Z4804⟩,⟨⟨(R Z984 u81 81),Z5548,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1960,Z6296,Z1960,Z1960⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7195 u74 74),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,(R Z4948 u120 120)⟩⟩,⟨⟨⟨Z293,Z5070,Z293,Z293⟩,⟨(R Z1329 u25 25),(R Z5747 u120 120),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2242,Z6672,Z2242,Z2242⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7446,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z559,Z5247,Z559,Z559⟩,⟨(R u32 Z1535 32),Z5914,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),(R Z6803 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3761⟩,⟨⟨Z738,Z5420,Z738,Z738⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6118,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R (R Z2731 u85 85) u119 119),Z6968,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z4870⟩,⟨⟨Z1019,Z5569,Z1019,Z1019⟩,⟨(R u48 Z2038 48),Z6342,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3028,(R Z7219 u74 74),Z3028,Z3028⟩,(R Z4975 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5002,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1140,(R Z5643 u120 120),Z1140,Z1140⟩,⟨(R Z2130 u97 97),Z6392,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3086,(R Z7275 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z340,Z5138,Z340,Z340⟩,⟨(R u89 Z1397 89),(R Z5803 u120 120),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2295,(R Z6729 u68 68),Z2295,Z2295⟩,⟨Z3455,Z7546,Z3455,Z3455⟩⟩,⟨⟨Z628,Z5289,Z628,Z628⟩,⟨(R u96 Z1603 96),(R Z5992 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2463 48),(R Z6861 u68 68),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3877⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5479 u126 126),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1900,(R Z6184 u74 74),Z1900,Z1900⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z7085,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,Z4916⟩⟩,⟨⟨⟨(R u2 Z152 2),Z5031,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),(R Z5698 u120 120),(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,⟨Z2167,Z6448,Z2167,Z2167⟩,⟨(R (R Z3155 u126 126) u127 127),Z7354,(R (R Z3155 u126 126) u127 127),(R (R Z3155 u126 126) u127 127)⟩⟩,⟨⟨Z378,(R Z5179 u120 120),Z378,Z378⟩,⟨(R u96 Z1444 96),(R Z5832 u120 120),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2333,(R (R Z6757 u68 68) u74 74),Z2333,Z2333⟩,⟨Z3531,Z7742,Z3531,Z3531⟩⟩,⟨⟨Z660,Z5334,Z660,Z660⟩,⟨(R u96 Z1650 96),(R Z6034 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2512 113),Z6898,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4763⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z5528 u120 120),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1931,Z6234,Z1931,Z1931⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7174 u74 74),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5057,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u89 Z1293 89),(R Z5731 u127 127),(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2208,Z6624,Z2208,Z2208⟩,⟨Z3223,Z7395,Z3223,Z3223⟩⟩,⟨⟨Z518,Z5211,Z518,Z518⟩,⟨(R u89 Z1505 89),(R Z5860 u126 126),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2351 48),(R Z6785 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3656⟩,⟨⟨Z694,(R Z5388 u126 126),Z694,Z694⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6080,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6932,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4817⟩,⟨⟨Z989,Z5554,Z989,Z989⟩,⟨(R Z1972 u104 104),Z6311,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2994 u114 114) u126 126),(R Z7200 u74 74),(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩,Z4952⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5078,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u89 Z1338 89),(R Z5751 u127 127),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2253 48),Z6688,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3337,Z7452,Z3337,Z3337⟩⟩,⟨⟨Z563,Z5259,Z563,Z563⟩,⟨(R u96 Z1556 96),Z5946,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2403 48),(R Z6810 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3827⟩,⟨⟨Z742,Z5426,Z742,Z742⟩,⟨Z1834,Z6140,Z1834,Z1834⟩,⟨Z2750,Z7016,Z2750,Z2750⟩,(R Z4879 u120 120)⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z5574,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u48 Z2045 48),Z6349,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3045,(R Z7224 u74 74),Z3045,Z3045⟩,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R Z5010 u126 126),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R Z1147 u88 88),(R (R Z5652 u126 126) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2135 u97 97),Z6409,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3104,(R Z7284 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z347,Z5145,Z347,Z347⟩,⟨Z1406,(R Z5810 u127 127),Z1406,Z1406⟩,⟨Z2308,(R Z6735 u68 68),Z2308,Z2308⟩,⟨Z3462,Z7554,Z3462,Z3462⟩⟩,⟨⟨Z645,(R Z5303 u120 120),Z645,Z645⟩,⟨(R u32 Z1627 32),(R Z6006 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2471 48),(R Z6867 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3881⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5499 u120 120),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1907,(R Z6204 u74 74),Z1907,Z1907⟩,⟨(R u55 Z2841 55),Z7097,(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z4924⟩⟩,⟨⟨⟨Z158,Z5036,Z158,Z158⟩,⟨(R u32 Z1215 32),(R (R Z5703 u120 120) u126 126),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2183,Z6544,Z2183,Z2183⟩,⟨Z3164,Z7361,Z3164,Z3164⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z5186 u127 127),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u96 Z1451 96),(R Z5836 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2339,(R (R Z6762 u68 68) u74 74),Z2339,Z2339⟩,⟨Z3572,Z7748,Z3572,Z3572⟩⟩,⟨⟨Z667,Z5342,Z667,Z667⟩,⟨(R u96 Z1657 96),Z6042,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6904 u74 74),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z4773⟩,⟨⟨Z967,Z5534,Z967,Z967⟩,⟨Z1943,Z6270,Z1943,Z1943⟩,⟨Z2946,(R Z7182 u74 74),Z2946,Z2946⟩,Z4940⟩⟩,⟨⟨⟨Z267,Z5062,Z267,Z267⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5738,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u99 Z2224 99),Z6636,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u55 Z3228 55),Z7401,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5224,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1520 32),(R Z5866 u126 126),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),(R Z6791 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3675⟩,⟨⟨Z706,(R Z5410 u126 126),Z706,Z706⟩,⟨(R u99 Z1799 99),Z6100,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2675 u114 114) u120 120),Z6946,(R (R Z2675 u114 114) u120 120),(R (R Z2675 u114 114) u120 120)⟩,(R Z4825 u127 127)⟩,⟨⟨Z997,Z5559,Z997,Z997⟩,⟨(R u55 Z1980 55),Z6321,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z3005,(R Z7207 u74 74),Z3005,Z3005⟩,Z4967⟩⟩,⟨⟨⟨Z309,Z5097,Z309,Z309⟩,⟨Z1351,(R Z5767 u127 127),Z1351,Z1351⟩,⟨(R u48 Z2260 48),Z6712,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3393,Z7494,Z3393,Z3393⟩⟩,⟨⟨Z586,(R Z5264 u120 120),Z586,Z586⟩,⟨(R u32 Z1573 32),(R Z5958 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2409 48),(R Z6815 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3831⟩,⟨⟨Z748,Z5445,Z748,Z748⟩,⟨(R u99 Z1846 99),Z6152,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7040 u74 74),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,(R Z4897 u127 127)⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z5580 u127 127),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2083,Z6361,Z2083,Z2083⟩,⟨(R Z3050 u127 127),(R Z7250 u74 74),(R Z3050 u127 127),(R Z3050 u127 127)⟩,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5016,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u21 Z1160 21),(R Z5679 u127 127),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2144,Z6418,Z2144,Z2144⟩,⟨Z3115,Z7301,Z3115,Z3115⟩⟩,⟨⟨Z351,Z5160,Z351,Z351⟩,⟨(R u32 Z1419 32),(R Z5814 u126 126),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2314,(R Z6745 u68 68),Z2314,Z2314⟩,⟨Z3467,Z7609,Z3467,Z3467⟩⟩,⟨⟨Z650,(R Z5307 u120 120),Z650,Z650⟩,⟨(R u32 Z1636 32),(R Z6018 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2476 112),(R Z6876 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4737⟩,⟨⟨Z920,(R (R Z5504 u120 120) u126 126),Z920,Z920⟩,⟨(R Z1918 u97 97),(R Z6212 u74 74),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u55 Z2847 55),Z7145,(R u55 Z2847 55),(R u55 Z2847 55)⟩,Z4928⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5049 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1221 32),Z5712,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2187 u74 74),Z6564,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3175,Z7375,Z3175,Z3175⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R Z5191 u127 127),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1458 96),(R Z5851 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2343,(R Z6769 u68 68),Z2343,Z2343⟩,⟨Z3614,Z7753,Z3614,Z3614⟩⟩,⟨⟨Z671,(R Z5371 u126 126),Z671,Z671⟩,⟨(R u2 Z1725 2),Z6048,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6911 u74 74),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z4785⟩,⟨⟨Z971,(R Z5541 u127 127),Z971,Z971⟩,⟨Z1956,Z6288,Z1956,Z1956⟩,⟨Z2965,(R Z7188 u74 74),Z2965,Z2965⟩,Z4944⟩⟩,⟨⟨⟨Z282,Z5066,Z282,Z282⟩,⟨Z1307,(R Z5743 u120 120),Z1307,Z1307⟩,⟨(R u99 Z2230 99),Z6656,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7410,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z548,(R Z5231 u120 120),Z548,Z548⟩,⟨(R u32 Z1531 32),(R (R Z5870 u120 120) u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),(R Z6798 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3733⟩,⟨⟨Z724,(R (R Z5414 u120 120) u127 127),Z724,Z724⟩,⟨(R u99 Z1809 99),Z6110,(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R (R Z2680 u114 114) u120 120),Z6953,(R (R Z2680 u114 114) u120 120),(R (R Z2680 u114 114) u120 120)⟩,(R Z4857 u126 126)⟩,⟨⟨Z1010,(R Z5564 u126 126),Z1010,Z1010⟩,⟨(R u99 Z2014 99),Z6330,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7212 u74 74),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z4971⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5107,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1370,(R (R Z5785 u120 120) u127 127),Z1370,Z1370⟩,⟨(R u112 Z2274 112),(R Z6716 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3399,Z7524,Z3399,Z3399⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5272,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u32 Z1577 32),(R Z5966 u68 68),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2429 112),(R Z6841 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3861⟩,⟨⟨Z771,Z5456,Z771,Z771⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z6170 u74 74),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R (R Z2782 u114 114) u120 120) u126 126),(R Z7047 u74 74),(R (R (R Z2782 u114 114) u120 120) u126 126),(R (R (R Z2782 u114 114) u120 120) u126 126)⟩,(R Z4902 u127 127)⟩,⟨⟨(R u21 Z1099 21),(R Z5584 u126 126),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6372,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3056,(R Z7255 u74 74),Z3056,Z3056⟩,Z4993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4999,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1121,(R Z5624 u127 127),Z1121,Z1121⟩,⟨Z2116,Z6384,Z2116,Z2116⟩,⟨Z3075,(R Z7271 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z334,Z5122,Z334,Z334⟩,⟨(R Z1381 u25 25),(R Z5794 u126 126),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2285 112),(R Z6725 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3451,Z7540,Z3451,Z3451⟩⟩,⟨⟨Z618,(R Z5284 u127 127),Z618,Z618⟩,⟨(R u96 Z1599 96),(R Z5978 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2456 48),(R Z6847 u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3874⟩,⟨⟨Z777,Z5476,Z777,Z777⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6178 u74 74),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u55 Z2796 55),Z7076,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z4910⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5028 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u55 Z1168 55),(R Z5686 u127 127),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2161,Z6432,Z2161,Z2161⟩,⟨(R (R Z3152 u126 126) u127 127),Z7314,(R (R Z3152 u126 126) u127 127),(R (R Z3152 u126 126) u127 127)⟩⟩,⟨⟨Z360,(R Z5168 u120 120),Z360,Z360⟩,⟨(R u32 Z1431 32),(R Z5828 u120 120),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2328,(R (R Z6751 u68 68) u74 74),Z2328,Z2328⟩,⟨Z3527,Z7621,Z3527,Z3527⟩⟩,⟨⟨Z656,Z5328,Z656,Z656⟩,⟨(R u96 Z1646 96),Z6029,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),Z6891,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4757⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z5519 u126 126),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1924,(R Z6228 u74 74),Z1924,Z1924⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7156,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,(R Z4933 u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5054 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1287 89),Z5727,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2201,Z6610,Z2201,Z2201⟩,⟨Z3182,Z7387,Z3182,Z3182⟩⟩,⟨⟨(R u2 Z474 2),Z5198,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R Z1489 u25 25),(R Z5857 u120 120),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2348,(R Z6779 u68 68),Z2348,Z2348⟩,⟨Z3619,Z7847,Z3619,Z3619⟩⟩,⟨⟨Z689,Z5379,Z689,Z689⟩,⟨(R (R Z1760 u66 66) u97 97),Z6072,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2648,Z6922,Z2648,Z2648⟩,Z4805⟩,⟨⟨(R Z985 u81 81),(R Z5550 u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1968,Z6298,Z1968,Z1968⟩,⟨Z2976,(R Z7196 u74 74),Z2976,Z2976⟩,Z4949⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z5071 u126 126),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1332 u25 25),(R (R Z5748 u120 120) u126 126),(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨(R u48 Z2243 48),Z6680,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3331,Z7447,Z3331,Z3331⟩⟩,⟨⟨Z560,Z5253,Z560,Z560⟩,⟨(R u96 Z1546 96),Z5922,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2389 112),(R Z6804 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3762⟩,⟨⟨Z739,Z5422,Z739,Z739⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6120,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2734,Z6969,Z2734,Z2734⟩,Z4871⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z5570 u126 126),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u48 Z2039 48),Z6344,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3029,(R Z7220 u74 74),Z3029,Z3029⟩,Z4976⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5004,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5646 u127 127),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2131 u97 97),Z6396,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3087,(R Z7276 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z341,Z5139,Z341,Z341⟩,⟨(R u89 Z1400 89),(R Z5805 u126 126),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2300,(R Z6730 u68 68),Z2300,Z2300⟩,⟨Z3456,Z7547,Z3456,Z3456⟩⟩,⟨⟨Z634,(R Z5291 u127 127),Z634,Z634⟩,⟨(R u96 Z1604 96),(R Z5998 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2465 48),(R Z6862 u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3878⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5480 u127 127),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1901,(R Z6194 u74 74),Z1901,Z1901⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z7087,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩,Z4921⟩⟩,⟨⟨⟨(R u2 Z153 2),Z5033,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),(R Z5700 u126 126),(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,⟨Z2170,Z6540,Z2170,Z2170⟩,⟨(R Z3156 u126 126),Z7355,(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨Z379,(R Z5183 u120 120),Z379,Z379⟩,⟨(R u96 Z1445 96),(R (R Z5833 u120 120) u126 126),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2334,(R (R Z6758 u68 68) u74 74),Z2334,Z2334⟩,⟨Z3533,Z7745,Z3533,Z3533⟩⟩,⟨⟨Z664,(R Z5336 u120 120),Z664,Z664⟩,⟨(R u96 Z1651 96),(R Z6035 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2515 113),(R Z6901 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z4767 u127 127)⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5529,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1932,Z6236,Z1932,Z1932⟩,⟨(R u113 Z2936 113),(R Z7175 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4937⟩⟩,⟨⟨⟨Z261,Z5058,Z261,Z261⟩,⟨(R u89 Z1296 89),Z5733,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u99 Z2217 99),Z6628,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3224,Z7396,Z3224,Z3224⟩⟩,⟨⟨Z519,Z5213,Z519,Z519⟩,⟨(R u89 Z1511 89),(R Z5863 u120 120),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2352 48),(R Z6786 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3658⟩,⟨⟨Z695,(R Z5389 u127 127),Z695,Z695⟩,⟨(R u99 Z1796 99),Z6084,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6933,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4818⟩,⟨⟨Z992,(R Z5555 u120 120),Z992,Z992⟩,⟨(R Z1974 u104 104),Z6312,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2997 u114 114) u126 126),(R Z7201 u74 74),(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩,Z4956⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5083,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 Z1340 89),(R Z5760 u127 127),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2254 48),Z6704,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3339,Z7476,Z3339,Z3339⟩⟩,⟨⟨Z564,Z5261,Z564,Z564⟩,⟨(R u96 Z1557 96),Z5950,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2404 48),(R Z6811 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3828⟩,⟨⟨Z743,(R Z5427 u120 120),Z743,Z743⟩,⟨Z1837,Z6142,Z1837,Z1837⟩,⟨Z2754,Z7019,Z2754,Z2754⟩,Z4880⟩,⟨⟨(R u21 Z1044 21),(R Z5576 u127 127),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2047 48),Z6350,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3046 u127 127),(R Z7225 u74 74),(R Z3046 u127 127),(R Z3046 u127 127)⟩,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5013,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1148,Z5658,Z1148,Z1148⟩,⟨Z2136,Z6410,Z2136,Z2136⟩,⟨Z3105,(R Z7291 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z348,(R Z5146 u126 126),Z348,Z348⟩,⟨Z1411,(R Z5811 u120 120),Z1411,Z1411⟩,⟨Z2309,(R Z6738 u68 68),Z2309,Z2309⟩,⟨Z3463,Z7590,Z3463,Z3463⟩⟩,⟨⟨Z646,Z5304,Z646,Z646⟩,⟨(R u32 Z1628 32),(R Z6008 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2472 112),(R Z6871 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3885⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5501 u126 126),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1911,(R Z6205 u74 74),Z1911,Z1911⟩,⟨(R u55 Z2843 55),Z7101,(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z4925⟩⟩,⟨⟨⟨Z159,Z5042,Z159,Z159⟩,⟨(R u32 Z1216 32),(R (R Z5704 u120 120) u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2184 u74 74),Z6548,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3165,Z7370,Z3165,Z3165⟩⟩,⟨⟨(R u65 Z443 65),(R Z5187 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1452 96),(R (R Z5837 u126 126) u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2340,(R (R Z6763 u68 68) u74 74),Z2340,Z2340⟩,⟨Z3575,Z7749,Z3575,Z3575⟩⟩,⟨⟨Z668,Z5353,Z668,Z668⟩,⟨(R u96 (R Z1658 u88 88) 96),Z6044,(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R u113 Z2605 113),(R Z6907 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4775⟩,⟨⟨Z968,Z5537,Z968,Z968⟩,⟨Z1946,Z6272,Z1946,Z1946⟩,⟨Z2958,(R Z7183 u74 74),Z2958,Z2958⟩,Z4941⟩⟩,⟨⟨⟨Z276,Z5063,Z276,Z276⟩,⟨(R u89 (R Z1304 u81 81) 89),(R Z5739 u120 120),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u99 Z2226 99),Z6644,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u55 Z3229 55),Z7403,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5225,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1522 32),(R Z5867 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),(R Z6792 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3677⟩,⟨⟨(R Z720 u74 74),(R Z5411 u127 127),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u99 Z1800 99),(R Z6102 u74 74),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R (R Z2676 u114 114) u120 120),Z6949,(R (R Z2676 u114 114) u120 120),(R (R Z2676 u114 114) u120 120)⟩,(R Z4848 u127 127)⟩,⟨⟨Z999,Z5561,Z999,Z999⟩,⟨(R u55 Z1991 55),Z6322,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z3006,(R Z7208 u74 74),Z3006,Z3006⟩,Z4968⟩⟩,⟨⟨⟨Z310,(R Z5100 u126 126),Z310,Z310⟩,⟨(R Z1359 u74 74),(R Z5781 u126 126),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2261 48),(R Z6713 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3394,Z7495,Z3394,Z3394⟩⟩,⟨⟨Z588,Z5265,Z588,Z588⟩,⟨(R u32 Z1574 32),(R Z5960 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2410 48),(R Z6816 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3832⟩,⟨⟨Z749,(R Z5452 u126 126),Z749,Z749⟩,⟨(R u99 Z1847 99),Z6160,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7043 u74 74),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,(R Z4898 u120 120)⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z5581 u120 120),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2084,Z6362,Z2084,Z2084⟩,⟨(R Z3051 u127 127),(R Z7251 u74 74),(R Z3051 u127 127),(R Z3051 u127 127)⟩,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z5017 u120 120),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5681,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z2145,Z6420,Z2145,Z2145⟩,⟨Z3121,Z7304,Z3121,Z3121⟩⟩,⟨⟨Z352,(R Z5161 u120 120),Z352,Z352⟩,⟨(R u32 Z1420 32),(R Z5815 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2315,(R Z6746 u68 68),Z2315,Z2315⟩,⟨Z3509,Z7612,Z3509,Z3509⟩⟩,⟨⟨Z651,(R (R Z5308 u120 120) u126 126),Z651,Z651⟩,⟨(R u32 Z1638 32),(R Z6020 u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2477 112),(R Z6882 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4743⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z5505 u120 120) u127 127),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1919 u97 97),(R Z6216 u74 74),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2866,Z7150,Z2866,Z2866⟩,Z4929⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5050 u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u89 Z1281 89),Z5720,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2188 u74 74),Z6568,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3176,Z7376,Z3176,Z3176⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5192 u126 126) u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1466,(R (R Z5852 u126 126) u127 127),Z1466,Z1466⟩,⟨Z2344,(R Z6771 u68 68),Z2344,Z2344⟩,⟨Z3615,Z7760,Z3615,Z3615⟩⟩,⟨⟨Z676,(R Z5372 u127 127),Z676,Z676⟩,⟨(R u2 Z1730 2),Z6050,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨Z2628,(R Z6912 u74 74),Z2628,Z2628⟩,Z4791⟩,⟨⟨Z979,Z5543,Z979,Z979⟩,⟨Z1957,Z6290,Z1957,Z1957⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7189 u74 74),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z4945⟩⟩,⟨⟨⟨Z283,Z5067,Z283,Z283⟩,⟨Z1324,Z5744,Z1324,Z1324⟩,⟨(R u99 Z2232 99),Z6664,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7413,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z551,(R Z5234 u127 127),Z551,Z551⟩,⟨(R u32 Z1532 32),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),(R Z6799 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3758⟩,⟨⟨Z735,(R Z5415 u126 126),Z735,Z735⟩,⟨(R u99 Z1811 99),Z6112,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u113 Z2712 113),Z6961,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4858 u127 127)⟩,⟨⟨Z1014,(R Z5565 u127 127),Z1014,Z1014⟩,⟨(R u99 Z2016 99),Z6332,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7213 u74 74),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z4972⟩⟩,⟨⟨⟨Z329,Z5109,Z329,Z329⟩,⟨Z1377,(R Z5787 u127 127),Z1377,Z1377⟩,⟨(R u112 Z2275 112),(R Z6717 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3433,Z7528,Z3433,Z3433⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5277,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u32 Z1578 32),(R Z5970 u68 68),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2431 112),(R Z6842 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3862⟩,⟨⟨Z772,Z5459,Z772,Z772⟩,⟨Z1871,(R Z6172 u74 74),Z1871,Z1871⟩,⟨(R (R Z2783 u114 114) u120 120),(R Z7048 u74 74),(R (R Z2783 u114 114) u120 120),(R (R Z2783 u114 114) u120 120)⟩,(R (R Z4903 u126 126) u127 127)⟩,⟨⟨(R u21 Z1101 21),(R Z5585 u127 127),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6373,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3060,(R Z7256 u74 74),Z3060,Z3060⟩,Z4994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z5000 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1138,(R Z5628 u120 120),Z1138,Z1138⟩,⟨Z2121,Z6389,Z2121,Z2121⟩,⟨Z3078,(R Z7272 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z335,Z5127,Z335,Z335⟩,⟨(R Z1382 u25 25),(R Z5795 u127 127),(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2286 112),(R Z6726 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3452,Z7544,Z3452,Z3452⟩⟩,⟨⟨Z621,Z5287,Z621,Z621⟩,⟨(R u96 Z1600 96),(R Z5980 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2457 48),(R Z6857 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3875⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5477 u120 120),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6180 u74 74),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u55 Z2797 55),Z7079,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z4911⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5029,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5692 u127 127),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2162,Z6440,Z2162,Z2162⟩,⟨(R (R Z3153 u126 126) u127 127),Z7315,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z366,(R Z5171 u127 127),Z366,Z366⟩,⟨(R u32 Z1432 32),(R Z5830 u126 126),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2330,(R (R Z6754 u68 68) u74 74),Z2330,Z2330⟩,⟨Z3528,Z7625,Z3528,Z3528⟩⟩,⟨⟨Z657,Z5330,Z657,Z657⟩,⟨(R u96 Z1647 96),Z6030,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 (R Z2487 u104 104) 112),Z6894,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,Z4760⟩,⟨⟨Z936,(R Z5520 u127 127),Z936,Z936⟩,⟨Z1927,(R Z6230 u74 74),Z1927,Z1927⟩,⟨(R u113 Z2930 113),Z7172,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4934⟩⟩,⟨⟨⟨(R Z244 u85 85),(R Z5055 u127 127),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u89 Z1290 89),(R Z5728 u120 120),(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2202,Z6612,Z2202,Z2202⟩,⟨Z3184,Z7390,Z3184,Z3184⟩⟩,⟨⟨Z475,Z5203,Z475,Z475⟩,⟨(R u89 Z1499 89),(R (R Z5858 u120 120) u126 126),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2349 48),(R Z6780 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3620⟩,⟨⟨Z692,(R Z5380 u126 126),Z692,Z692⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6074,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6930,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4807⟩,⟨⟨(R Z986 u81 81),Z5551,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1969,Z6300,Z1969,Z1969⟩,⟨Z2988,(R Z7197 u74 74),Z2988,Z2988⟩,(R Z4950 u126 126)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z5072 u127 127),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1333,(R (R Z5749 u120 120) u127 127),Z1333,Z1333⟩,⟨(R u48 Z2248 48),Z6684,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3333,Z7450,Z3333,Z3333⟩⟩,⟨⟨Z561,(R Z5257 u127 127),Z561,Z561⟩,⟨(R u96 Z1547 96),Z5930,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2401,(R Z6805 u68 68),Z2401,Z2401⟩,Z3763⟩,⟨⟨Z740,Z5423,Z740,Z740⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6130,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2748,Z6994,Z2748,Z2748⟩,(R Z4875 u127 127)⟩,⟨⟨(R Z1037 u88 88),(R Z5571 u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u48 Z2041 48),Z6346,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3035,(R Z7221 u74 74),Z3035,Z3035⟩,(R Z4977 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5006,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z5648 u120 120) u126 126),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2133 u97 97),Z6398,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3101,(R Z7277 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z342,Z5143,Z342,Z342⟩,⟨(R u89 Z1401 89),(R Z5807 u120 120),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2303,(R (R Z6731 u68 68) u74 74),Z2303,Z2303⟩,⟨Z3458,Z7550,Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5293,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1606 96),(R Z6000 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2466 48),(R Z6863 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3879⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5484 u120 120),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1905,(R Z6196 u74 74),Z1905,Z1905⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z7088,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,Z4922⟩⟩,⟨⟨⟨(R u2 Z154 2),(R Z5034 u126 126),(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R (R Z1199 u88 88) u119 119),(R Z5701 u127 127),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z2176,Z6541,Z2176,Z2176⟩,⟨(R Z3157 u127 127),Z7356,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5184,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u96 Z1446 96),(R (R Z5834 u120 120) u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2336,(R (R Z6759 u68 68) u74 74),Z2336,Z2336⟩,⟨Z3564,Z7746,Z3564,Z3564⟩⟩,⟨⟨Z665,Z5337,Z665,Z665⟩,⟨(R u96 Z1653 96),(R Z6036 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z6902 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z4768⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z5531 u127 127),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1934,Z6244,Z1934,Z1934⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7178 u74 74),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z4938⟩⟩,⟨⟨⟨Z262,Z5060,Z262,Z262⟩,⟨(R u89 Z1299 89),(R Z5734 u120 120),(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2218,Z6630,Z2218,Z2218⟩,⟨(R u55 Z3225 55),Z7397,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z522,Z5217,Z522,Z522⟩,⟨(R Z1516 u85 85),(R (R Z5864 u120 120) u126 126),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2359 48),(R Z6787 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3660⟩,⟨⟨Z697,(R Z5393 u120 120),Z697,Z697⟩,⟨(R u99 Z1797 99),Z6092,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2664,Z6940,Z2664,Z2664⟩,Z4820⟩,⟨⟨Z993,(R Z5557 u126 126),Z993,Z993⟩,⟨(R Z1976 u104 104),Z6318,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2998 u114 114) u126 126),(R Z7202 u74 74),(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩,Z4958⟩⟩,⟨⟨⟨Z300,(R Z5087 u127 127),Z300,Z300⟩,⟨(R u89 Z1342 89),(R Z5764 u120 120),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2255 48),Z6708,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3341,Z7491,Z3341,Z3341⟩⟩,⟨⟨Z567,Z5262,Z567,Z567⟩,⟨(R u96 Z1559 96),(R Z5954 u68 68),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R Z6812 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3829⟩,⟨⟨Z746,(R Z5429 u126 126),Z746,Z746⟩,⟨(R Z1840 u35 35),Z6144,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7037 u74 74),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,(R Z4882 u127 127)⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R Z5577 u120 120),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨(R u48 Z2048 48),Z6351,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3047 u127 127),(R Z7226 u74 74),(R Z3047 u127 127),(R Z3047 u127 127)⟩,Z4982⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5014,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R Z5671 u127 127),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨Z2138,Z6411,Z2138,Z2138⟩,⟨Z3108,(R Z7292 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z349,(R Z5147 u127 127),Z349,Z349⟩,⟨Z1413,(R (R Z5812 u120 120) u126 126),Z1413,Z1413⟩,⟨Z2312,(R Z6740 u68 68),Z2312,Z2312⟩,⟨Z3464,Z7591,Z3464,Z3464⟩⟩,⟨⟨Z647,(R Z5305 u126 126),Z647,Z647⟩,⟨(R u32 Z1629 32),(R Z6010 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2473 112),(R Z6872 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3886⟩,⟨⟨Z883,(R Z5502 u127 127),Z883,Z883⟩,⟨Z1912,(R Z6208 u74 74),Z1912,Z1912⟩,⟨(R u55 Z2844 55),Z7104,(R u55 Z2844 55),(R u55 Z2844 55)⟩,Z4926⟩⟩,⟨⟨⟨Z160,Z5044,Z160,Z160⟩,⟨(R u32 Z1218 32),(R Z5706 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2185 u74 74),Z6552,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3166,Z7371,Z3166,Z3166⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R (R Z5188 u120 120) u126 126),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1456 96),(R (R Z5848 u120 120) u126 126),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2341,(R Z6765 u68 68),Z2341,Z2341⟩,⟨Z3589,Z7751,Z3589,Z3589⟩⟩,⟨⟨Z669,(R Z5362 u127 127),Z669,Z669⟩,⟨Z1712,Z6045,Z1712,Z1712⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6909 u74 74),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z4778⟩,⟨⟨Z969,(R Z5538 u120 120),Z969,Z969⟩,⟨Z1950,Z6276,Z1950,Z1950⟩,⟨Z2959,(R Z7186 u74 74),Z2959,Z2959⟩,Z4942⟩⟩,⟨⟨⟨Z277,Z5064,Z277,Z277⟩,⟨(R u89 (R Z1305 u81 81) 89),(R Z5741 u126 126),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2228,Z6648,Z2228,Z2228⟩,⟨Z3234,Z7404,Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5227,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1523 32),(R (R Z5868 u126 126) u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),(R Z6793 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3708⟩,⟨⟨Z721,(R Z5412 u120 120),Z721,Z721⟩,⟨(R u99 Z1801 99),(R Z6104 u74 74),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R (R Z2677 u114 114) u120 120),Z6951,(R (R Z2677 u114 114) u120 120),(R (R Z2677 u114 114) u120 120)⟩,Z4850⟩,⟨⟨Z1005,(R Z5562 u120 120),Z1005,Z1005⟩,⟨(R u55 Z1993 55),Z6324,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z3009,(R Z7209 u74 74),Z3009,Z3009⟩,Z4969⟩⟩,⟨⟨⟨Z320,(R Z5101 u127 127),Z320,Z320⟩,⟨Z1360,(R Z5782 u127 127),Z1360,Z1360⟩,⟨(R u112 Z2269 112),(R (R Z6714 u68 68) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3395,Z7500,Z3395,Z3395⟩⟩,⟨⟨Z590,(R Z5266 u126 126),Z590,Z590⟩,⟨(R u32 Z1575 32),(R (R Z5962 u68 68) u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2411 48),(R Z6817 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3859⟩,⟨⟨Z761,(R Z5453 u127 127),Z761,Z761⟩,⟨(R u99 Z1852 99),Z6164,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2770,(R Z7045 u74 74),Z2770,Z2770⟩,(R (R Z4900 u120 120) u127 127)⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R Z5582 u120 120) u126 126),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6363,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3054,(R Z7252 u74 74),Z3054,Z3054⟩,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5018,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5682,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z2146,Z6422,Z2146,Z2146⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7307,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z353,(R Z5163 u126 126),Z353,Z353⟩,⟨(R u32 Z1425 32),(R (R Z5816 u126 126) u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2318,(R (R Z6748 u68 68) u74 74),Z2318,Z2318⟩,⟨Z3510,Z7616,Z3510,Z3510⟩⟩,⟨⟨Z652,(R (R Z5309 u120 120) u127 127),Z652,Z652⟩,⟨(R u32 Z1642 32),(R Z6022 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2479 112),(R Z6883 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,(R Z4750 u127 127)⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z5506 u126 126),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1920 u97 97),(R Z6222 u74 74),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2921 113),Z7152,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4930⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5051 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1283 89),(R Z5721 u120 120),(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2189,Z6604,Z2189,Z2189⟩,⟨Z3179,Z7377,Z3179,Z3179⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5195,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u21 Z1475 21),(R Z5853 u120 120),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2345,(R Z6773 u68 68),Z2345,Z2345⟩,⟨Z3616,Z7761,Z3616,Z3616⟩⟩,⟨⟨Z678,Z5374,Z678,Z678⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6052,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2645,(R Z6914 u74 74),Z2645,Z2645⟩,(R Z4795 u120 120)⟩,⟨⟨Z980,Z5544,Z980,Z980⟩,⟨Z1958,Z6292,Z1958,Z1958⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7192 u74 74),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z4946⟩⟩,⟨⟨⟨Z287,Z5068,Z287,Z287⟩,⟨Z1327,(R Z5745 u126 126),Z1327,Z1327⟩,⟨(R u99 Z2235 99),Z6668,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7421,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z557,Z5236,Z557,Z557⟩,⟨(R u32 Z1533 32),(R (R Z5872 u126 126) u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),(R Z6800 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3759⟩,⟨⟨Z736,(R Z5416 u127 127),Z736,Z736⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6114,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u113 Z2713 113),Z6964,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4867 u127 127)⟩,⟨⟨Z1015,Z5567,Z1015,Z1015⟩,⟨(R u99 Z2021 99),Z6338,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7214 u74 74),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z4973⟩⟩,⟨⟨⟨Z330,(R Z5111 u120 120),Z330,Z330⟩,⟨Z1378,(R (R Z5788 u126 126) u127 127),Z1378,Z1378⟩,⟨(R u112 Z2279 112),(R Z6718 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3434,Z7529,Z3434,Z3434⟩⟩,⟨⟨(R Z614 u74 74),Z5280,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1579 32),(R Z5974 u68 68),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2432 112),(R Z6843 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3863⟩,⟨⟨Z773,(R Z5462 u126 126),Z773,Z773⟩,⟨Z1873,(R Z6174 u74 74),Z1873,Z1873⟩,⟨(R (R Z2785 u114 114) u126 126),(R Z7050 u74 74),(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩,Z4904⟩,⟨⟨(R u21 Z1102 21),(R (R Z5586 u126 126) u127 127),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2110,Z6375,Z2110,Z2110⟩,⟨Z3061,(R Z7266 u74 74),Z3061,Z3061⟩,Z4995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z5001 u127 127),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1139,(R Z5642 u127 127),Z1139,Z1139⟩,⟨Z2125,Z6391,Z2125,Z2125⟩,⟨Z3080,(R Z7273 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z336,(R Z5137 u127 127),Z336,Z336⟩,⟨(R u89 Z1388 89),(R Z5801 u127 127),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2287 112),(R Z6728 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3454,Z7545,Z3454,Z3454⟩⟩,⟨⟨Z622,(R Z5288 u120 120),Z622,Z622⟩,⟨(R u96 Z1601 96),(R Z5990 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2461 48),(R Z6858 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3876⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5478,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1899,(R Z6182 u74 74),Z1899,Z1899⟩,⟨(R u55 Z2807 55),Z7082,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z4913⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5030,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),(R Z5697 u127 127),(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,⟨Z2164,Z6444,Z2164,Z2164⟩,⟨(R (R Z3154 u126 126) u127 127),Z7318,(R (R Z3154 u126 126) u127 127),(R (R Z3154 u126 126) u127 127)⟩⟩,⟨⟨Z377,Z5173,Z377,Z377⟩,⟨(R u96 Z1440 96),(R Z5831 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2332,(R (R Z6756 u68 68) u74 74),Z2332,Z2332⟩,⟨Z3530,Z7741,Z3530,Z3530⟩⟩,⟨⟨Z658,Z5332,Z658,Z658⟩,⟨(R u96 Z1648 96),Z6032,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2511 113),Z6895,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4762⟩,⟨⟨Z941,Z5526,Z941,Z941⟩,⟨Z1930,(R Z6232 u74 74),Z1930,Z1930⟩,⟨(R u113 Z2933 113),(R Z7173 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4935 u126 126)⟩⟩,⟨⟨⟨Z247,(R (R Z5056 u126 126) u127 127),Z247,Z247⟩,⟨(R u89 Z1292 89),(R Z5730 u126 126),(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2205,Z6620,Z2205,Z2205⟩,⟨(R u55 Z3222 55),Z7391,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z512,Z5208,Z512,Z512⟩,⟨(R u89 Z1504 89),(R (R Z5859 u120 120) u127 127),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2350 48),(R Z6783 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3654⟩,⟨⟨Z693,(R Z5381 u127 127),Z693,Z693⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6076,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6931,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,(R Z4812 u127 127)⟩,⟨⟨(R Z988 u81 81),Z5553,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1971 u104 104),Z6309,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2993 u114 114) u126 126),(R Z7199 u74 74),(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5077,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u89 Z1335 89),(R Z5750 u126 126),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2249 48),Z6686,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3335,Z7451,Z3335,Z3335⟩⟩,⟨⟨Z562,Z5258,Z562,Z562⟩,⟨(R u96 Z1548 96),Z5934,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2402 48),(R Z6808 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3764⟩,⟨⟨Z741,Z5425,Z741,Z741⟩,⟨Z1818,Z6132,Z1818,Z1818⟩,⟨Z2749,Z6999,Z2749,Z2749⟩,Z4877⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z5573 u120 120),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u48 Z2044 48),Z6348,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3041,(R Z7222 u74 74),Z3041,Z3041⟩,(R Z4978 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z5007,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z5649 u120 120) u127 127),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2134 u97 97),Z6400,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3103,(R Z7282 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z346,(R Z5144 u120 120),Z346,Z346⟩,⟨Z1404,(R Z5809 u126 126),Z1404,Z1404⟩,⟨Z2306,(R Z6734 u68 68),Z2306,Z2306⟩,⟨Z3460,Z7551,Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5298,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R Z1624 u127 127),(R Z6004 u68 68),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2467 48),(R Z6866 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3880⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5487 u127 127),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1906,(R Z6202 u74 74),Z1906,Z1906⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z7089,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩,Z4923⟩⟩,⟨⟨⟨(R u2 Z155 2),(R Z5035 u127 127),(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R u32 Z1209 32),(R Z5702 u120 120),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2179,Z6543,Z2179,Z2179⟩,⟨Z3163,Z7359,Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z5185 u126 126),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u96 Z1450 96),(R Z5835 u126 126),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2338,(R (R Z6761 u68 68) u74 74),Z2338,Z2338⟩,⟨Z3566,Z7747,Z3566,Z3566⟩⟩,⟨⟨Z666,(R Z5339 u127 127),Z666,Z666⟩,⟨(R u96 Z1654 96),Z6040,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2603 113),(R Z6903 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4769⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5533,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1937,Z6256,Z1937,Z1937⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7180 u74 74),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,Z4939⟩⟩,⟨⟨⟨Z263,Z5061,Z263,Z263⟩,⟨(R u89 (R Z1301 u81 81) 89),(R Z5737 u127 127),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u99 Z2223 99),Z6632,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u55 Z3226 55),Z7398,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z531,(R Z5221 u127 127),Z531,Z531⟩,⟨Z1519,(R (R Z5865 u120 120) u127 127),Z1519,Z1519⟩,⟨(R u48 Z2360 48),(R Z6790 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3672⟩,⟨⟨Z705,Z5394,Z705,Z705⟩,⟨(R u99 Z1798 99),Z6096,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨Z2674,Z6943,Z2674,Z2674⟩,(R Z4822 u120 120)⟩,⟨⟨Z995,(R Z5558 u127 127),Z995,Z995⟩,⟨Z1977,Z6320,Z1977,Z1977⟩,⟨Z2999,(R Z7205 u74 74),Z2999,Z2999⟩,Z4966⟩⟩,⟨⟨⟨Z308,Z5093,Z308,Z308⟩,⟨Z1348,Z5765,Z1348,Z1348⟩,⟨(R u48 Z2259 48),Z6710,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3392,Z7493,Z3392,Z3392⟩⟩,⟨⟨Z574,Z5263,Z574,Z574⟩,⟨Z1572,(R Z5956 u68 68),Z1572,Z1572⟩,⟨(R u48 Z2407 48),(R Z6813 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3830⟩,⟨⟨Z747,(R Z5430 u127 127),Z747,Z747⟩,⟨Z1844,Z6148,Z1844,Z1844⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7039 u74 74),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,(R Z4896 u126 126)⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R Z5579 u126 126),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u48 Z2050 48),Z6352,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3048 u127 127),(R Z7249 u74 74),(R Z3048 u127 127),(R Z3048 u127 127)⟩,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5015,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u21 Z1159 21),(R Z5678 u126 126),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2142,Z6412,Z2142,Z2142⟩,⟨Z3109,Z7297,Z3109,Z3109⟩⟩,⟨⟨Z350,Z5152,Z350,Z350⟩,⟨(R u32 Z1414 32),(R (R Z5813 u120 120) u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2313,(R Z6742 u68 68),Z2313,Z2313⟩,⟨Z3465,Z7606,Z3465,Z3465⟩⟩,⟨⟨Z648,(R Z5306 u127 127),Z648,Z648⟩,⟨(R u32 Z1633 32),(R Z6012 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2475 112),(R Z6875 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4734⟩,⟨⟨(R u2 Z895 2),(R Z5503 u120 120),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1917,(R Z6210 u74 74),Z1917,Z1917⟩,⟨(R u55 Z2846 55),Z7131,(R u55 Z2846 55),(R u55 Z2846 55)⟩,Z4927⟩⟩,⟨⟨⟨Z161,(R Z5046 u127 127),Z161,Z161⟩,⟨(R u32 Z1219 32),(R (R Z5707 u126 126) u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2186 u74 74),Z6560,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3167,Z7374,Z3167,Z3167⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5189 u120 120) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1457 96),(R (R Z5849 u120 120) u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2342,(R Z6766 u68 68),Z2342,Z2342⟩,⟨Z3595,Z7752,Z3595,Z3595⟩⟩,⟨⟨Z670,Z5368,Z670,Z670⟩,⟨Z1723,Z6046,Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R Z6910 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4779⟩,⟨⟨Z970,(R Z5540 u126 126),Z970,Z970⟩,⟨Z1955,Z6284,Z1955,Z1955⟩,⟨Z2962,(R Z7187 u74 74),Z2962,Z2962⟩,Z4943⟩⟩,⟨⟨⟨Z281,Z5065,Z281,Z281⟩,⟨(R u89 (R Z1306 u81 81) 89),(R Z5742 u127 127),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u99 Z2229 99),Z6652,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3264,Z7405,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5230,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1530 32),(R (R Z5869 u120 120) u126 126),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2364 48),(R Z6796 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3710⟩,⟨⟨(R Z723 u74 74),(R (R Z5413 u120 120) u126 126),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u99 Z1808 99),Z6108,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2678 u114 114),Z6952,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z4854⟩,⟨⟨Z1009,Z5563,Z1009,Z1009⟩,⟨(R u55 Z1997 55),Z6328,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z3018,(R Z7210 u74 74),Z3018,Z3018⟩,Z4970⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5106,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1369,(R (R Z5784 u120 120) u126 126),Z1369,Z1369⟩,⟨(R u112 Z2273 112),(R Z6715 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3397,Z7523,Z3397,Z3397⟩⟩,⟨⟨Z591,(R Z5267 u127 127),Z591,Z591⟩,⟨(R u32 Z1576 32),(R (R Z5964 u68 68) u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2428 112),(R Z6840 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3860⟩,⟨⟨Z766,Z5455,Z766,Z766⟩,⟨Z1858,Z6168,Z1858,Z1858⟩,⟨(R (R (R Z2781 u114 114) u120 120) u126 126),(R Z7046 u74 74),(R (R (R Z2781 u114 114) u120 120) u126 126),(R (R (R Z2781 u114 114) u120 120) u126 126)⟩,(R Z4901 u126 126)⟩,⟨⟨Z1095,(R (R Z5583 u120 120) u127 127),Z1095,Z1095⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6364,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3055,(R Z7254 u74 74),Z3055,Z3055⟩,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z5019 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5684,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z2156,Z6424,Z2156,Z2156⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7312,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z354,(R Z5164 u127 127),Z354,Z354⟩,⟨(R u32 Z1426 32),Z5825,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2326,(R (R Z6749 u68 68) u74 74),Z2326,Z2326⟩,⟨Z3514,Z7618,Z3514,Z3514⟩⟩,⟨⟨Z653,(R (R Z5312 u126 126) u127 127),Z653,Z653⟩,⟨(R u96 Z1643 96),(R Z6026 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2480 112),(R Z6884 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4751⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z5508 u126 126) u127 127),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1922 u97 97),(R Z6224 u74 74),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2924 113),Z7153,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4931⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5052 u120 120) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1284 89),(R Z5723 u126 126),(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2192,Z6606,Z2192,Z2192⟩,⟨Z3180,Z7378,Z3180,Z3180⟩⟩,⟨⟨Z471,Z5196,Z471,Z471⟩,⟨(R u21 Z1481 21),(R Z5855 u126 126),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2346,(R Z6774 u68 68),Z2346,Z2346⟩,⟨Z3617,Z7766,Z3617,Z3617⟩⟩,⟨⟨Z679,Z5375,Z679,Z679⟩,⟨Z1749,Z6062,Z1749,Z1749⟩,⟨Z2646,(R Z6915 u74 74),Z2646,Z2646⟩,Z4799⟩,⟨⟨(R Z983 u81 81),(R Z5547 u120 120),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1959,Z6294,Z1959,Z1959⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7194 u74 74),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z4947⟩⟩,⟨⟨⟨Z289,(R Z5069 u120 120),Z289,Z289⟩,⟨(R Z1328 u25 25),(R Z5746 u127 127),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2238,Z6670,Z2238,Z2238⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7445,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z558,Z5242,Z558,Z558⟩,⟨(R u32 Z1534 32),Z5895,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R Z6801 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3760⟩,⟨⟨Z737,(R (R Z5417 u126 126) u127 127),Z737,Z737⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6116,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u113 Z2724 113),Z6965,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4868⟩,⟨⟨Z1017,(R Z5568 u120 120),Z1017,Z1017⟩,⟨(R (R Z2027 u104 104) u119 119),Z6340,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7217 u74 74),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z4974⟩⟩,⟨⟨⟨Z332,(R Z5114 u127 127),Z332,Z332⟩,⟨Z1379,Z5791,Z1379,Z1379⟩,⟨(R u112 Z2280 112),(R Z6721 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3437,Z7530,Z3437,Z3437⟩⟩,⟨⟨(R Z616 u68 68),(R Z5281 u120 120),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1581 32),(R Z5976 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2434 112),(R Z6845 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3864⟩,⟨⟨Z774,(R Z5463 u127 127),Z774,Z774⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6175 u74 74),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2786 u114 114) u120 120) u126 126),(R Z7051 u74 74),(R (R (R Z2786 u114 114) u120 120) u126 126),(R (R (R Z2786 u114 114) u120 120) u126 126)⟩,Z4905⟩,⟨⟨(R u21 Z1104 21),(R Z5597 u127 127),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2113,Z6377,Z2113,Z2113⟩,⟨Z3066,(R Z7269 u74 74),Z3066,Z3066⟩,Z4996⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29913 ok29913)
