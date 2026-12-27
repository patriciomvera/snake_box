import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35055 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342703) (lf 90117) (lf 90117)) (node (lf 11879702701) (lf 7896107275837910876200) (lf 11879702701) (lf 11879702701)) (node (lf 999912930287337614) (lf 1157559255659610148) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1675405039931916340) (lf 945853783786012694) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 927837191354318991) (lf 878304192522305566) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015642841255) (lf 8043699252721969889338) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568621101254) (lf 1108000967859552338) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1702429936701104186) (lf 9224263834251578359834) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 103914386186381) (lf 1117009263874179107) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091067) (lf 9372063002007264231514) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 9076599801972504543244) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 801732000385220646) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174565) (lf 8043537106642709839900) (lf 31338833174565) (lf 31338833174565)) (node (lf 179226167279687) (lf 141303754113142) (lf 179226167279687) (lf 179226167279687)) (node (lf 1908841) (lf 97866065215538) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 1098987168515063878) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11342585991) (lf 3408249) (lf 11342585991) (lf 11342585991)) (node (lf 102816619602099) (lf 9371864818334892130348) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948557) (lf 141298385125414) (lf 16174948557) (lf 16174948557)) (node (lf 9298262528114529304756) (lf 1098989367538040854) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295670941) (lf 1080958476085461027) (lf 14295670941) (lf 14295670941)) (node (lf 8120639541) (lf 9371864833728054919240) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 1126035157578367094) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366109) (lf 1098962979259252762) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140627843104910) (lf 1144046255204073507) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341871) (lf 747674506507853836) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 9224317869750525509644) (lf 17114587355) (lf 17114587355)) (node (lf 3490073) (lf 9224281855247157641254) (lf 3490073) (lf 3490073))) (node (node (lf 128104984289445) (lf 9150566931048665137180) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532535098593321030) (lf 141300800765974) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 132506789159081) (lf 1126010967047487562) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342663) (lf 1126035154961088620) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033385995) (lf 3441021) (lf 5033385995) (lf 5033385995)) (node (lf 11363716797751741530148) (lf 9298276001523035996206) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1744981) (lf 1157552659529269298) (lf 1744981) (lf 1744981)) (node (lf 140204310421719) (lf 6125057707475405668378) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10330573028833030774806) (lf 918834384642424867) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 67624193450011) (lf 9371909871923351961676) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733439179) (lf 747674506507763724) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186634616894) (lf 7453286336677250744356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29139809902597) (lf 7896026197850478526480) (lf 29139809902597) (lf 29139809902597)) (node (lf 96718788214909369626001440) (lf 10805690390) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827025) (lf 801725405597155354) (lf 1827025) (lf 1827025)) (node (lf 3162407) (lf 891810590002561074) (lf 3162407) (lf 3162407))) (node (node (lf 59927477723173) (lf 9371765731446508404766) (lf 59927477723173) (lf 59927477723173)) (node (lf 113263389532354) (lf 1157516374034399258) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523751503) (lf 738675003700232214) (lf 8523751503) (lf 8523751503)) (lf 3424597))) (node (node (node (lf 112161729937549) (lf 1116971880478433296) (lf 112161729937549) (lf 112161729937549)) (node (lf 9002857885867424759972) (lf 7896134305132256542774) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641470487) (lf 1157560357452955718) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775456473) (lf 9002758790178584969242) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120409073885339) (lf 927853678659469347) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001260109979) (lf 9298276019115222040654) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 7453223273088327909388) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 9002920925262728740900) (lf 3162371) (lf 3162371))) (node (node (lf 1324083581899038754) (lf 8043618169236979400728) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 9445588753034933305504) (lf 111060204470305) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1876163) (lf 1098968478562287652) (lf 1876163) (lf 1876163)) (node (lf 3195187) (lf 9003056040948131495986) (lf 3195187) (lf 3195187))) (node (node (lf 12819226791) (lf 9150566932148176764958) (lf 12819226791) (lf 12819226791)) (node (lf 120960038027404) (lf 1107974029354909722) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846332147) (lf 1044925280483049494) (lf 16846332147) (lf 16846332147)) (lf 3260771)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 11879686313) (lf 8855364989270316662824) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 801732003941990438) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028053) (lf 1107983372787269654) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10035389090458612408332) (lf 981871586225446942) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 855785096552530086) (lf 9150512904345811009594) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 5973401625) (lf 141302814310504) (lf 5973401625) (lf 5973401625)) (node (lf 139105067032763) (lf 9002920919765170602010) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8117414157133615939724) (lf 981902379597906006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 9372081028500401651824) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 891789699281633292) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 7453376409769309945894) (lf 3408145) (lf 3408145))) (node (node (lf 10920940892388331929636) (lf 7896026204447548293148) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 127008023060679) (lf 141304022548602) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 909835985910054982) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 9224471024023693590598) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490266247) (lf 3506553) (lf 13490266247) (lf 13490266247)) (node (lf 1089973376620331187) (lf 9372080991117006307372) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948497) (lf 1157560355305472038) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 115455969345558) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14228553880) (lf 918829986595848227) (lf 14228553880) (lf 14228553880)) (node (lf 12416639157) (lf 9298086864632337252424) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 738668413609869324) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672121417788) (lf 9224470999834437779482) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270365) (lf 1144052852273938467) (lf 270365) (lf 270365)) (node (lf 12819325087) (lf 891801246301208588) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 91268994875414) (lf 14967038111) (lf 14967038111)) (node (lf 3293467) (lf 9076743931454231822374) (lf 3293467) (lf 3293467))) (node (node (lf 15637815465) (lf 9372080982320913285148) (lf 15637815465) (lf 15637815465)) (node (lf 1044953874766045382) (lf 141302814277654) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8855486620552901755048) (lf 1108000966584483922) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244363))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915996995749) (lf 8043618184630142189620) (lf 103915996995749) (lf 103915996995749)) (node (lf 7852466261) (lf 1157562555134066738) (lf 7852466261) (lf 7852466261)) (node (lf 9372063017957968363702) (lf 7748371185964799000602) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14564139161) (lf 963877534855512118) (lf 14564139161) (lf 14564139161)) (node (lf 12685107379) (lf 9372062994310682837068) (lf 12685107379) (lf 12685107379)) (node (lf 121510733373595) (lf 945832893064855564) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445881521099733975230) (lf 9002812838871671652388) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10773132750418740527108) (lf 9371927853336512643088) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564833) (lf 90169483231265) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 1044919785475604506) (lf 1810641) (lf 1810641)) (node (lf 3326247) (lf 7748542335944778924082) (lf 3326247) (lf 3326247))) (node (node (lf 11879686285) (lf 7822257243650597011486) (lf 11879686285) (lf 11879686285)) (node (lf 7315497035) (lf 1157533966220705818) (lf 7315497035) (lf 7315497035)) (node (lf 201219084517454) (lf 909811792090447894) (lf 201219084517454) (lf 201219084517454)) (lf 3490139))) (node (node (node (lf 87420906365063) (lf 878288799225069596) (lf 87420906365063) (lf 87420906365063)) (node (lf 34638307680279) (lf 9371873831031705026614) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641372183) (lf 1157540566511796298) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905641238713) (lf 7453286331179692605466) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 981886983952629915) (lf 1117004865827602467) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124077) (lf 8855419057754612645974) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956382669815962) (lf 7453232280287582666764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227907) (lf 945846088949710884) (lf 3227907) (lf 3227907))) (node (node (lf 96218610196615) (lf 6346391615862070296604) (lf 96218610196615) (lf 96218610196615)) (node (lf 5704884297) (lf 115458251046945) (lf 5704884297) (lf 5704884297)) (node (lf 133056343867586) (lf 891803995214495782) (lf 133056343867586) (lf 133056343867586)) (node (lf 3326259) (lf 7748542346939895201862) (lf 3326259) (lf 3326259))) (node (node (lf 855780697969049742) (lf 9372026940224896368670) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302214727) (lf 747687700647411745) (lf 5302214727) (lf 5302214727)) (node (lf 16577880275) (lf 1125990074983677974) (lf 16577880275) (lf 16577880275)) (lf 3211625)))) (node (node (node (node (lf 303109) (lf 3309941) (lf 303109) (lf 303109)) (node (lf 16174686377) (lf 9150548923247225389096) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 1157533967026012198) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 1044943972181000214) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11879456911) (lf 918826688060915747) (lf 11879456911) (lf 11879456911)) (node (lf 1107989974287311014) (lf 9298122885732774887482) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901705) (lf 1157562558757945448) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513274) (lf 945840591391571994) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 52231030431771) (lf 1144031966183538774) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341815) (lf 141303619682337) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 7748542315054057996300) (lf 6376087631) (lf 6376087631)) (node (lf 3522833) (lf 9002902911963730853926) (lf 3522833) (lf 3522833))) (node (node (lf 11342766245) (lf 7896044218846057807900) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 141298250317846) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621361843598065704) (lf 1098987170259959878) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3260741) (lf 9224317903835385970762) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13490266265) (lf 3195259) (lf 13490266265) (lf 13490266265)) (node (lf 1482805) (lf 8043618181331607306286) (lf 1482805) (lf 1482805)) (node (lf 185823237144659) (lf 891810593559330866) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684415537923153974) (lf 1099005860212703254) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 47832447000599) (lf 1080959575597105187) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622761) (lf 9298122893429356281928) (lf 12416622761) (lf 12416622761)) (node (lf 67626341195859) (lf 909805199450259468) (lf 67626341195859) (lf 67626341195859)) (node (lf 1153060609606975676) (lf 7453232293481722200100) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319069) (lf 8043483056850111528976) (lf 1319069) (lf 1319069)) (node (lf 17114325175) (lf 1044923633632083980) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 115458251046934) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 1098969576329019430) (lf 3490077) (lf 3490077))) (node (node (lf 12483674284) (lf 8043555122140730982430) (lf 12483674284) (lf 12483674284)) (node (lf 50032947060747) (lf 141303619682326) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930637) (lf 1108013061212389480) (lf 68727060930637) (lf 68727060930637)) (lf 3359055))) (node (node (node (lf 81000834017446539126980612) (lf 107212852977692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16443154611) (lf 9372026952319524274228) (lf 16443154611) (lf 16443154611)) (node (lf 134705007206611) (lf 1157536168196784198) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372058511608756486326) (lf 9076536759274302636058) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 32437539397643) (lf 1144014369366392867) (lf 32437539397643) (lf 32437539397643)) (node (lf 16845873339) (lf 9150548944137946316878) (lf 16845873339) (lf 16845873339)) (node (lf 138003676356811) (lf 1107962482066112524) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 7748524313849688014884) (lf 1056895) (lf 1056895))) (node (node (lf 125906229502117) (lf 5829873772398985314328) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548449) (lf 91270270795814) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 1125984578768420890) (lf 2105561) (lf 2105561)) (node (lf 3506473) (lf 9076707909254282559538) (lf 3506473) (lf 3506473))) (node (node (lf 97318390243469) (lf 9150422816960100646942) (lf 97318390243469) (lf 97318390243469)) (node (lf 7315628109) (lf 1157536165243994138) (lf 7315628109) (lf 7315628109)) (node (lf 1974385) (lf 1098962979258581014) (lf 1974385) (lf 1974385)) (lf 3440993))) (node (node (node (lf 113811198713999) (lf 954848888546943004) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638307581975) (lf 8855401025763917086774) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 1157559258209747018) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302006923448) (lf 9076599809669085937690) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 33537051025421) (lf 963883575726948387) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074909) (lf 9150666042126304673878) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 9002758782482003574796) (lf 6241869853) (lf 6241869853)) (node (lf 3293443) (lf 9003056033251550101540) (lf 3293443) (lf 3293443))) (node (node (lf 127005875298439) (lf 7379409283991684235292) (lf 127005875298439) (lf 127005875298439)) (node (lf 178126521466952) (lf 141302814589032) (lf 178126521466952) (lf 178126521466952)) (node (lf 134155989721252) (lf 91268995448870) (lf 134155989721252) (lf 134155989721252)) (node (lf 3408183) (lf 9076707920249398837318) (lf 3408183) (lf 3408183))) (node (node (lf 3288719377) (lf 9150404808059149271080) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 801730904430362660) (lf 114912858300559) (lf 114912858300559)) (node (lf 16309182643) (lf 945847186716147734) (lf 16309182643) (lf 16309182643)) (lf 3309933)))) (node (node (node (node (lf 11208351879) (lf 3277175) (lf 11208351879) (lf 11208351879)) (node (lf 11289668611578937106466) (lf 9372026945722454507560) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14027448521) (lf 1157540564095877158) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618513108) (lf 1126008766681628694) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7674638256168252850316) (lf 918828887084204067) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655849) (lf 9298140900131284402234) (lf 3825655849) (lf 3825655849)) (node (lf 14564384969) (lf 137449758998636) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 1044919783193903130) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 1144034160575987747) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309039) (lf 141296639590412) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 9224281840953506480140) (lf 8523604047) (lf 8523604047)) (node (lf 3326231) (lf 8560199068592405823526) (lf 3326231) (lf 3326231))) (node (node (lf 12416524455) (lf 9297996768450533867548) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 141299189956630) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 1044946173754671178) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211591) (lf 1126010965705195594) (lf 3211591) (lf 3211591)))) (node (node (node (lf 109962438312070) (lf 3309947) (lf 109962438312070) (lf 109962438312070)) (node (lf 64325524299813) (lf 8043708253324154880046) (lf 64325524299813) (lf 64325524299813)) (node (lf 8929206034056162730178) (lf 1157536166854606898) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775538391) (lf 137447141638166) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1252047979033067543) (lf 963869282075574307) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622825) (lf 9372026963314640552008) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 1098956383800164364) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 9002758795676143108132) (lf 2089087) (lf 2089087))) (node (node (lf 319523) (lf 8855148803294062952464) (lf 319523) (lf 319523)) (node (lf 9371806279240076607646) (lf 1098966829160628236) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 729121) (lf 135249460641814) (lf 729121) (lf 729121)) (node (lf 3195173) (lf 9224471006431507546150) (lf 3195173) (lf 3195173))) (node (node (lf 1523886) (lf 8043591150937750011934) (lf 1523886) (lf 1523886)) (node (lf 1486237360156401674) (lf 141304022384662) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1639378441600868428) (lf 137448483930220) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3277139))) (node (node (node (lf 112711552868493) (lf 810727101253836816) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058213) (lf 9150485880549023481910) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 108862456561734) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 7453232287984164061210) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738740763) (lf 1080966172666970147) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325083) (lf 9150566958536455831630) (lf 12819325083) (lf 12819325083)) (node (lf 120410684874907) (lf 7453178237092054122508) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105599) (lf 9076689887159191650340) (lf 2105599) (lf 2105599))) (node (node (lf 125356406538405) (lf 6862900447727854010392) (lf 125356406538405) (lf 125356406538405)) (node (lf 2105529) (lf 97867340562482) (lf 2105529) (lf 2105529)) (node (lf 9445732885817342951584) (lf 909817294212382756) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440943) (lf 9002956961756329164850) (lf 3440943) (lf 3440943))) (node (node (lf 4228243495) (lf 8043699237328807100446) (lf 4228243495) (lf 4228243495)) (node (lf 120960239378634) (lf 1157552657918656538) (lf 120960239378634) (lf 120960239378634)) (node (lf 140753663492304) (lf 801730896981164054) (lf 140753663492304) (lf 140753663492304)) (lf 3539297))) (node (node (node (lf 113811198828687) (lf 1116978477548199964) (lf 113811198828687) (lf 113811198828687)) (node (lf 93696104730989123407757334) (lf 9372062982216054931510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 1044950569250865185) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979451) (lf 8560181047596826542106) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10478164998020239958028) (lf 1080977167783411747) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8389107741) (lf 9372081014206750490710) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 7453286323483111211020) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 7305712385186817523750) (lf 3416479) (lf 3416479))) (node (node (lf 1035927981128999046) (lf 8855148809891132719132) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1630279) (lf 17248141420) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 891810592284262450) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 9224317901636362715206) (lf 3506491) (lf 3506491))) (node (node (lf 7583703085) (lf 8043618178033072422952) (lf 7583703085) (lf 7583703085)) (node (lf 999913480378728646) (lf 1157540563961659428) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 66528305913909) (lf 1107976775717404694) (lf 66528305913909) (lf 66528305913909)) (lf 3244399))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 286725) (lf 286725)) (node (lf 11879702697) (lf 9371846801737359360040) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 1157560355171254308) (lf 5436465229) (lf 5436465229)) (node (lf 1675407238955171892) (lf 1044932977064558614) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 927837191354310790) (lf 918821190502735902) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135802505322675) (lf 9371864826031473524794) (lf 135802505322675) (lf 135802505322675)) (node (lf 1108007568553951430) (lf 1157560358258262098) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13946306041455445753914) (lf 7748542322750639390746) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 121506572230797) (lf 1135023662652096547) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058221) (lf 9372081016405773746266) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 7453376395475658784780) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 9002812839971183280166) (lf 3178765) (lf 3178765))) (node (node (lf 57727112241189) (lf 8043555121041219354652) (lf 57727112241189) (lf 57727112241189)) (node (lf 179226167328839) (lf 137448483930145) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642313) (lf 1098976175143682098) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 1107994367904022598) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13490069639) (lf 3424633) (lf 13490069639) (lf 13490069639)) (node (lf 133603213615283) (lf 9372026947921477763116) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027432081) (lf 1098969579348983846) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040562678857908) (lf 1107996566926999574) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12080873624) (lf 1116987273641295907) (lf 12080873624) (lf 12080873624)) (node (lf 3825541145) (lf 8043708267617806041160) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 1157562559697469558) (lf 14564368537) (lf 14564368537)) (node (lf 68727329366077) (lf 1107970178648211482) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 999903581619609742) (lf 1144046259834699888) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341855) (lf 747686058225090572) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 9076842996352382992396) (lf 14967070879) (lf 14967070879)) (node (lf 3522841) (lf 8560235097389424853030) (lf 3522841) (lf 3522841))) (node (node (lf 12416524453) (lf 9298140883638609985564) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 115459526115350) (lf 15638012103) (lf 15638012103)) (node (lf 136904835670185) (lf 1044950571801182290) (lf 136904835670185) (lf 136904835670185)) (lf 3457353))) (node (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966136868) (lf 9372062977818008420398) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973385299) (lf 141299190431794) (lf 5973385299) (lf 5973385299)) (node (lf 140204310323415) (lf 6567779565245240213530) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1261056277933719577) (lf 918841538581725238) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 67623924949019) (lf 9371927886321861476428) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139091) (lf 801717702841516044) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889919) (lf 7748434241857140441124) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10773132750418941878306) (lf 9371765723749927010320) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1564861) (lf 17248141334) (lf 1564861) (lf 1564861)) (node (lf 2105567) (lf 891797398144729114) (lf 2105567) (lf 2105567)) (node (lf 3211559) (lf 9002902918560800620594) (lf 3211559) (lf 3211559))) (node (node (lf 59926403915789) (lf 7379535385880762466334) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860459299010) (lf 801729254693158938) (lf 119860459299010) (lf 119860459299010)) (node (lf 8523751471) (lf 747682203089190934) (lf 8523751471) (lf 8523751471)) (lf 3359063))) (node (node (node (lf 918828892453732493) (lf 1134986279256350736) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1499191) (lf 8855364996966898057270) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 1126008769299300422) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775456441) (lf 9076545766473557393434) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120409073901723) (lf 963882476215304227) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845856923) (lf 9372062995410194464846) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029675162) (lf 7748371178268217606156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 9076707901557701165092) (lf 3187075) (lf 3187075))) (node (node (lf 1324087979945549858) (lf 8043699234030272217112) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1630403) (lf 111061480095818) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1107975677817045028) (lf 1990887) (lf 1990887)) (node (lf 3227955) (lf 1107983372787744818) (lf 3227955) (lf 3227955))) (node (node (lf 11745419407) (lf 9298140884738121613342) (lf 11745419407) (lf 11745419407)) (node (lf 120960239378572) (lf 1157560354500165658) (lf 120960239378572) (lf 120960239378572)) (node (lf 16443662547) (lf 90167201529878) (lf 16443662547) (lf 16443662547)) (lf 3309923)))) (node (node (node (node (lf 1589382) (lf 3178869) (lf 1589382) (lf 1589382)) (node (lf 11879686289) (lf 9150512894450206359592) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 801732001794506790) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028021) (lf 1125997771565187094) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1225023082331373585) (lf 981891931754414110) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 9076653869361651925158) (lf 8043735281518988918842) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 1157559260223012968) (lf 5973385289) (lf 5973385289)) (node (lf 140204578660539) (lf 9076707896060143026202) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1302559) (lf 1080981565829988387) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 9372081032898448162936) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 9002902897670079692812) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 7748524314949199642662) (lf 3440913) (lf 3440913))) (node (node (lf 10920940896786848227366) (lf 8043600157037493141532) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 127008023109831) (lf 88521021014038) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361844068098120) (lf 945864782929084486) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3178821) (lf 9224480031222948347974) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11342651537) (lf 3539321) (lf 11342651537) (lf 11342651537)) (node (lf 133053122248883) (lf 7896026214343152943150) (lf 133053122248883) (lf 133053122248883)) (node (lf 1728595) (lf 1125991177113255974) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 1108000964973576214) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14228553884) (lf 927837185984806947) (lf 14228553884) (lf 14228553884)) (node (lf 12416639145) (lf 8043744296414825070664) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 747675612864626700) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 9224480007033692536858) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270361) (lf 1144052856904466556) (lf 270361) (lf 270361)) (node (lf 17114325179) (lf 909815644810723340) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 97866064740374) (lf 17114587343) (lf 17114587343)) (node (lf 3391773) (lf 9224317884044176670758) (lf 3391773) (lf 3391773))) (node (node (lf 15637881001) (lf 6862945487022662680606) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 10805411862) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 1126015365093998674) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260747))) (node (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685058227) (lf 9371864822732938641460) (lf 12685058227) (lf 12685058227)) (node (lf 7852499029) (lf 909835981346619425) (lf 7852499029) (lf 7852499029)) (node (lf 9372063017957968232630) (lf 8560027925209495666714) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1269787) (lf 981884780365135907) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 9372081008709192351820) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139035) (lf 1044912086343401484) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153061709118423230) (lf 9076599815166644076580) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 99517413531813) (lf 9372026932528314974224) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105535) (lf 90170759168036) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 84671925682202) (lf 2105565) (lf 2105565)) (node (lf 3408169) (lf 8560199075189475590194) (lf 3408169) (lf 3408169))) (node (node (lf 12684992677) (lf 7896044219945569435678) (lf 12684992677) (lf 12684992677)) (node (lf 5167996941) (lf 909811792090505242) (lf 5167996941) (lf 5167996941)) (node (lf 201219084517422) (lf 945840589646282774) (lf 201219084517422) (lf 201219084517422)) (lf 3318163))) (node (node (node (lf 96216999387271) (lf 810733698323603484) (lf 96216999387271) (lf 96216999387271)) (node (lf 30239992635415) (lf 7896161326730020814902) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 1157552661139882058) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812360920) (lf 7748434236359582302234) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 119859250954395) (lf 1135019264605519907) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094124061) (lf 9150566962934502342742) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 7748380185467472363532) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 9076743930354720194596) (lf 3252619) (lf 3252619))) (node (node (lf 127005338443943) (lf 6641539521041959993372) (lf 127005338443943) (lf 127005338443943)) (node (lf 5167980549) (lf 115459526606930) (lf 5167980549) (lf 5167980549)) (node (lf 16443580645) (lf 909818393724010534) (lf 16443580645) (lf 16443580645)) (node (lf 3391797) (lf 8560199086184591867974) (lf 3391797) (lf 3391797))) (node (node (lf 1450033) (lf 9372080983420424912926) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 747687708901818404) (lf 6375989319) (lf 6375989319)) (node (lf 16577880243) (lf 801731996492808214) (lf 16577880243) (lf 16577880243)) (lf 3178861)))) (node (node (node (node (lf 1171591) (lf 3342709) (lf 1171591) (lf 1171591)) (node (lf 16174686353) (lf 9371909852132142661672) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 909818394999078950) (lf 5436416017) (lf 5436416017)) (node (lf 139104664461525) (lf 108858899480598) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14026940559) (lf 963862685005709347) (lf 14026940559) (lf 14026940559)) (node (lf 1107989974220161190) (lf 9371909862027747311674) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973286937) (lf 141303619682412) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663316666) (lf 9002956948562189631514) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52231030431767) (lf 1080983764853276707) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228341807) (lf 88520216641548) (lf 4228341807) (lf 4228341807)) (node (lf 8523604059) (lf 8560199054298754662412) (lf 8523604059) (lf 8523604059)) (node (lf 3211543) (lf 9076689888258703278118) (lf 3211543) (lf 3211543))) (node (node (lf 128104447402149) (lf 8043618171436002656284) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 91270269943830) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915945) (lf 1107994369514717254) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293509) (lf 9003056054142271029322) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92369178460294) (lf 3219847) (lf 92369178460294) (lf 92369178460294)) (node (lf 33538661834789) (lf 9297996778346138517550) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823505580115) (lf 891810591411847218) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684412239320891446) (lf 1108013059601661974) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 47832447049751) (lf 1135002771930857507) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622745) (lf 9371909869724328706120) (lf 12416622745) (lf 12416622745)) (node (lf 52232909905947) (lf 945833996469288972) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445872513900345000124) (lf 7748380198661611896868) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319065) (lf 6862900443329807499280) (lf 1319065) (lf 1319065)) (node (lf 12819226783) (lf 1157552656979132428) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 127552879132694) (lf 761945) (lf 761945)) (node (lf 3359007) (lf 1107976775717978150) (lf 3359007) (lf 3359007))) (node (node (lf 12483674284) (lf 6862972508620426952734) (lf 12483674284) (lf 12483674284)) (node (lf 50033081278475) (lf 135250735710230) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930605) (lf 1126027459721904232) (lf 68727060930605) (lf 68727060930605)) (lf 3162451))) (node (node (node (lf 81000834017453136196747268) (lf 112163272884259) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416622757) (lf 8043618185729653817398) (lf 12416622757) (lf 12416622757)) (node (lf 14832804051) (lf 945864784204152902) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 9224110711864247484442) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 1144021519950659638) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001394393243) (lf 9298122896727891165262) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245001371) (lf 1125976880844029964) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056893) (lf 8560181053094384680996) (lf 1056893) (lf 1056893))) (node (node (lf 98967590600869) (lf 6715317487938654404632) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105533) (lf 91268995620902) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 747687707626749988) (lf 1777825) (lf 1777825)) (node (lf 3440941) (lf 9224281861844227407922) (lf 3440941) (lf 3440941))) (node (node (lf 103915460010125) (lf 9297996769550045495326) (lf 103915460010125) (lf 103915460010125)) (node (lf 7315496973) (lf 945844442769276954) (lf 7315496973) (lf 7315496973)) (node (lf 7584194665) (lf 1107970178647539734) (lf 7584194665) (lf 7584194665)) (lf 3473761))) (node (node (node (lf 96217938911367) (lf 981870486713819164) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 9371909859828724056118) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 1157560357721391178) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854496202495295672) (lf 9224173762259030786074) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 51129237069837) (lf 963883583041880142) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107765) (lf 9372026971011221946454) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 9076545758776975998988) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 9076843009546522525732) (lf 3318163) (lf 3318163))) (node (node (lf 819750800968704134) (lf 7822131141761518780444) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 178125984563204) (lf 9530343457) (lf 178125984563204) (lf 178125984563204)) (node (lf 16577798375) (lf 1098969578073915430) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 9224281872839343685702) (lf 3424567) (lf 3424567))) (node (node (lf 7583703087) (lf 9371765736944066543656) (lf 7583703087) (lf 7583703087)) (node (lf 122609439695047) (lf 1157522971775352868) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 1044926379994693654) (lf 2007157) (lf 2007157)) (lf 3342701)))) (node (node (node (node (lf 13355835527) (lf 3309943) (lf 13355835527) (lf 13355835527)) (node (lf 1378131176279400482) (lf 9372062974519473537064) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16174948559) (lf 1044926383820439590) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618513076) (lf 945866977925742614) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147990681) (lf 927836086473162787) (lf 12147990681) (lf 12147990681)) (node (lf 3825655833) (lf 9371927876426256826426) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 141304022384748) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084845) (lf 9003056027753991962650) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 855771900802187406) (lf 1144034165206794330) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4228309023) (lf 725164211797442572) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 8560235083095773691916) (lf 8523603999) (lf 8523603999)) (node (lf 3408153) (lf 909818391442309158) (lf 3408153) (lf 3408153))) (node (node (lf 128105521160359) (lf 9371783744745506291740) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436416071) (lf 108862456250390) (lf 5436416071) (lf 5436416071)) (node (lf 128108474212521) (lf 111060204748874) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227975) (lf 9224471026222716846154) (lf 3227975) (lf 3227975)))) (node (node (node (lf 109962438312080) (lf 3342715) (lf 109962438312080) (lf 109962438312080)) (node (lf 11363464596172608782372) (lf 9150548926545760272430) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1089988771796639938) (lf 945853789087875122) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140204444672215) (lf 1108019656671526934) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1252047979033116695) (lf 981883680853491747) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622809) (lf 9372062992111659581512) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 1107963583054921740) (lf 67626072694811) (lf 67626072694811)) (node (lf 8523833463) (lf 9076545771971115532324) (lf 8523833463) (lf 8523833463))) (node (node (lf 417827) (lf 9297870661063897497616) (lf 417827) (lf 417827)) (node (lf 516153) (lf 1157559254048997388) (lf 516153) (lf 516153)) (node (lf 106390194915959185433296928) (lf 137448483930134) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227941) (lf 7453376416366379712562) (lf 3227941) (lf 3227941))) (node (node (lf 1417261) (lf 6863008537417445982238) (lf 1417261) (lf 1417261)) (node (lf 1486237360290619402) (lf 738678859909857306) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1639378441600868396) (lf 1108019658282156148) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3293523))) (node (node (node (lf 112711552966797) (lf 918813493921341456) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859460773) (lf 9371846809433940754486) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587159) (lf 141300532609094) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445145505848) (lf 7748380193164053757978) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50031738707979) (lf 1135009369000722467) (lf 50031738707979) (lf 50031738707979)) (node (lf 16845889723) (lf 9371927887421373104206) (lf 16845889723) (lf 16845889723)) (node (lf 138003407855771) (lf 7748326142271943819276) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 9224263839749136498724) (lf 2105597) (lf 2105597))) (node (node (lf 125356406571173) (lf 8043492068447412797464) (lf 125356406571173) (lf 125356406571173)) (node (lf 1450145) (lf 141299190710322) (lf 1450145) (lf 1450145)) (node (lf 2900002) (lf 945846091231412260) (lf 2900002) (lf 2900002)) (node (lf 3457327) (lf 9076743938051301589042) (lf 3457327) (lf 3457327))) (node (node (lf 1360121175547961382) (lf 8043735266125826129950) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 990906280989769868) (lf 88521021685786) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140753663295664) (lf 891802890870751254) (lf 140753663295664) (lf 140753663295664)) (lf 3162467))) (node (node (node (lf 783713206245908614) (lf 1134992876326117404) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101717107957927) (lf 9372080996614564446262) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917878962176198) (lf 1157552661676752978) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 68727731871803) (lf 891797395863027738) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10537361549) (lf 1135020364117164067) (lf 10537361549) (lf 10537361549)) (node (lf 12685107381) (lf 9150666044325327929434) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 7748434228663000907788) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 7453286337776762372134) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981531652230) (lf 9150296715071022415900) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 47834058006599) (lf 134151224279156) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 909824990793777202) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 1044943972449714246) (lf 3350935) (lf 3350935))) (node (node (lf 3288670225) (lf 8855274917277769089064) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 90170758889508) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329169461) (lf 1125991174495322134) (lf 68727329169461) (lf 68727329169461)) (lf 3260783))))) (node (node (node (node (node (lf 286731) (lf 3441009) (lf 286731) (lf 286731)) (node (lf 11879702673) (lf 9371864816135868874792) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 1125990077601628196) (lf 5436465225) (lf 5436465225)) (node (lf 13724936103172250435636) (lf 97863783038998) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 1187857) (lf 954849988058570782) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 7896134307331279798330) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 1126015366369067090) (lf 5973401673) (lf 5973401673)) (node (lf 1702428837122097210) (lf 8560199061995336056858) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12684861581) (lf 1144030862041055267) (lf 12684861581) (lf 12684861581)) (node (lf 12685058205) (lf 9298276037806919712880) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 7748524300655548481548) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 9076599816266155704358) (lf 3293453) (lf 3293453))) (node (node (lf 10920724719606218145828) (lf 8043591149838238384156) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 118211393167559) (lf 137449759162490) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 1107983374398439474) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 1126008766681940038) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11342651527) (lf 3449251) (lf 11342651527) (lf 11342651527)) (node (lf 133603213631667) (lf 9298276000423524368428) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174948553) (lf 1157559255793827878) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 1126010965704917014) (lf 2023543) (lf 2023543))) (node (node (lf 14228357272) (lf 1135001672419213347) (lf 14228357272) (lf 14228357272)) (node (lf 8120639529) (lf 8855365006862502707272) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 78074720993292) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419772) (lf 1125984577426128922) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1318945) (lf 1135043453861691427) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 747674512614801420) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 84671925010454) (lf 14967038159) (lf 14967038159)) (node (lf 3244315) (lf 945847188461338662) (lf 3244315) (lf 3244315))) (node (node (lf 128105521160357) (lf 9371927859933582409756) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638077641) (lf 141301337702422) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063176) (lf 115458251259986) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162443))) (node (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 101716973740197) (lf 9372080992216517935150) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241820755) (lf 1157559256599134258) (lf 6241820755) (lf 6241820755)) (node (lf 140204310323383) (lf 7305649328194964455450) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1515673) (lf 954863182198259747) (lf 1515673) (lf 1515673)) (node (lf 11584834534455804051482) (lf 9372026965513663807564) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 121510733439131) (lf 891789696731103244) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204310257855) (lf 8560090981101837107236) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10773096719422698307588) (lf 8043618164838932889616) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1564857) (lf 88521021964314) (lf 1564857) (lf 1564857)) (node (lf 1826977) (lf 909811796654243866) (lf 1826977) (lf 1826977)) (node (lf 3260711) (lf 9076689894855773044786) (lf 3260711) (lf 3260711))) (node (node (lf 11068532865974057410572) (lf 7527109338470707314718) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119860593516738) (lf 1157522971104264218) (lf 119860593516738) (lf 119860593516738)) (node (lf 7583948847) (lf 801725399422943254) (lf 7583948847) (lf 7583948847)) (lf 3424599))) (node (node (node (lf 112161730035853) (lf 981868287690563608) (lf 112161730035853) (lf 112161730035853)) (node (lf 31339772796951) (lf 9150512902146787754038) (lf 31339772796951) (lf 31339772796951)) (node (lf 47834326425623) (lf 1157562556476244038) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 9224119719063502241818) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102265185861787) (lf 981896874993221667) (lf 102265185861787) (lf 102265185861787)) (node (lf 9224227824150620029082) (lf 9372081009808703979598) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 6567788564747913576460) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 9224281854147646013476) (lf 3195139) (lf 3195139))) (node (node (lf 1324087980348203042) (lf 9371864807339775852568) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1663171) (lf 111060204920906) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1125990076326559780) (lf 1892547) (lf 1892547)) (node (lf 3277107) (lf 9076897060438632464434) (lf 3277107) (lf 3277107))) (node (node (lf 12819226767) (lf 9371927861033094037534) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 1125988427864424474) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 1098968476816801814) (lf 16443662515) (lf 16443662515)) (lf 3342691)))) (node (node (node (node (lf 2483134469) (lf 3228021) (lf 2483134469) (lf 2483134469)) (node (lf 16174686381) (lf 9298086847040151207976) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 1157522971909570598) (lf 7583965261) (lf 7583965261)) (node (lf 136905641205973) (lf 909835981346619414) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10035389090458612408332) (lf 1134993975837745182) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1107989974287311026) (lf 8043744288718243676218) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8120901717) (lf 1157560359734657128) (lf 8120901717) (lf 8120901717)) (node (lf 138005018534075) (lf 9224281848650087874586) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 34636696870935) (lf 1117010363385823267) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091037) (lf 88521021857818) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 9076689873965052117004) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 8560181054193896308774) (lf 3457297) (lf 3457297))) (node (node (lf 10920940896786848227364) (lf 9371765730346996776988) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 118211393151111) (lf 141297579147286) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361844068098088) (lf 1044943974731415622) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3195205) (lf 8560235117180634153034) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490135185) (lf 3162491) (lf 13490135185) (lf 13490135185)) (node (lf 133053390684339) (lf 9150404811357684154414) (lf 133053390684339) (lf 133053390684339)) (node (lf 50033618231379) (lf 1157562554328760358) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 1126015363751493654) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650343447) (lf 963865983540641827) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 8855401035659521736776) (lf 12416639129) (lf 12416639129)) (node (lf 51133398212635) (lf 801718808393170956) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245757) (lf 6567788577942053109796) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270353) (lf 5829873768000938803216) (lf 270353) (lf 270353)) (node (lf 12819292335) (lf 945844441829752844) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 108861181181974) (lf 14966972575) (lf 14966972575)) (node (lf 3440925) (lf 1044926380263669798) (lf 3440925) (lf 3440925))) (node (node (lf 8560118009301034123428) (lf 8043537107742221467678) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 50033081294923) (lf 17247862806) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579047833768) (lf 127552879165544) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293515))) (node (node (node (lf 42334217707533) (lf 3539327) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170917) (lf 9298086853637220974644) (lf 12148170917) (lf 12148170917)) (node (lf 12544308438262711230546) (lf 909835987185123398) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9150697582724241866934) (lf 738675008532152346) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 32437673631771) (lf 981891933365026870) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001394393267) (lf 8043744299713359953998) (lf 138001394393267) (lf 138001394393267)) (node (lf 122610245066955) (lf 76973061881868) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708849987774) (lf 9224173767756588924964) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 125905692598437) (lf 9298275985030361579536) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548473) (lf 90169483993124) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 1098962981004148762) (lf 1810593) (lf 1810593)) (node (lf 3424553) (lf 909824988512075826) (lf 3424553) (lf 3424553))) (node (node (lf 11611185293) (lf 8043618172535514284062) (lf 11611185293) (lf 11611185293)) (node (lf 59928551710733) (lf 909815645750247450) (lf 59928551710733) (lf 59928551710733)) (node (lf 201218144714798) (lf 1044919782924828694) (lf 201218144714798) (lf 201218144714798)) (lf 3375457))) (node (node (node (lf 113809185431687) (lf 878304192388087836) (lf 113809185431687) (lf 113809185431687)) (node (lf 65424633258023) (lf 9371900852629469298742) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 111061479817290) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360888) (lf 8560090975604278968346) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 119859250970779) (lf 1144026463994478627) (lf 119859250970779) (lf 119859250970779)) (node (lf 8389107771) (lf 9298140915524447191126) (lf 8389107771) (lf 8389107771)) (node (lf 6241869901) (lf 8560036924712169029644) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 9224317882944665042980) (lf 3260675) (lf 3260675))) (node (node (lf 127005875314855) (lf 6715326497336932417564) (lf 127005875314855) (lf 127005875314855)) (node (lf 5704851461) (lf 115458251432018) (lf 5704851461) (lf 5704851461)) (node (lf 15638241445) (lf 945847190743040038) (lf 15638241445) (lf 15638241445)) (node (lf 3424565) (lf 909835983628353606) (lf 3424565) (lf 3424565))) (node (node (lf 3288719405) (lf 7379517376979811090472) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720623686) (lf 747687706754334756) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16846315731) (lf 891803990382395414) (lf 16846315731) (lf 16846315731)) (lf 3195245)))) (node (node (node (node (lf 1368199) (lf 3211639) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 8855419032465845207080) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 1157536166049300518) (lf 7583965201) (lf 7583965201)) (node (lf 139104664461493) (lf 1098987168514752534) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11879456909) (lf 981877083783626787) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 8855419042361449857082) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 135250735710316) (lf 8120901657) (lf 8120901657)) (node (lf 1135045111048782010) (lf 9076743924857162055706) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10551960982613844549658) (lf 1117012562409111587) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228341791) (lf 141296774774796) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 9002920912068589207564) (lf 6376087583) (lf 6376087583)) (node (lf 3277079) (lf 9224263840848648126502) (lf 3277079) (lf 3277079))) (node (node (lf 11879653543) (lf 8855274910680699322396) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 141298384551958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608430249) (lf 1126008768024232006) (lf 128108608430249) (lf 128108608430249)) (node (lf 3342661) (lf 9076843030437243453514) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109961364504710) (lf 3244411) (lf 109961364504710) (lf 109961364504710)) (node (lf 64324987412517) (lf 9371783754641110941742) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505596499) (lf 1157533967831318578) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684415537855774774) (lf 1126027458379579414) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1252030385236410391) (lf 1144009971319816227) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16711622837) (lf 8855419050058031251528) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195803) (lf 1044913188271620108) (lf 67626341195803) (lf 67626341195803)) (node (lf 1153060609606779068) (lf 8560036937906308562980) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319057) (lf 7526983229984559317008) (lf 1319057) (lf 1319057)) (node (lf 17114325167) (lf 88520082161676) (lf 17114325167) (lf 17114325167)) (node (lf 761937) (lf 9530343446) (lf 761937) (lf 761937)) (node (lf 3490079) (lf 1125991174495895590) (lf 3490079) (lf 3490079))) (node (node (lf 1425580) (lf 8043564129339985739806) (lf 1425580) (lf 1425580)) (node (lf 1486237360290627659) (lf 141303753916438) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129722466349) (lf 134149948997740) (lf 62129722466349) (lf 62129722466349)) (lf 3195219))) (node (node (node (lf 95118293082253) (lf 119859854393379) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025317) (lf 7896107283534492270646) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443416787) (lf 1157540566243360838) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393833) (lf 6567788572444494970906) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 32437673615371) (lf 981886979388424227) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819325107) (lf 9371909873022863589454) (lf 12819325107) (lf 12819325107)) (node (lf 138003676356763) (lf 6125012663782550487052) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056889) (lf 891802893421166628) (lf 1056889) (lf 1056889))) (node (node (lf 1026919682631073957) (lf 6862891440528599253016) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1515697) (lf 141298385403942) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 801730903155294244) (lf 2105553) (lf 2105553)) (node (lf 3359023) (lf 8560235103986494619698) (lf 3359023) (lf 3359023))) (node (node (lf 846773498580074636) (lf 9371783745845017919518) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082829) (lf 1157540563290570778) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194641) (lf 1125984577425457174) (lf 7584194641) (lf 7584194641)) (lf 3490145))) (node (node (node (lf 113810124955783) (lf 981891931620196380) (lf 113810124955783) (lf 113810124955783)) (node (lf 93694038668630720082395158) (lf 9150666024534118629430) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976631495) (lf 1126010968322555978) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056315) (lf 7453376403172240179226) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020239958042) (lf 981897974504865827) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4094009373) (lf 9298276023513268551766) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 9224119711366920847372) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 9224416962136467374116) (lf 3326211) (lf 3326211))) (node (node (lf 1035927981531660455) (lf 7895918118056491204636) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 178126521434116) (lf 10805690476) (lf 178126521434116) (lf 178126521434116)) (node (lf 15638257863) (lf 1107976777328672806) (lf 15638257863) (lf 15638257863)) (node (lf 3473719) (lf 8560235114981610897478) (lf 3473719) (lf 3473719))) (node (node (lf 3288703017) (lf 7379535391378320605224) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 1157533966891794468) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 91266713174038) (lf 68727597867093) (lf 68727597867093)) (lf 3162479)))) (node (node (node (node (lf 13356032135) (lf 3342711) (lf 13356032135) (lf 13356032135)) (node (lf 1378133375302656034) (lf 9371765739143089799212) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14027448465) (lf 1157552658723962918) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618382004) (lf 1044946171204288534) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14295474329) (lf 963864884028997667) (lf 14295474329) (lf 14295474329)) (node (lf 3825639465) (lf 9150666026733141884986) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 1157560360539963508) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084797) (lf 9076843004048964386842) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 999887088878043278) (lf 1117024657037197347) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8523341879) (lf 738678858970333196) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 945832894810177548) (lf 14967070935) (lf 14967070935)) (node (lf 3424537) (lf 9002920926362240368678) (lf 3424537) (lf 3424537))) (node (node (lf 15637749927) (lf 9371864809538799108124) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 141300532297750) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803273) (lf 1098989369283215434) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260743) (lf 9224480033421971603530) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 93091568025198314593337380) (lf 9371909855430677545006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1089990970819895490) (lf 1157540564901183538) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204444672183) (lf 1126034055449444374) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1253401) (lf 1135006070465789987) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9298086866831360507980) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 1125977981564436492) (lf 67626072629275) (lf 67626072629275)) (node (lf 8523833439) (lf 9224119724561060380708) (lf 8523833439) (lf 8523833439))) (node (node (lf 1351717) (lf 7822203192758487072784) (lf 1351717) (lf 1351717)) (node (lf 516145) (lf 1107974028415385612) (lf 516145) (lf 516145)) (node (lf 1827037) (lf 738675010813853722) (lf 1827037) (lf 1827037)) (node (lf 3309861) (lf 7748524321546269409330) (lf 3309861) (lf 3309861))) (node (node (lf 59926672416805) (lf 7896026205547059920926) (lf 59926672416805) (lf 59926672416805)) (node (lf 120410416455883) (lf 1157515274522755098) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639371844329504812) (lf 1126034056791670900) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3342675))) (node (node (node (lf 94568470151309) (lf 981863889644052496) (lf 94568470151309) (lf 94568470151309)) (node (lf 16443220149) (lf 7896125297933001785398) (lf 16443220149) (lf 16443220149)) (node (lf 65426915254343) (lf 1157559257941311558) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955257345633878072) (lf 8560036932408750424090) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404369013426501156891) (lf 981894675969933347) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12550824091) (lf 9150666037728258162766) (lf 12550824091) (lf 12550824091)) (node (lf 138003407790235) (lf 6125057699778824273932) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105593) (lf 7748542328248197529636) (lf 2105593) (lf 2105593))) (node (node (lf 1368103) (lf 7527091320773662916632) (lf 1368103) (lf 1368103)) (node (lf 2105521) (lf 108862456840262) (lf 2105521) (lf 2105521)) (node (lf 1892581) (lf 1044925283033743396) (lf 1892581) (lf 1892581)) (node (lf 3506479) (lf 9224317890641246437426) (lf 3506479) (lf 3506479))) (node (node (lf 11879702695) (lf 8043744273325080887326) (lf 11879702695) (lf 11879702695)) (node (lf 114362968260748) (lf 141297579819034) (lf 114362968260748) (lf 114362968260748)) (node (lf 1153054011328954544) (lf 909817289648668694) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3195235))) (node (node (node (lf 927828394321764486) (lf 1144000075715076124) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802102669491) (lf 8043681238323460374586) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568621101266) (lf 141301337915474) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827243499579) (lf 9002902905366661087258) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12684861595) (lf 1144027563506122787) (lf 12684861595) (lf 12684861595)) (node (lf 12685107373) (lf 9298239996915272777818) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 8560090967907697573900) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 7748434242956652068902) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 9297870667660967264284) (lf 1384489) (lf 1384489)) (node (lf 1468220762757857351) (lf 141303619895412) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15503777959) (lf 945853787812806706) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 9003056051943247773766) (lf 3375425) (lf 3375425))) (node (node (lf 7583703081) (lf 9150422822457658785832) (lf 7583703081) (lf 7583703081)) (node (lf 936862535504150670) (lf 141298250907684) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1675407239156768852) (lf 891810587452260374) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3285391))))) (node (node (node (node (node (lf 141839281766404) (lf 3482023) (lf 141839281766404) (lf 141839281766404)) (node (lf 16174686383) (lf 7896134297435675148328) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 801731996492808225) (lf 7583965263) (lf 7583965263)) (node (lf 139104664576213) (lf 1098976173398310934) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1225023081257508876) (lf 963857187447529502) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 135802505322663) (lf 8043708259921224646714) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 1157562557281550418) (lf 8120901719) (lf 8120901719)) (node (lf 1702429936633724986) (lf 909811794372542490) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14832345229) (lf 981902372551442467) (lf 14832345229) (lf 14832345229)) (node (lf 16980091061) (lf 9372063014101892137072) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 8560181039900245147660) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 9224173768856100552742) (lf 3326221) (lf 3326221))) (node (node (lf 89464347826477860678582308) (lf 6863008536317934354460) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127007486189767) (lf 137448483987578) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129453998121) (lf 1125997772907954226) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 9076897071433748742214) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13490135175) (lf 3473785) (lf 13490135175) (lf 13490135175)) (node (lf 102266796671155) (lf 9372062976718496792620) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027399313) (lf 1107976778603741222) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 1044950569250865174) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 116560313417880) (lf 1144008871808172067) (lf 116560313417880) (lf 116560313417880)) (node (lf 8120639513) (lf 9150512912042392404040) (lf 8120639513) (lf 8120639513)) (node (lf 14564270233) (lf 693632417336082444) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 9076897047244492931098) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270367) (lf 1144050653250650147) (lf 270367) (lf 270367)) (node (lf 12819325103) (lf 801729253753634828) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 90169483231254) (lf 17114587351) (lf 17114587351)) (node (lf 3277083) (lf 9002956955159259398182) (lf 3277083) (lf 3277083))) (node (node (lf 15637749925) (lf 9372026939125384740892) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 127554154201110) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063144) (lf 1098993767329726546) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195211))) (node (node (node (lf 42333143932939) (lf 3359103) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416622771) (lf 9371765743541136310324) (lf 12416622771) (lf 12416622771)) (node (lf 7852433491) (lf 1157560356110778418) (lf 7852433491) (lf 7852433491)) (node (lf 9372063017957968363734) (lf 7453223280784909303834) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1777817) (lf 963870381587218467) (lf 1777817) (lf 1777817)) (node (lf 11585104751533025091610) (lf 9298276018015710412876) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003542139083) (lf 909804095509020684) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153061709118619838) (lf 801730900873592868) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10773132748219717271556) (lf 9371864802941729341456) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1564849) (lf 141297580097562) (lf 1564849) (lf 1564849)) (node (lf 1810649) (lf 945840593673273370) (lf 1810649) (lf 1810649)) (node (lf 3309863) (lf 9224263847445717893170) (lf 3309863) (lf 3309863))) (node (node (lf 11879686309) (lf 7600896314765679738910) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 891801247240732698) (lf 1679437) (lf 1679437)) (node (lf 8523472943) (lf 891797393312530454) (lf 8523472943) (lf 8523472943)) (lf 3391835))) (node (node (node (lf 918828892453732493) (lf 1143997876691820568) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31339772698647) (lf 9298086854736732602422) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 945866983227408458) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641238745) (lf 7305712378589747757082) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 119857371906203) (lf 1080976068271767587) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094124085) (lf 9372026969911710318676) (lf 4094124085) (lf 4094124085)) (node (lf 9224362949183415074970) (lf 7305658327697637818380) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3219847) (lf 8560235096289913225252) (lf 3219847) (lf 3219847))) (node (node (lf 100617059377319) (lf 9372026936926361485336) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 141300801323082) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 801732002666922022) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 9224480020227832070194) (lf 3309875) (lf 3309875))) (node (node (lf 105015105872015) (lf 9298239963929923944478) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465227) (lf 1157562553523453978) (lf 5436465227) (lf 5436465227)) (node (lf 16846348531) (lf 1107975676205760534) (lf 16846348531) (lf 16846348531)) (lf 3178857)))) (node (node (node (node (lf 106501) (lf 3277173) (lf 106501) (lf 106501)) (node (lf 11879653521) (lf 8855401018067335692328) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 891803996489564198) (lf 5436448785) (lf 5436448785)) (node (lf 136905641205941) (lf 945864778902454294) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956877) (lf 1144001175226703902) (lf 9731956877) (lf 9731956877)) (node (lf 1107986675685277862) (lf 9150548933142830039098) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 5973385241) (lf 1126027460996972648) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663513306) (lf 8560235090792355086362) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 52228882915351) (lf 1144031961552699427) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564735) (lf 17247862817) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 9224263826554996965388) (lf 6376087639) (lf 6376087639)) (node (lf 3490065) (lf 891803992932794406) (lf 3490065) (lf 3490065))) (node (node (lf 101716168335525) (lf 7822257242551085383708) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023044231) (lf 90170758299670) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621357445551554600) (lf 108861181493318) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3227973) (lf 945866979670638666) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490266257) (lf 3187075) (lf 13490266257) (lf 13490266257)) (node (lf 133053390700723) (lf 9371765740242601426990) (lf 133053390700723) (lf 133053390700723)) (node (lf 1522266157846528083) (lf 891810587452260385) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537923154006) (lf 127550597431318) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 47830836387863) (lf 981880382318559267) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622839) (lf 9150548940839411433544) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905995) (lf 891790800940744716) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153060609606975708) (lf 7305658340891777351716) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319071) (lf 6862891436130552741904) (lf 1319071) (lf 1319071)) (node (lf 12819292319) (lf 1157540562351046668) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 111060204470294) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 9003056034351061729318) (lf 3473693) (lf 3473693))) (node (node (lf 12550791341) (lf 6862963501421172195358) (lf 12550791341) (lf 12550791341)) (node (lf 43435877294091) (lf 134151224066070) (lf 43435877294091) (lf 43435877294091)) (node (lf 9150666052578913616040) (lf 1099005861957632104) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342667))) (node (node (node (lf 42334217805837) (lf 107212047671312) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573477) (lf 9298239976024551850036) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368595) (lf 909835985037639750) (lf 14564368595) (lf 14564368595)) (node (lf 9372063017957162926262) (lf 9002749782979330211866) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50029859676187) (lf 1116992771199516707) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107355) (lf 8855401038958056620110) (lf 12685107355) (lf 12685107355)) (node (lf 122610245066907) (lf 1098955282677153804) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105473) (lf 7453376408669798318116) (lf 2105473) (lf 2105473))) (node (node (lf 125906229469349) (lf 9372080975723843518480) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548465) (lf 91268994875425) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 1107970180258906138) (lf 1777873) (lf 1777873)) (node (lf 3457321) (lf 9002920932959310135346) (lf 3457321) (lf 3457321))) (node (node (lf 12684992653) (lf 8855274911780210950174) (lf 12684992653) (lf 12684992653)) (node (lf 5436448781) (lf 909811795781828634) (lf 5436448781) (lf 5436448781)) (node (lf 201219084238894) (lf 84669643309078) (lf 201219084238894) (lf 201219084238894)) (lf 3408225))) (node (node (node (lf 96217938927759) (lf 918820090991108124) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633258007) (lf 8043744286519220420662) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 141300801044554) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812229816) (lf 801725403315453978) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 1144026468625399884) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 9371927891819419615318) (lf 4094074925) (lf 4094074925)) (node (lf 8389369947) (lf 747674511205515276) (lf 8389369947) (lf 8389369947)) (node (lf 3285391) (lf 1044925280752042020) (lf 3285391) (lf 3285391))) (node (node (lf 100617059360903) (lf 6862900449926877265948) (lf 100617059360903) (lf 100617059360903)) (node (lf 5704884229) (lf 141301338194002) (lf 5704884229) (lf 5704884229)) (node (lf 16443547813) (lf 1044926382545371174) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 9002920943954426413126) (lf 3359031) (lf 3359031))) (node (node (lf 3288719401) (lf 8855256902879259574312) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300615) (lf 1157516374705487908) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315699) (lf 909818389160312854) (lf 16846315699) (lf 16846315699)) (lf 3244397)))) (node (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 32439284441139) (lf 9298239969427482083368) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 945847192018108454) (lf 14027448525) (lf 14027448525)) (node (lf 134705544077493) (lf 1107994367903711254) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14026940557) (lf 810742494416699427) (lf 14026940557) (lf 14026940557)) (node (lf 3825655861) (lf 9150566947541339553850) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 141303753916524) (lf 14564384981) (lf 14564384981)) (node (lf 1144052310303523002) (lf 9224317877447106904090) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10551960982613844549654) (lf 1135026961187029027) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8523341883) (lf 88520081457164) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 9076707888363561631756) (lf 8523604055) (lf 8523604055)) (node (lf 3293463) (lf 7748542329347709157414) (lf 3293463) (lf 3293463))) (node (node (lf 128104984289447) (lf 9150422815860589019164) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489704943750) (lf 97867339808790) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 945866981952340042) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162439) (lf 1107996566927278154) (lf 3162439) (lf 3162439)))) (node (node (node (lf 109962438246534) (lf 3277179) (lf 109962438246534) (lf 109962438246534)) (node (lf 64325255864357) (lf 7896134300734210031662) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410953392339) (lf 909824992068845618) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672243) (lf 135247849947158) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1252047977422454807) (lf 918833285130780707) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416524441) (lf 9298239987019668127816) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 78074721697804) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609204125884) (lf 747687705345048612) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 303139) (lf 8043492064049366286352) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 141296640294924) (lf 17114325151) (lf 17114325151)) (node (lf 1056857) (lf 134149948997654) (lf 1056857) (lf 1056857)) (node (lf 3178789) (lf 9076897053841562697766) (lf 3178789) (lf 3178789))) (node (node (lf 1523884) (lf 6862999530218191224862) (lf 1523884) (lf 1523884)) (node (lf 1486230763086635018) (lf 137449758998550) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68726792233005) (lf 135249460641900) (lf 68726792233005) (lf 68726792233005)) (lf 3227987))) (node (node (node (lf 112710479126669) (lf 774698303698001936) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443187381) (lf 8855337975369133785142) (lf 16443187381) (lf 16443187381)) (node (lf 1098999269854716114) (lf 1157552660871446598) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440393817) (lf 7305658335394219212826) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 50029859659787) (lf 981891933633462330) (lf 50029859659787) (lf 50029859659787)) (node (lf 105015911276699) (lf 8855419053356566134862) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003407855819) (lf 7305604284502109274124) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056881) (lf 9002902910864219226148) (lf 1056881) (lf 1056881))) (node (node (lf 125355869667493) (lf 8043483061248158040088) (lf 125355869667493) (lf 125355869667493)) (node (lf 1515681) (lf 97866064740385) (lf 1515681) (lf 1515681)) (node (lf 1712289) (lf 891802895702868004) (lf 1712289) (lf 1712289)) (node (lf 3408175) (lf 945853785531105330) (lf 3408175) (lf 3408175))) (node (node (lf 1433647) (lf 8043681222930297585694) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 1044923634571608090) (lf 121509793849485) (lf 121509793849485)) (node (lf 111225898279994892218925104) (lf 747687700647411734) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3514795))) (node (node (node (lf 113811198697607) (lf 1080949679992365084) (lf 113811198697607) (lf 113811198697607)) (node (lf 93696104730989123407855654) (lf 9372026953419035902006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 1157562556744679498) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979483) (lf 7748524308352129875994) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736280076) (lf 981897981551394894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 9372062999808240975958) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 7305712370893166362636) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 9224480012531250675748) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583082487942) (lf 8043492070646436053020) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 178126521466884) (lf 9530515564) (lf 178126521466884) (lf 178126521466884)) (node (lf 15638257831) (lf 1125991175838187558) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 9076743949046417866822) (lf 3391803) (lf 3391803))) (node (node (lf 3288702993) (lf 7600896320263237877800) (lf 3288702993) (lf 3288702993)) (node (lf 122609439694991) (lf 1157536165915082788) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727597867061) (lf 1098969576328445974) (lf 68727597867061) (lf 68727597867061)) (lf 3211631)))) (node (node (node (node (lf 10268844167) (lf 3375481) (lf 10268844167) (lf 10268844167)) (node (lf 1378133375436873762) (lf 8043618180232095678508) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027432137) (lf 91270270517286) (lf 14027432137) (lf 14027432137)) (node (lf 9150688575524852891828) (lf 111057922768918) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14295670937) (lf 981879282806915107) (lf 14295670937) (lf 14295670937)) (node (lf 3825639449) (lf 9372080998813587701818) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 1157562559563251828) (lf 14564368585) (lf 14564368585)) (node (lf 68727732019261) (lf 9224416956638909235226) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 999903581619609754) (lf 1135039055815114787) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4228243487) (lf 1157515273583230988) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 9002956940865608237068) (lf 14967070927) (lf 14967070927)) (node (lf 3473689) (lf 9076707902657212792870) (lf 3473689) (lf 3473689))) (node (node (lf 11879653541) (lf 8855419025868775440412) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 111061479538710) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803241) (lf 1107996568537972810) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293511) (lf 1098993765584830546) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033271307) (lf 3416479) (lf 5033271307) (lf 5033271307)) (node (lf 11363716799950966136882) (lf 9150666020136072118318) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1089990970954113218) (lf 1044932980890206258) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775308983) (lf 1126035154961088534) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10330573028833030774806) (lf 1144013269854748707) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 33539064487963) (lf 9371900864724097204300) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584825608357357895706) (lf 693631310174011404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800671) (lf 7305712384087305895972) (lf 8523800671) (lf 8523800671))) (node (node (lf 29140078370853) (lf 7527091316375616405520) (lf 29140078370853) (lf 29140078370853)) (node (lf 499761) (lf 1125988426924900364) (lf 499761) (lf 499761)) (node (lf 1827033) (lf 747682210068611098) (lf 1827033) (lf 1827033)) (node (lf 3326245) (lf 8560181060790966075442) (lf 3326245) (lf 3326245))) (node (node (lf 59926672416781) (lf 8043600158137004769310) (lf 59926672416781) (lf 59926672416781)) (node (lf 981897982156300482) (lf 747686059164614682) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1639378441399271468) (lf 1126035156303298678) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3391829))) (node (node (node (lf 112160656195725) (lf 1080943082922598416) (lf 112160656195725) (lf 112160656195725)) (node (lf 16443154597) (lf 9371864823832450269238) (lf 16443154597) (lf 16443154597)) (node (lf 48934106488855) (lf 1107994370789785670) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554793) (lf 747682207786909722) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10404369013426501148682) (lf 981894683016511560) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16845856947) (lf 9372026966613175435342) (lf 16845856947) (lf 16845856947)) (node (lf 9224371956933029675210) (lf 7305649320498383061004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 8560199067492894195748) (lf 2105585) (lf 2105585))) (node (node (lf 10846928735012546469922) (lf 9371765728147973521432) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 2105505) (lf 141300532887622) (lf 2105505) (lf 2105505)) (node (lf 1990885) (lf 90169483821092) (lf 1990885) (lf 1990885)) (node (lf 3162419) (lf 1044932977333436466) (lf 3162419) (lf 3162419))) (node (node (lf 11879702671) (lf 8855419026968287068190) (lf 11879702671) (lf 11879702671)) (node (lf 990906280989769868) (lf 1098966830100152346) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577896691) (lf 945846087204503574) (lf 16577896691) (lf 16577896691)) (lf 3228003))) (node (node (node (lf 927837190414786694) (lf 837756396002107422) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 135802102669479) (lf 8855337977568157040698) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108004270019068102) (lf 1157559258746617938) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1702429936701104218) (lf 9076689881661633511450) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 14832345243) (lf 981901273039798307) (lf 14832345243) (lf 14832345243)) (node (lf 12685107357) (lf 9372026973210245202010) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 801717706734059532) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 8560090982201348735014) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663461) (lf 9371657643955939688476) (lf 26940786663461) (lf 26940786663461)) (node (lf 179225630408775) (lf 135250735906934) (lf 179225630408775) (lf 179225630408775)) (node (lf 1108013067185733798) (lf 1044932979615137842) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3408193) (lf 9076843028238220197958) (lf 3408193) (lf 3408193))) (node (node (lf 7583703057) (lf 7600959370658021179432) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378695822) (lf 1098968479837356068) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1675407239156768820) (lf 909824986230177814) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p35055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c41c504186ca0f1281fc2df037140f632f864ca0771b4c27c834101f21dfc81cc83f0e5540de3db9035902e20d2819c1cd00b940c62b78568a05f17ac2b447c390921f0a3d8c8490f611eee3dd86030de620423f5c82f0fd540b612f815aa05740340b050298fba156a4fec7450e2b1ff438a49fb897640124fac6df0dba27f44fa858313f52f762f48bdca04f1f2c3cf46e98dd2001a812c01300f9408e7f88740a00f1b7c36e9006a043001c378c6f30de1407e7e4837e8def1bdc3a4501d8e920e0c80dc6f70f411b9e373879907053ff609c8ffd02c92ed62328bb4a02f119c5ce4a758dbe1b742c3858914e9401e2c3858915e14016231900387063f3621a8c3d8f322fe641987b48ddf205c3d4406b82721b6c36c806b0d261a3c2f085e70bda17bc5fc8c45188e30f422386ef0ab53efe01e8ac786ee1f863c586e30dc31b8400346ef8fc21bbc3dc8ac708612fe615e9004978b07340ad4b99802205224e0c1391f990e3e1398b988717047c4e0406b8db61b64255838f00d60e2c2af869105be2f1239fc6f70e7d2f162af8139187a2f142b5856f18822fcc00881830dba1b6c2ad87db0fc21b8c37787370f72051c2198231088218725e2cc3d02722f121c5c38b00d6152c2a1838f09c20d9425581390ad217842f78c3d178b3114570c44720312b1e2338b98929b17bc16f869087171b6c36c85630d220b7c1c5468d9f8a1eca1c5c06b071e12ac09c8c3d07160e4680b8434871705742b18c3d08b21b7436c835906960a245cc864b08ce311a1c4c0071f7e052210cc17d02ad01ae2a58543071e138425586db0db21a342b18691057a01ac4a68c7f200e15742b186db0dba186c1188619042a057409c86df0aa2150c1ac834b04321d7c3b086e30dce1e2c3a18799102a2b1c1458c830722400c22c847918f618d4319838b0712298c0af85850b12295a531c5c70b86298a563c55d0ac61b6c36e861b027215cc63d81630306097c5fc439196de11041b2815d06b20d2c14590030afe006c1fa83c107220f1c1cc8370929b158c2ae81390dba1b6c563843508661164220861915c2253410f4ae18dba1b64131826d0c963272563c5630aba04e436e86db0f761bcc3b3821f043a09ac118861b176129068048432944b1f2c3dd406b857a2f14035894d8eca1bbc3f08fba80d70d2c15e854b0a8613841b284ab02ba04e436f86dd0db61b641ae821d1fde406c80e8b051616170c2e08a4115c206bc0f48071077a28944a68ac7009a16d459b806b17f940762fc9018a02f405c2ad501b8bf640662ad8433202f1f8480ac7fd0f712f165e2900784d62e92801c55d02721b7c36e86d90aea31540b1816502fa16bc1cc837f0b8a171c53b468da00e179c3469002a02707a40dc50118dbe1b7436c8a7914ea17045325003a00604e4807c55b0fba1b9c0dc874303ae0592806c55b0e8620cc3ee50078db61b6434882bd200d402e21a821f20131eec3e58766a00f08540ae86dd0db20d641a582890c9240168018bc582722fda1c7c15d02721b6c36c85ed09ae1a4415e82df071e2f745e28bf7200709b47fd500190661d827f3c18302c53e8e09c826d17ef156c7f3821e97bb1b7436c835906960a24324438f8db61b642f6869109ae0b7c1c78bc598862f1461c8041095604e45dec3c91fa10e3e2f684d70db61b64348815d09562f7415e8bbd17ee04e41c7826b1f450e3e1c782310bda135c36d86d90d2212ac5ee82bd177a157409c815902fa058c7fec7430dce1d8410f438f8bda135c36d86d90d220b7c7fe838e9f47135c2558fa3200201045d0438f857a0d9c21d845900160e3c009900304d62d0a801c13904321d843738b6716be1e647d6500197422c641e68fd09ffb12ac5ee815d057a2ef45fb8367086e002c0ae854b0aaa11041a9835f02120af409c86dd0db20d741ac834b20023ff404f801301320a2401d864b07322e0413682190ebe1b8c58a878b001e0dd2800c55d02b200940514fff9f5e1d827fec23102fa052c0da82bd0272075c0b087430dce1d8410e4ffb84d62ed25fbc3670aaa152c1ec806a977b157409c8feb177a3fcc5fb8c9d1f9b09b410f4bf798e2057436f85550a860d741ac85790ae60fe462e81ad1f9a322c1f485d314112ef65de8ff517ed3fe63778c6f8fc2156a5dec55b0fc21bbc3b283c91fde3f440208bbc97bb2f746374ff78ebe3fc6417873697bb0af41b3815d02722f747f883c71fee01ac1e58b3680d70d741a581cd00c206d40f4806b00153fde2ae8bfd1fd6324c7facfef1fe73f9c2ad4bdd80822f727f8c1391fa13fbe11a821c8e0720bc3814fed9f621ea27f5c6dd0db6115430c4fe9843a3f9e3f08fe58ffa1d927f1c3b9000e1ea440b86e89fc3023c009807e948718b45214fdf8c562b8a7eec6dd0db6093c30d4fd980823f627edcfcb07753f662ad83e90fc63f5e1dd8fd58f961eb27e9c3c907713f467e583b89f9f006c0054fcd9802060c6454fcb8dd61ea27e4cfb50f4d3f1e3d28fc5905e1e2a7e1c2510c353f060038fbf8e6e20bc3704fbd8026002a7ddc1390ab53ee62ad83831f6f1f747dac8330f311bae3758adb8fbe156a56bcadb0b862b5a7d9c47b0c8d3ec640b87de9f5f20cc3a14fad87d20e0a7d5c13902c93ea62bd86489f4f04ec10c4fa58276086a7d1c4db1719) (ReplayFast.packedGroup 6 0x1f6c2ad469f8be61b6436d8acb19122ccc09e86dd159217842f18c9104be1a7c525838b08820a8463d86cf001e0ddc121878b0ed61b8c37c87b3104210c4243865c91a7156c7f683b6900b42cc0a24803814226723d1c6dd0db22b2436d8acb0bee17d45258abf0142027c4ce8965025213e417c80f9092a0a9c311c0c30e5620fc38d461d950619ec561406781de06ec2d9804900ce2cda2d7c6df0dba1b6c36c8b0b160e289c2d88059159116b62d7855d0b5910362be8c9704e63082203c8070f450e2e311855f0c39044e36f86dd0db61b643678a7b14ee29e42038a5b082212442c188d312be04ac1538113143a07e42d9838b0bad044e36c86df14ee1b7453c840714b6160c36d8a7b06ba0d4c40185f7148e044c52f85b11912201420681d4900b1b7c36e8151029616ba206c6d90dbe29dc36d8a7b0b621b7453c840714b6160c64488d312be0a9c24884110d9e0d741a5840d0bae07cc0fe81ff145e27cc4a1819d011e07a2206c12b07170e2c40241138db21b7453c88d312be0a9c095840714b6124436f8a77082229b4021805b00b226344a181ff081a1c24385870d0df21bec37e872b0e3a1e0c3e98113018129b62aa854b07c5200e36c88d312be200c36f8a770db629ec2aa854b192616c452f90c707c5234e46986d90dbe29dc36e8a79080e296c2c184910db629ec367835d06a642dc536809f013a291c4c682f30542197485e882103aa1be409e909294db234c36c86dd14f21b6c5368a7aa16f200c46986d90dbe29dc36e8a790db629ec50e85b3192629b62fb8a6c9007234c36c86df14ee1b7453c840714b6160c20886db14f61b3c2f990cb0ad616942b1861b216e28740fc85b305ee175c40186f9107a1aac27c80a1131942de865856b0dba1b6c36f84070b4a158c30d85af0be6234c36c835d06a6052c0ea90b7218f010c36c86df14ee1b7453c840714b6160c24884110d9e0a9c32e88230df642f4095870b131a01544a181ff011942f602186d90dbe29dc36e8a79080e296c2c184910db629ec36790bd218e16c44a1805914bd432e2f988d30db21b7c53b86dd14f2101c52d858309221b6c53d85550a9632242d985b1143a297c1f1804300b2250c86382a70542257c536c09f148d234e36d86d914f61b7453c8a6d0bea1b7c53b840714b6160c46985550a960da452f83e30086434486690cb192543462a585550db21b6c53d86df14ee101c52d836914be0f8c02186dd14f2160c4698c89219716cc50e80591286432c15282a713e6257c867c0250015433636f86dd0db615ac30c85630b49431e36c86df14ee10540ff812d0dba29e436790c6a1971b6c36c8a7b0dbe29dc20a81ff025a1b7453c86cf219317d424690c78cba208c37d870b0111101e36c86df14ee1b7453c84070b0a27cc01486d911a6002a534c08d0e160e2e37d871d0185044e36d86d914f61b3c2a1835f069613e417c853b01ee0d0408980cb0715101e36c86df14ee1b6c53d85550a96101c2d985b1143a297c1f1804300b2016c4a1898d025a07fc27c82f9081a1c2437c872b01f110360218059128604b486044078db21b7453c86df14ee1b6c53d86cf19120e8c8638407100a1bec4118a69081a29b42fa848d0cb9103636c86dd14f229a464483a30dbe29dc8638407100a1bec3a68c5b073211042068487092a257c01889f3031a00441c08375218b3f143cb4a69854a0a9c4f9803112bd103664483a30db21b7c53b90c7080e201437d88230e3a2c3c36e8a790db629ec367865d0cb617dc8628a47018242da203c6d90dbe29dc36785550a96150c2eb840d080e105452f8a6912860f8c04783fea18f07f40ff89f3005e250a862c6250db215442a18c890746316c24090c388d629ca860c415011942fe00b800a98d312f463450bd85f213e432e86ab2177208485cc83f107942de04f895ea16b17d424684f30cba1efe22687bf104142ce39e90b18f961e4a391c7010e4542be12f861aa15b156c3c5882f0fb542ae1a9834b00d60b9280dc5ed203542a62f782e1045d429e2af822ea14b0fa46324fdd8ade17947ee50a3886a428600387b90ffa1bb284fd00d02c9406e36d86d90d1e136c03547498e92406c1c0509d84d63ff21cbc363072d426e83e80f8a133150c1ff50978a761b0442387cca12b0d9c23d50938ed6090a844c13105fe0c941b05001865a059c8449000a12315b40ac508f831e07a22eec6df084a1772846c6df0bb91dfe3bf8340a117174c2e6464b8c96158c32750898522421e2f5822ca10b159c00550838bce191a840c7010fb140060b382888e274004389507f8df6208a83ec53b0e5620fc3e75073862241ca83dc52b07fd41e6098850b00b604223dfc83f0f7d1f5637f87d50a75211e4248846a0ef20cc38950759dda12e4772507385ce0a5c10b906d868241b411d5071907e1daa837c34120db1dac41f877e894b12943385051803a4142835c0df0f6e1c9640b8724a0d307840dc50678b4619ca58fcb1f163a0d82832c3250371418e07c82430e5a4186412876ca0bf179c2b4505d8bc215a282dc14b0606098282cc30304120d8208dc12f0235415e28486b6a0ab0074005505384a6063c0ac50518afa05ea5fccbf90e25413e126822ca09b0934051504b8bde15a2824c12f0652046a823cbf90e85411637787b6a087)) (q (ReplayFast.packedGroup 6 0x19242d88487090216ba014c017002a00a401786df0dba1b642a8854306b20d2c20885df0bc6179423c82911006044c24384f30b622c1c2d7c62b15e513ce36e86db0db22c2c3158af888231b7436d861b01421862033c5b5145100a60098017002a1b6c36c80290dbe2c242aa854306ba0d2c0f483ff148a1714572402980520294055825f04a200bc1ae8353003e017c40181d5006100a601786dd0db215442a1835d06b20d4c1a584550052028c00a8017004a007c23d805f00ce15742af856f03aa00c4323880303f30a4411540318dbe1b6401840678dbe1b7436d86d906ba0d4c30d81590bca019a014c45504be094404f802f0dbe1b641ae835906a600540fc8411035a00a40334411802a0d641a582890226005c2a8854308f6004c1af8123005e15541ae803b013201940dd84111005121e6238ffb1851104636f86dd0b5a1b642d885af15e627a450c8ab9016616245d441f9805e1b7c36c835d06a6008c02f806790060754018c5b10b6e288a017c6df0dba1b6c36c88ef006207e4017856b001600a42d685a70ac6186c30c80230142017a014c02100be00a42b586df0dba1b6c86685a50142019a017c6d911de1b74564800b005e0a942088a04805f1b7c36c8ac50db62b2c38885b3144207e42798055128e10540ff812d005e085402180310b021b7456486cf090e432455f44f38db21b7c477800b03f200c436e805f0042008c2d644878062160436e86d915921b6c56586cf013a02844b28a4b092a17dc179823f0cba1dac41f882088231b7436c8ac9054e00944b2402f8dbe1b6456286db15961c442d980310b0200bc47686dd15921b3c1ac835304c2292c2fb82a118021d7c0be8411085642d4008880506ed104636e86d915921b6c565802f06b20d4c1308a4b0bee2c4415082f303f2010c01885810d9e15442a5854318fe104456084870cba208437c872b107a115c55f84f3085a03e43538ac3133a19d407d84e28823116436e86d915921b6c565802f06b20d4c1308a4b0bee31fc3af817d1622300415082f30dbe2b1438885b30062160447686cf0aa2152c22b8011157e051424684f30e6e1cf432e86e30de6208441187b30f261be437d843506e620f43e884110d4e12c429d475f8db200bc1ac835304c2292c36e8ac90db62b2c2fb8c01140a050436f80310b5a0e641b9878b0dc61f6c476855a8e2300bc36e86d915921b6c565835906a61c443af82610eca324a3afc75f02fa00c436f86dd0db215442a1856b0b4e158c2ba85731fd6316c23c8c9718fa118c560475f805e2ff401886d911da1b7456486db15961d7c55f85f519260e2c86682310732004450e83728ebf1c44621802f17fa00c436c88ed0dba2b2436d8acb088200441bb8a2f0f1608c42fb86e319261d7c3d9856b0c3611542ef85e118fa325c64d8431086618ac33d821e945f0ddc50ed0b3028d202636f86dd0aee1e8e0ce85a68e2307e402180310dba1b6c3d18c930ad6175e2f28fc283f300c42c0802f0db21b6c56586df158a1b3c1ae835303aa28840fc85b3161e1c444a384150bae202437f870f0115200e6218359069600546108289175a09ac08947118db20d74477855506be1c267de80988e03078c0bb469f8e021c42018c6dd0db22b2436f8ac5006228142c288ef0016004c5b84031805e1b641ae8359035a0054477800a805f1b6436e8ac90db62b2c36f8ac5006228142c2802f1442055c2d9856d191102267db855a805f073401740678ac6186a018c02f0db21b7456486db159600c42fb85f514962afc0a580a100c900c60178043027a1b7436c8ac90db62b2c018894700ce267403284f905f2052c52582a10252418a033c02f0db21b6c56586df158a015440140318db21b6c56586df158a00c40a58a210b66097c64940318dbe1b64562841503fe04b40178043027a1b7456486db1596292c17982a104861dac37c8709011100be09e86dd0db22b2436f8ac50d3e160c2c28aa1140a00bc4a38067025a28740a58a4b0dba1b6456482a10db62b2c17986df158a161450285831542090c3b586f90e3600c44b284950185287603386d90dbe2b1436d8acb100728842d98c930f7315bc81640678db21b7456486df158a1a7c2c18aa10b0a281401789470db62b2c2fb85f514962afc0a58a2100ce200a34fca2f0d3e1b6447686dd15921b6c56586df0b5a0e643dc85f5143a156a523c6db0db209b465189f38d220b8c03547b98d3e1b7c2b686dd0b4e1b6452387b9149627cc1268c44948f1b643dc825f149528be0d3869e944f15b436f86dd0aee064c2d3498d931a30823dcc6dd0db21b6c118869f0ada23b436f87b90c36158c2d2855b073208c436d86dd0716110450ec7db0dc61e2c1b847b98db21b6c56586dd15920a8417985f704621a7c2b6813d0d9e287411e876b0df2208432e8491154205642ca87b8943b1a7c36e86d915921b6c56585f70f7227ce10a8359069615dc2b98c25193a2636145895f84da044a3dcc6dd0d3e15b436f81a70b4d1a7e36e86d915921b6c56586df158a32242d98a210d3e15bc0a88c8b0ecb17dc525469f8db21b6c5658c8911da1b74564869f191617dc34d85f51922257c2f685ef0bce31ec6208c8d1ff21d943dc821b0c5610c24afc6db0db21a4415e82df0ab63fa4620469f8db61b7434f90ae9287) (q (ReplayFast.packedGroup 6 0x1c3e2f885688d9f17a4367470d854a0632384c6db0db21c2237fc6db0db21bfc384c92b00151bfe2a1834b002a005c2aa835d07fe07a436d86d915ca00a42e28a448df71f5c38746f983fe4302367c6dd0db215cc32345958bbe15ac246c5730ad110462ca856885ef13e438686ab108603e63eb8730817f15f42ba8c1d00db174c610402f805e26944cd80d912fd00be01789d5019e2a6a02bc6db0db2178434840318afa07a2017c0d3019a2792016cc1d191a09b462040298dbe1b6449190bf0db21b7c491800b0db21b7436f8b070052269c016802f0822259c09586cf092a200c31285510a860d641a5801505221204488402f805a0bdc0098b7c805b1b6436f8029134e1b6c58486dd160e17d42fb883c80531b6c36c86df16120be427c86dd160e00a4573802d005e259c24a80f8805f00b403686db0db21b7c58482f909f204a402b86dd160e1b3c2aa854b06ba0d4c477809f14a203d439687310df61bfc3b688430e361aac09e81d5006100b603680570dbe1b642aa854b0a860d7c1a580cb023e27a40678aff005a259c477898d167631c41ed83cb005d00a603686db0db21b7c58482f909f21b7458386cf0a96150c1af834b0bea123401480cb023e27a40678aff09ca138433a842b0d4e210437d80be80531b6436e86df160e1b6c58485f500da0be427c812900ae1b3c2aa854b01ea1cc437f88430d560f6c017802907a62cea07cc129054e03e2371c4330c471ecc371878b06ed11361ac834b051215ec14640f98c4603d205fc7c1089901b636c86df124601b4005402d8db21b7c1a58543005a0d7c08f89e90db62c2436e8b070d9e15442a58495054e02bc579843708fa138c3128675017e17cc22b40bf85f213e435390bb0cb101b636c86df00ae248c05f802f078201b44a5804b00262c5205fc05714d900b601686f90e5602fc5d686d90dbe015c1a9835d01f2075451181c3172103e602b85550a960f8c07c802f0e1200b437c872b017d1c2636f86d91246012c4a58023001503e636c86df00ae15542a58ab901f22b9c1f18369005d00c61ef8031005d03e609e802d0df21dac39586db0db21b7c58482f909f204a402b89230dba2c1c2aa835f06ba1c3438d8a5101f21c244a540f98dbe1b64042804901f2288a38dc5f70542090a07cc14b013e00ea05fc6d90dbe1b6c58482f909f204a407c402d8db21b7c09486dd160e1c6c0168967092a0a9c05f402d8db21b7c4118a511042248c36e8b0711de027c5d88ae704be123401682a5219e2862016c8ef00ae2c641ae83530db21b7436f8b070d9e1974016894b00920754511402d805600b4279491195e618ac08948238db61b6436f8b090dba2c1c2fb80570aaa152c5d883e300511d3e09584f90e191c7636e86d90af60a142f586488a6b201c3a7440f839a055a1fdc8250e390cfe3c0834080af015c17bc6d90dbe244202bc6d90dba1b7c583882312ce0a9c24a80430db62c241a98057067e0be417b89a7144603ec83c8055005e252c207896480af1b6436e86df160e208c4b382a7092a010c36d8b0907f614d427c84f7134e00bc02d80571446252c0fb8965825629a24a3c71d104a1c2a1fdc01307f520f657380a114a10fee36c86df1046259c2aa85510a96150c1af834b024627a44b2883d015e2bcc00b83fb08f62b7c4c68947086e2bfc1ec802f075a2d9a4a3c6db0db21b7c58486dd128e2c1a4c6c5550a960f64014483d8db21b7436f8b071046259c15384950256010c36d8b090d9e152c2a18ba1017e263438d85f30df21cac41e870d0d4e269c33a80fb09ca2e3425e8afe92cb1b6436f854306960d7c09189e91046259c4b28af3015e2d0a4b2c6d90dbe150c36e8b071046259c15384950d9e154400b847b090210ac31289650be6115432c87bf15cd259600b855512ca4264820498d8db21b7436f8b071046259c15384950256010c36d8b09176202fc2fa85f70e362b9c52886f901421cac38689a692cb1b6436f85430db62c2436e8b070aa211ec21b894795ce17d45be49119246002a477c6db0db21b7c58486dd160e17d42fb8ae7013e29423b7c8490edd208e36f86d912461b74583800b004a009c00985ad09e62dc240ac129019e145483e80f6900b010c1f14803854e196406188290e431f5c39047db8032002a386c2f901f11bce37f812b0e42030a279c6df0db213cc2c186f289e71b7c36c84f3157101b62aa835f06ba01b404c46fd8dfa1c323c9c3e915c51cce42487328baf18d43b0821b90662052014c21b00521b7436d85610ace186210dc02f0dbe1b6c36c85510a86110422a802906c615842b289231256175c2d88c5b18fa310c10d8479192e118c488476585862fda3afc13702762fca10dc13b0dba1b6c36c85df0c8e192430d845904c608c4218900904351bb637680068e6f09bc08940678ade186a014c029001500c636f86db0db200c40338b088baf1b7436d85d68e23310c64b835906962632379c589143116be2b7815889e7161450144118dba1b6c04e809b071500a601786dd0db215442a183590696005400b80290aba157c2d78289022619242088487090213ca208c8030dbe1b7436c84110b622c1a2d7c6dd0db61b642a8854306b20d2c128822b07160a4422a8fb28823005c00a86df0dba1b642a8854306b20d2c14488030226) (ReplayFast.packedGroup 6 0x156a55fc4d907892aee3138a64957307341f14ab789ae1a3a557c3830c661e7440cc7fd10312a2609b8b98906f1ff441b49ed8c5a27b2542c4dd00d527de2b290be934f269c27985c113ed281e36f86dd0db61b645428acf15aa2b445698a070b0a19e46484a3b94762b52506c5430a96138c2a884790dbe1b640eb8a1114021c9c56b49ff8dbe1b744ff49f7934e1b7436d8a0d0cf227dc2c28a88940331945008ca28ec71d8c6144a47948e3122554c2dd045d1d8e60884631831121e36e84870ec528be34d8c5c940730441398b9c9403118c64344878dba121c8038a0293f7315c6488bd913f631ea05fc5630db61b6405f857d145e1a4434782df05c612ac5008b5f16b62d1c09d8aa909ae3f645b34aa9945e1b642b186db0d220b7c5008b5b017e15ec5c0813b0afa2d7c34784ab057a2dbc231900b04de2d0a10fc13b043d28be05f857b0aee28045c4840d96e22e0435d840d0051280605f85650fb51d8e2438aaf0b0a2802226c137145d02fe2b186db0db211342bc80bf0d220b7c171806b181a04ec7f98c0d02760af455b40bf889a2aa405f876317112aa622685790ec62e0205fc44d0d7602fa521cb71081b174c5bc40bf8af20d641a58291005215d408980bf04e610342e98ba88fef1aec08984f3183a09cc5d447a99556325a3b1c5651f9d1c9e3938c6917a91c9e25d84b717a110362bc840d175911362b186db0db21134348868f05be0b8c255806b16aa2f043b185730e4e135c5214727983a304415e85550a860fe460a83e900820eec3d387ab10661ff43fb872701be042c50781d700da17323b1c6d90ac61b6c34882df05c601ac6068bc10276304434784ab057a30a45548c0d0276304460a83e900820eec3d488170ec62ade1c7821e9553135c60c8463071e402a551c4ab0869283650685871551285662e8aab18b524ae2798bc918ca1b742aa854b0a8613941fc8c51097a28542e0892b15452ad653d879a889b297c2264ab18ab61f744198799155b0e7c1c04aab8d36156c34290350fbd2a8603b800a953b174c62d4a938b861704548d01d1f552a0e36d86d915a62b5433b8acc94ff1b6c36c8ab3155619dc55849e98db61b644f4899b152619dc5484a7b902e1fe253cc4b9159928e636f86d918e6320c1f484b7147129de53b90a518ed29de6518c8717ce31dc25c900494eb044c2e08a7094a315940054a3f97b231ac51ec041106b12f41dd444d889a15542a1835d06962e245aa8b5f147a15cc0f483ff16e206e416e8b4714a212ac51f82bd0ae62dc409c86df0dba1b6432582630ab61f743ef8833102e1e643a1883502ca058c34389670b860dfc2c48adc94a3159436f86d9078a2d9c1f484bd14732b5c51c4a3f88b206e415e81390dbe1b74255855b0fba1f7c41988170f321d0c41a838307021a1c4b385c1147e16240b04a3d96be2e2436c85550a860d741a58b8114a229d45b7846303d20ffc35d8a1112ce28f24f4c6db0db227a45464a75971229445c08b55027215942b1835d069610fc25581e903721aec15e86eb8d0e1bac41a444d94be1132536c13b17ed29a609c817d2055299e1f29040942b1b7c36e8ab515f6162450a4a438dba1b642a88543148529860b286f1800e1bc43a3476582761d9252fc5651f79296e1a5835905160e3c08986db194630a46238c7307d2292c33c8a6694b304e484f4a5786960d641458c6518c230444af8c3494a3150c2a884809457156c00386f10fc5283e009808293eb27d45078c6093eb27d4515444d8aaa150c1ae834b16aa07a41ff844c94971b7c525444d83720af45ad844d14a1284636f86d9142228da528c6df168609ac525cffd14c6044a511ca23171129160eb8ffc9487113423d864a947729843148ad0945b1b7c36e8af10c5229c2507d01718a927d6231846b1749121e36f8a0e871f0e3c5ca848704de30324d3c4f30dbe1b744d3867913ea2a742c48a7e934f1b7c36e86db134d28ae5da8c82941f283c8038aac9437150c2a8848117122dc45c08b5f16861aec2358a1289e71b7436c802909e6286c2c38aba94531a1c81b843494470d2c1ac828b16aa2e045ad895f8d76257a509c6dd0db200a457b8585142528866518c650dbe15442a18481177211ac1378a70943b0e0c4f8c0070f3220cc37249ef88c60e424f6c6df0dba27b453a8a570b0a29621c7c48704da0e3a4f6c6df0dba27bc4f8858313d9282e8068162941331cc62886d90aa2150c5d0848108d628f24ffca091416160c4ff4a1b8dba1b642798a1a94331aec2e748418dba1b6442047378d761cda50bc5430aa2120436f86d9194631948528bb908d6284656a85c3159d21064208a110c52189c5154a118db21b7442081130c5628f2502c8330fed00b61ac834b051600b40894a038b0628424f4caed0cf22bba3f2c7e50ab5269e5828a170b122ada4cec5550aa20ea24cdc67d0cf61bfa4c6c291045d259e2e385c50051252e09c902a9257160c56c492382520a8c06146078c0e184c2b4491184160262477c5210d9921065168a43147520f62e585850c61208e06280a890070c3435a47c1883e13f42ac478b884e02623b6c6db056a182c33746a985f21aa23b5c355068a00c2384c5e306ce115421e46ff8dfe004c38447318bce1a42396c74902c51cae0f181b88e372df45b886551701)))) (q (q (ReplayFast.packedGroup 6 0x1aec5c0492b94522dba46fc0bf06b20d2c14687a8805b050c61486bb00591e7e2a8854308f219d40a185550a960fe426f871b13ea1e7a3fbcfc907751e7e2aa854307f22a0c4b383e916ce31cc0f186bb14111c6e2a585430cea137c2a884790ec630541f48a8289e71e7c39384f30cea1c6c0dc81e3045e059c50d471b86ca19d42aa854b0a860b7427190410fb60ffa279c79f0e4e15442a184790cea17943fb81b903c627d438d84f28fef02fc2aa854b0a860b7411284e320820ffc3d4c1e3003205ea393c5510a8611e42aa83f913ea152c2a1867509be1b6454189e907d20b7463987270d762bba3cfc5510a8611e40a1835d06b2307461487630d7613cc5098655035a3f74612470f86ca15a2279c6750dba1b6c36c854b0a862bd457b86790cee2a3c575814f85ba138a0a1c6db0db21c3c2af8143029e27cc632414f829e02fc09c870f0dba157c36c864904c6191c22c879e829f050c387855f02ba0d641a5814f051613cc80d8c49148e044c6518bb9144211ac549479382261b7c36e85550a860fe463b8a63214a27fa279c14f0aa2150c23c815d06960d6414586df071e27d45728a38890f0b8c0dc41f980d629da0a7c15d0e1e050c4a68ca3029e32444ce84f2829f157c1ac834b029e07e20a1c70f028615847de8b5e82871c3c2af80bf0dba1b643d48487153a121c0a190ab13da13643c944878dba1c3c2af80bf0db2121c3d4c6490c8e116413181390f3f1e7c50683828f3f04e404444878e1e04e424382bd214e06e42ad826303ae1f747d78faa8dd71aec3754487890e1e4c255870f0ac2157c0ae81390aa2150c1ac834b09020a4421d822b133a053c30b879f0fee32323cfc4f30f5232723c9c70f0ac22b62243c70f0abe05741ac834b131a15442a18479028619d4387854b09c641041f2899d0f2627d41c18a7f0f421bdc243479393f63232243c15d02720d741ac9007090e05840d681d7029a06d20a1c15d017e1e4c3cf88df0dba1c3c2af80bf0db21e4c3cf864904c6315c09c892b210e08c40db81b9037605440eb814292571e4c6288c570cea057409c835d06b20af416e8bc9097a267449581ad1fba28523cfc67512351e4e0ae80bf0f26237c387855f0dba1b6405f87930c92098c09c879f05ba403a3cfc70f0abe1b7436c80bf0f26191c2a1864908b2098c2aa83f9027226743cf8a0d92ce427a3c9c79302ba28fa3c9c70f0abe05745068792947f0d2c1ac828b0aaa150c1fc8675071e296c35d811293db29d4525479f8abe057409c83830f321e7c41987cb0f4e1d1c51f89ed02fa053c0b1826304551e4e387855f0ac2152c33a854309ca1544240843f0a861544240854b0cea13942aa83f90dbe1b6439389f515062bbc2e08ae88e1f057405f870f0f26237e5ee864e8e631b6c36c87308f271c3c05f86dd0db215442a185eb0c8e11ec388c3670ad100b6014802d0ba61c42387c8df0e1e0d9c2aa85430f262b8c55f479382ba0d2c1ac88df017e0d9c2b485f10516178c80d86dd0aaa150c1fc879318ee31246518c91193e4294136865514c91e4e2aa854307f2057446f901b017e0d9c2b485f114ae178c0ae8a5b02ba0d2c1ac828b0dba1b6435d802d022609b46228c390caa1e4a387c70f21562a760dc81d702ba04e42ad87dd10661d0c1c78faa8e1f237c1b380bf0e1d28361ac834b1319246e6308c5718ca2a7435d802891bf057436d86d90aaa154450685670752246c46f8ae714ea2a9452b4ae78aa215541d4815d1236292c0dc4a7583ae28e246fc06b11bd246e2b38359069625344c688df8a96150c1b284df0db2237c6308c650d761c9c48d48df8a96150c1b284df0aaa0fe42a8847914ee1c9c46f88f706f6242251cc15d071e0d2c1ac828b0aa2150c23c89f50dbe29d2506c15d141a06e41a5835d14712b460768073001528362a8854308f2057436f83590696283414590ab05c6295c52581d7071e27d453aca7515a1292e0ae90ab05c615442a1847914ae0d2c1ac828b057a2b9c57689671082311c1c78a4a95db057452b85510a8611e457389f514212b9e0ae834b06b20a2c2a8854308f21b7c1f2838f13ea2b44572c1130b8629c2506c0bf0ad21b7436c854b0a86253416e85e509c628346308c5718ca2f2462a8c5d0d76195425d8b00941b150c2a5894d05ba138c2aa8a0d078a2b8e7de83fe941b253416e80bf0ad208940ae835d0696283451ccfbd03d128362a1854b09c6154423c855507f229dc51c884112ce2832565c13b15952b7e2f3868e95bb3ed43b04ac5817e1b7436c85510a862b12327c0bf0dba1b642a8854306b20d2c144864e95b315442a1855f1575266e614813b18221b6c36c85510a8611e460c876307061e6441987610f6a10d421884ab15b2087415e899b0d2630b256cc4410dba1b6c118838b184a19542fd8af495af0af47fe4ad5824603b2569c6db0db20b8c542869295a30e3c4fa8a90959f0284075414397ea060c0b2902302852b2e11a81428c9f11ec3274ac988d60e0a0a7c35d06b2053c0d64ac58bd63eca4a6c6db0db2253255dc481087d2a9e36e86d9154e3f7c0894aa78c4e18b45324aa585c61a424ffcabb1521263616e898c93db1b7c4ff89ed0b12161455249ed8dbe1b7456e8587154d13ce27985510a860d641a58481052227b42434ac18276) (ReplayFast.packedGroup 6 0x984503823507fe10320b2c6ff017e17a436e86d90c92098c2ad87dd0fbe20cc40b87430fde05940eb85c3036a06ec2dd416f8dba00b405f86d900ae17a432483670aaa150c1a9834b0e4e0d7438e8a0707fe2afc172816e86bb00a405f8057005a17a41b387270dba1b6432486cf0aaa152c2a1835d06962f747de83ff03d20f041e281b503720f8c21b805b044202aa393c02d0e4e1c740148a270ebe015c367845906ce1f6c39bc79f1f711c9e02b802d00521b3c22c83671f7a1e7c1c1879910661f747dd8b548c4f01045de4551802a05e2016c05706ce00b41c7c015001507e62b58a2f18b5053e0eb81b8805b015c1b385550aa2150c1ae83590696002c240829100260ffc0f48b81005a259c420411390921d52035c3671f79015e05f86dd0db215442a1814f1336053c0358057129a267202bc14f129a00a40358a270ebe15542a1805706ca044c1ff83c509562dbc4f78b80822700a4393806a80af00a40358a270aa2150c23c814f129a02fc36f86dd0db61b642aa854b07f2237c3cf811309c20b8c3488057037206dc2af81bb0b4a169c1cc817d02ce00b46238c9d18062b2c1bf8fb50e71044e035814f129a237c3cf85550a860fe436d86d90d260b8c4f4406b8aa2150c23c814f129a15541ac834b051607e461a8c61182209b4035811315a60fe401690110b82189c51641f983f2053c4a6834b06b20a2c2a8854308f21b7c4fa838f0226231c538873709562a146148c190b82401239bc94d0db61b6434982bd05c601ac5fb8c0c83f3053c4a68675005202fc36f86dd0db61b64495813903f20b8c348855f0b4a169c1cc817d13ea0e3c396440d949e1704526414f829e2d7c39b840d029e00a4404872716bd20260a78c6518c21aec630835906960a44501811289e704e4396414f829e13cc01480bf0dba1b642a8854308f6191c2af88088e6f00a4393c0bf0f2513ce206814f89e6053c5c4835906960a345ad8b810e6e2d0a0a7c029029e289c2a1855509e60ffc1af854b06ba0d4c1a5872706ca0f041e284e305ba06dc0ea805b02460392393c54306be152c1a584df0e4e263416e8ad4829f13cc51184f306960d740f485430aaa0ffc2a588f306ca0f140a781b891e713cc1a5835d03d2150c2aa83ff0aa211e43938a010f3e28423c9c1e3003206740bb44f389e61c6e1b28fbc89e715542a183f90e361cac4d388df06be150c1a584f28e37152c2a184df0aaa0fe41ac834b11e60a2c38d8c2d1892328c13687928e370d2c1ac828b0e3627fc1f48c7312be30e24ffc5510a8611e44fa8a8291e7152c2a184df0aaa0fe42a884790e4e280463b898d214a0b7450888f315a1267646f8b5e92370af40a1c1bb036d00a6014814316bd05be0dc816f0015050e0a18029182202fc3d48263123630d409d872b057a2fda48dc029028630444a6871d123513ce16e811e805313cc01486dd0db202fc2f4864708b2192413186db06be15542a1834b133a2534398868f17ba0af417184d7023e0fe44d3879f07061e644198761043e2d6a4d3c1e30032020a4cec0bf005213cc4ff8bdd140e2dc42a1855509e600a42f489ff017e2f7450383ff06ce1b7436c864708b219241a9834b141a2afc172899d0372059c4d38b88941b1e7c1c1879910661f745608b5a940f0d9c3ed49ff8052050c38e8c1d185a27fc5034a0985ba06e2503c4f300521b7436c80bf0bd2191c0a18c1d08b22ac24ffc6df0db604dc5f78fdd184a30844f9c69b0ba6247a279c029017e1b7436c85510a8613cc4cdc5e71f65193e09d900a89e715442a1847b0c9e2dc4279864f171200a436e86d90a8615541ff864b04c62b142a88b5b02762fdc15e81b902ce0ea44d34763896e400a327c029017e1b7436c85510a8613cc00c847b210a191a279c029081b2b1432740298db61b642068763005217b455b40298ec627cc206802902860d4c1a58c2d09e60b940dc81e317111d8e20689f306ca266c1e284ab0ec62d6c5b78b81027627ba3b1c9f311be10341b2899b078a12ac4f98143181a1d8c60c89fb82760e424cdc9f30a8615541ff83e511be27cc0a18c1d133630324f9c40d06ca00a40a1894d185a1f6c5c449ed86ca1f6a206c029028615542a8854307f224ac20688df0f3e2e04240835906960a3401649e98a86152c270855108f20d641a5828d13ea00b45668c8318e612e45f1498d8aaa150c1fc8c77214a27a2206c143005224ac2aa854307f215444a68ca318ee263485285f1081a08bc2408bb9142e11ac51b8167140d2636014894d1946050c49585550a860fe42a88479131a1e7c5008a1113d200b40b382dd140d27a62a1854b09c2154423c8c77190e280453c8be6931b15442a184790aaa0fe40f1903f18ee28048528a10925715542a183f90db61b642a88359069630a460a8c2d07d225341458c0d027600b423c85ed0d1e12ac26d855b17821f8c036c0411fad00b655386dd0db228ea014c029005a0d9c2a885430fb612044ce86d900da2e0449586bb073e2aca036cc8d0d762632014c143183a30a435d806d00511eb682187ac92572e042358b428f3f0fa45b344f386ce15542a18abf11be0ffa206c5f106ce15442a5854305ba139455d402d93ea13cc016879f125606e40f1840c931b290c014492b86ca150c2aa82bd11be0ffc1e284ab1256)) (q (ReplayFast.packedGroup 6 0x2e860088376973b060c0b04b998322055a149c01105252e5680a84329483290410e4b91802224aa5c6c263046208aa542c17d15092e2609b801116a92a8e5519040970342cc0a44b7d82fa2cba5bcc17d03762cba5b8c28d02f12dbe22387ca96cf20dc3434b5f86c642fa217c447085d2d6e00b839496ab42b41ba4b47a1721bfa5a1c6f71f552cee25b8434966f04e456d4b3384d629b2597c01102891ce639c8faf02c51bc63788162965b407c1db4b1983222c42379c6f306812c56008839f05252c4600a8176961f0e7c583c373160b43141bf4b0180f2048a182c109060a02a257dc4fb09c92bd60dc83c100f22bd257cc5ef209d2bde10385da95eb0ccc0904af38ba6284c2de4af18bda136c21e4aef873216a2576c3e9076d2bae231838295d31bbc1db4ae797522e9c1b04ae58d4e42e43bf4ae387920ddc1dc8ad9888212ac21e4ad584c605e2525c56d034e0e8c5258157072608344ff4ad384da058a568c27302c52b3622c877b888210ea3bcc77b0ef12b2e22c844108712b1626d8a109583098c7d542198b1a06ec10c4abb84de087a55bc367001529de2358a7695670c0c1008360945f1a5c34884ff145d2a9e5978b2d06c12a965ea8bd306c12a7622386029527111c6fb4a8f841a176a542c23102b129fe0b1817d14fd2a0e0d3815894ff280c0ac4a658aee299253cc6a309de0d624afc46712bd29de139863494eb118c1c04a7188360e4a532c19302ed298e37783b894b7069412a85ae94af1104527c4ab0865293621186ce949715b40d383a30b51291e218839908b20e52521c4591f5928fe1e4837694773f943764a399f82051251bc6970d1e0c0435b4a2f860e1ada516c2af0cdd20ce419860285270dcc8598144851f0a4c1a2828e944f075c534445d873a11741c04a2383ae3eaa510c26f14d9286e229843c942f09cc1368d2a942b12ac22c8a108c2f185c2b84a138fd6250a508c5ed087d28360cd81768fbb10c43db87b30dde3f141db87dd06e11f863f08372940f00744014a0384623e92500c4210bb527fe20d85da93eb411421949ef9fca087a4f4c5d30b1d267615e8352933719bc2d6498d8bc2259e2b58568907f09bc41f495f84e602ea4a6c3b712573f1c1b9408981123eb2491c3e906f9244600d8d2691e709cc7d548efa0ee02ea39ac7350681237e39a877890932894218902106da0e02420c3c911a520fe11a8fa48b1318cc2c4816290670af41ae482f8322054a3e5c7cb0ab5209661e8430902f02a430f84a90ce1205605c87150dd9203e810880b8ece3e92203c2ab05190e8620383a0901312a4054480784b2056a401c36300151ff611881528ff30cbc09147ef8462187a3f4c25105c11f9e23184671bb51f8e25c8393072a0f9422c83bb208a1e623efc30b0d6d1f761cc83e507251f667d28ff702911f5e3c7874d0b7d1f4e81487d1843618ca3e7c6990ba216e23e6c0fb00c90b862f782e104591f2e51284308f9341141dc47c78c4610c23e2c5e120611c4e7d2871301711e7e1db8fc706e11e6625c84348f1718d421a86b909561a5a3c4c12921350bde09482f68f0f13c440a4785855640023c1c12920751e0624789228d531b4c354477d8562416236ec6dd20cd197636a865c8cb71b5432d40f7825203da07ac12901e91b0636886c0810f04b404346598daa1962352c6d30d49051609b8144829304dc0a44147826e051a046c12d0119030e09580c2818304ac06046a78da61a9a355c6d30d551dee3eb87c88e6b1f5c39a40078ef6001a3b4c77b0ed11c663bd87188e0f1dec38347298f961ca238bc7cb0e2d1c163e587048eb7201c3ad4777904a1f123b9c8250ee51d8e41f87c68ebf20fc3bb47558ffa203a3a6c8170fdd1d0e41987e88e6f20bc4054731905e1f9a2adc7e30ab514ee3ec853a8e4f1f4c29d471d8fa214ea37fc7cf0a751be63e6853a86831e141a046f58f060d02003c6f5000d1b963728006822b049c08a408b825a022a36fc13b1fdd087609d821c82c704e40b1415f8272057a0b0c13902c1045e09381168db31b6447744a58dba129236dc6db10051b3e09a89108d9b04d43c546cb825a1be2364c6db20ad1b1e158905a813304d404c4109826204221e0c3650781048e0978122823f04bc08f45db8dbe176a2ecc6df0bb110ee1b3843a88730d9c21c439586c60e521c9c363072510f61b3843c887f0d9c21f43bf86ca0efa1e1c36507851ade36d86b68ce71b7433946b58db21b32338c6dd0ce119be36e866e8cdb1b74336466b8dba19aa08ec12f0239048609781208d671b6436546b18db21b22357c6d90d8d155636d86b48a971b6c35945438db61ac2206c6db0d5d1006184907887fb062c1e2c3410f020d7e412874c86bb1a6434a4359868214ec840878686a703ec075434b8efa0d020fcc3410f121e1a0b7c08f00c1059609c8fe6817f118c3b140578ab63ec43fc402d880215041fe4029817e1b6c36c835f0aaa150c1a58057005a17a40b2894d0e621a3c5ee82e309ae047c1fc89a716be015c0b286d9005a17a436d868f09ae00a405f83670ad215542a183f9129a2f741a586cf06be1cc4171811f134e15b43af84590e6d059602b802d0bd20d9c01480bf0dbe1b6c2aa854306b20d4c0b78c650b2a15a462e856d03f22fd462d86ff026e0594608871d186a) (q (ReplayFast.packedGroup 6 0x3c0477f83c9129a0e7c42f800aa17b1e5c0e683db2177103c84b815b036e06d464490ab85f642aa4a6c0050006253285bc2e301d542d609d813907d2217e42f8d66a16706dc0da90af864e42ae1018360a14f1e5c852c15b0562055a84fc2532131426e002800300a216f438387f2a133068c0ac5097839a103c158815a90bf006c77c41698f2e072c0b4880690af215c43185b310bd3ede00e8fb6a1270644840416982d22f02762c8a510f6012443141698f2e15bc09d81390396415c0db82ff05f60c04168815302d23c047838f030d360084452887b20663b14431508984b2324a840c1570606056283ec19302ad41e600e8396a0cf072c0db5063860206da47dc1cb0369226e2ae817887c3226c47c85b311f50f761f0854907b9416e45088e7113216cc475502b827604e478386bb1e09228645085b50b622292450d02b1141301609d81391e0e301477f50318ba62482815c5b7123d324664887969d8b01246724797826e04ec09c8ead0f2e3b142bd87a91aa93f9e17f81b69fbb1924328849b0ce53b1609d813702723ab476281e31aa9243629586b4919f233c486862d124d3b1609b813b02723ab47658ec5002a04dc09d81391d5a1e5c8288ebf20563f741c1879b206a1bbc7f383db000a05cc0dc81b51fd60af416c832b05b6390c76686bb106a223c3438ec10956033c1e1840110f940ae09d813708d637627eec137027604e47568fe707ca269c6aa4ec5826e04ec09c8ead0f2e2abe00a819902e51e5e09b813b07b604e4756902b03c640041ed813b026e04e4756902b03c600643cb82870af609fc8184797826e04ec75f83db02723ab48158fe703c600647ee8ecb0f2e05b40bb8feb064a1caa0b6c16d036a415c5ff820b06c11e5e7f3813b026e04e4756902b03c6006404183e504c6000c15582a9055e05dc6ec855d0ac615dc564846b1d8a1e5c55786551f8a3b2430f8441073e0dd282cc5771319415e0dc82fd0369414e7f58b10a09b14ac3595045859e410e07e80e4878b0f140c2503b833a2c42818cfeb02ed40b621482130bb540ae09d81371aa9407e35d8634a03b12643e0501b8d76246280bc2d1036d40461d18394a01f223433c888ea00315f400e9000a00f06d4192900585563fa2800c177055606e41928feb9fd606e27fdc32f1ff314a40914ff78a5a048a7f9c52302453f9e09b813b1fce35527f7c32902453fb60e781b69fcf04ec09b81391d5a1cac09b813b02723ab47f38199065204dc09d83db02723ab47f381e31fd706d47f4c20905fa0d827f3c13b026e04e475681e3003205dc0b9857d0af6098c3958ebf1d96042c09b813b193a37642358fb307ca0fa48208ec09fbf0aac1b0487790ee01244504c09831e414c2ae8176980b174c35d892097ff41940b94bfb838e06d25f8c0191fb92c7e09a8133002a2c7a5f5c12f02620b7407243db87b63f1a58fc1910065213e09a812f1fb90f6e220855306ae04d409883510aae15341ad8349026604dc00183db109e2fc458f805f014601741e3825103760ddc22b8bff0d922fec1ec878f0be21d342df869b180a135c16f8694909f04d4098813b10a240cc59343db87b6213c5f54851826204cc826484f801604cc098813b0272028c126801518110f6e02181350262155c2a68365109e21441ed804b10a52fae09b8139071e2faa7eec1e300f5216e024885a9fb31a342194fd7873200ea7e5c46520052fc609d813717e13f1e098813301493f0e2f8843a9f83106c7ddc20721193ede2be83929f6702ec1c187190f413ec624b8ca38a4a156264fc5ef04593276194852301c6047a315cfaf1f6a0e043158162993704e485646f1827209ac3784c97840a06d2572c49b0ce114e629985370a7219e418b8ae48dbb0ae436e459b86161552208c59b0821324e08280a2895312a43394c918ada056a646c5650ac2169a645c4d7078532260da8327036d321e27e850308792ace0cd827f02f100a60148ab28f8300a43e0477d80521df2641c02921111566014855886c300a41b0437d88c60df263fc4ab14cd31f61e38c7b87ca0f0263bc365217d31ce0be815e98e30af40dc4bfd8b7616e40dd8bfc98d70d9482a4c6986ca002a51acc2913c528ce0678998946328cc51a8677146131961f2837e98c306440bc4c5d82fa056262dc65518a9315e28d8323212d31562e9891c852705f41cc829298a3111c3e34c498a360c8c1ac4c4398860dda623d0290e8627a24d8c96d015e254a4d7c4db01cd25a64b489b101a626ba622c08f00691cbe1d88a2a81f30b8c0db40f5908603e407a40f781ee1b2c37e872e988704dc8564a0b8272282a620ca25086530e61358fa4986b0e641bf49ef857a27ba616c01b100530a654c80cd1345309600a8bc0984312e42194c1d80820eea60ccfcb076930560088372982341fc38e405780ae2862606c01d02f1300e6378fe51f4930062b090be97fb0f1c5fbc1b707860af4255868497eb075c0da4bf384622fbe07d80aa97cf3eac5f1c10b03ae020a5eec2dd01d928a635d8a288723119c1c84bd99fe22a225eac4d907852f461f180fb01cd275633b89d4979307540db4bc18ac2002a5dcc45508752ed600e8394976317b42b447d384de1f4a014cb5f00512eb600a819100712ea600b83928c5f1aec3174a13942616fa5d2c26d1521) (ReplayFast.packedGroup 6 0x122c29583e5027604e40288efb11fa09541b2879700061acc3ef8eff0b3615e45878ef88b3704e409d879700a23bec1b2825501c2122c29588fd0d661f7c77f83e50b361ae400187c51e063c042e985c90ffe1fd485887eb06e60ddc2fa8399073e247477c863b16b51f7e2b686e38ae6417a245c59b027604e40288efb01c223f435c82550f2e0f6c820848b083e3c04371868b036e06e40dd81cb038e075c1b088571dfe174c2de85cb0e0b28143f646e3827604e40288efb01c24104290868f91fa1aca245c0e1027204ec0288efb2082148427e88fd09161e5a2cdc13b0272014477d80e111fa09541b287970842166c82084fd0a42122e55c81b709161aca2cdc6e30a561acc2ec856d20bd038612a813b0272014477d80e1077a105c2cd868f027604e420b86e31e0e1e5c3ef87050ada21c67e08bfb21191c1609d81391e02014477d83650f2e0f6c2b488710a062ae485d83e28dc715cc2ec468f827204ec0288efb077a105c2cd8f0706ca3c043ef868f0a061b8c43885690ae61c1477f4871827604e42ef85e91e063bf434d844712051a3e09c813b00a23bec1de84170b361a3a3efc509168d1c1609c813b00a23bec1de84170b361c142848f012062174c56f4071840a01c404c4705882e1a3e3cb8ab90e0a06da2cdc79707b6179c34786970a120c0416d8ab9036a0f8c35b856f1299038612a81390276014477d83650f2e000c82084fd01c206dc0dd8ab91e02107c210859b0bce1a4434c87df0b7e16543e287f11dfe15e48588ef90f630e7c1b9459b827204ec0288efb0f2e06dc780904109fa3c1c2cd86e30f62174c77f8573034e16a242bc1a50cc616b23d8c8d9124219e448f46e38f2e04ec09c86e281c304e409d80511df6410427e879707b6038455c81b5064e122c1f1894d0ada3eec382c13902763c1c3cb8ab9036a0c9c1ed8f0107c62d1c4a686e38ade15b478189f31dfd122e09d813900a23bec3cb84fd157206d419384ab07b6000c26b83e31dfa25342b78f030813111c37140e1827204ec0288efb208213f421183d50842339478088ab035e038416882e30d1204241f0848b10ad038609c813b00a23bec21088ab064e06bc78083d519ca108c82084fd168e0f8442b840905ca0384245cec510ee16cc2e088a6881304ec09c82fb05fe324443b85d31dfd095609d813900a23bec3cb90a504aa102419382db06520b640da8e550802122c1de84fd1156108455c448ba056223c48c80cf10f9102609d813904aa06e40f28d6687db19e433e891684ab04ec09c879700a23bec12a81b71e02072c1ed81c706c206e485281e907da17442e98eff0812142c28484fd20821a4c03c902b01d200bc72a44098f2e06942b681b71572107c2d682b521310fb609c813b0f2e014477d81b71e02073467281b903ae06ec7828c071816001400185bd21361fb43f88a050e0a42c451285cb0b9a014c1b983770d7e40ac1f28409091613d482086f90956135c3d88efd07da19ae1bd843484ab429409d81391e0a1e5c12a88710a9e108478088ab035e22142b7856d1e063bfc3358c5a915722d445588b10b8e23e2455c5c30b8222aa442c79707b6429c0b490b302ad21c609c813b00a23bec82084fd0f2e0f6c55c81b5110a04ec09c80511df61e5c82084fd157206d4782856f0ada3c0c7808eff0caa21c47dd8c5490e319b415a82b902a50956852813b02723c140288efb0f2e105c4388f0711fe151c1eb850b0a0614246728f0104aa15bc2b68f031dfe19ac34d86551249095609d81391e023c1c782879707b624040da9057038e0d8412a8f030d3640ac49442558f2e09541c586690bb23012480c13b02723c041ed81af214e05a41b0902b15ee0814453887d0092215a47fc13b02721e5c20b8ab9036a21c48528f0511fe15b47808fc1180923fe3cb8417157206d41ed8885929a0f8a438c417214a1e5c1718885039a21c4462c53d07c5221609d813905a2105c0288efb077a42943cb83db036a22141f1894d0abe15bc364868e910b04ec09c8f050a8e140c284868f0abe17b42f090a71dfa3c0c337828b088e24044628629120921c609c813b1caa105c0288efb077a1e5c0e6840107c6140c284868f0bda178477e8f03088e21c447f80cf023e2212855c5210d161ac2852c13b0272014477d88fd121a1b6482048fd866a0cac0dc48b591fa24842e288b4a0cb0cb483250638d26407634b85e10d6d2d1e2cd90630aa92b7e35c8913027604e448f867715be3c1a574c3c120820e4c1cb88038a3a4072028c13b0272014485a83e910063be2470cc8903d1014609d8139000a01444708f010f1e0f24574494d839a103c84b90ab02b5238609d8003027228fc780485f968e1a9a10cc1b7036a055c0ad90a505f642ba028c3ab10be04e409d8ce50796253485e8005076e1e943f587030f4e1d0c1cc879700060f7447082191df20e7c77f81a702ae06ec0288085006e004c0164219827604e47808ce50f2e0864525c575002e292a10cc4410f2e001400182190f72097c0dd909900a616fc0778699014e18841c580c70bbe19c210cc797027204ec77f8f030bea174c10c85bc8beb17d42c185b8a17b04e409d84410f2e157c2b7856d1e060f7477f8447073e3bf477c843b08e211dc782866b0caa23a242fc13902761e5c85e85610ada))))) (q (q (q (ReplayFast.packedGroup 6 0x1160228b7f077a03442558935127e0f9409a81312006119402f8b16927f01145bf803d07ca0344255893f1f962e2a49fc04516fe0f940688545069212ac26e86b32006154c21583790a8a11ec1ab8135025e155c1a48133154e2fc45f582890c96004c01a80330b460ea249ac5570a8a2dfc022837907fd011602288c118d62d72460c135025e2fc2023c467145101165bf83bd127e23045a88b7f077a23041ad834903d203441ab8135025e04c4099800509563f046298beb03722d6415e828916262d04135900b12a626c40578047008a24d24a9c131026625740238952927f2dfc1de8fc1181e2dfc1de80d106ae04d40978131069204cc00284ab165200f45e38beb1862039415e8289173609ac80589b1008e011449f4c53962600f45a24b7f87820f1c0008b7f16720dda602cfab043e2ece0eb8c7096ff1e4480a80d1095610cc59cc4411f8d2cd6233864e954f118c2328bb288130004204428b873205f42d540d1981203445d48479077a0a2a068cc0901a200f45bf40d181a22c4a145c28b180a15cc81280d118120d941ab835106b60d240028c53007a2a9c59c84d70bd22cfc2b4856d15b62cd40ea8fd698a730141458573204a0344604836506a20d6c0028c531902135c26c85e917ca2f7c2b4856d15b607545ed8fd7a06a1a6c5fb4c8198122dfc09a812f002601ec0eb8bf107820f940998005182e156c4a5902702fa3f5c1bf4c059812154c09a8557026630145bf8ba91901314e8188c52a04b04d46048365051616546028b7f1752154c2ab81331903004c61ac3a9006930160688c09026a04bc099803d16262ea45f88b29164611e41f2801300f6075c4a0817d02c21d1c01a9027186925062a981350aae04cc1d4803a88f304d4097902485170344604854506ae04d4097835106b60d24145803d16262a9c5d48bf109ae2cfc3588b2316522cf42a9854506ae0d2435d8b170522120413990c2851703446048135025e3eec5bf8ba917e20a2c26c8bbf178e2f842a9854506ae04d40988349052212045c5827312810a2e5e98c5317d630ec64083570692305c145826d08f12ea609a812f00360fd403e44799902154c2a2813502620de423c8ba3128311ac4a0804513112dfe5b584d916890346604902b20de13645a28c09026a04c4819836520de002c5d4902b09ae01740dd805f078e15141a484ab16ea2e146028b7b0b2a1ac40688b7e9753005c2a981350aae04cc1d48ba9007541f60b08bbea0df40ac5b54ce5857a03924bfc13102663392068c12f0262001435d86eb01aa03444bf503189b22f1a815c71b1811408e81181449f770d5c1a8835b06922a9c26c8b1a98ab04d4098805c9813302462a8b6299cb08c40514c55981204d4098803f1626017c605c5570a9a0f62604cfbb0a8a04d409781310aae30241fc8081134e075c02f8c0b18262cac62a8b9e981704bc098803f00822c6c0728beb181530267dd8135025e04c400d807b109e075c672803f00823f045918b1b162e03945f582bd18113f0609a813100bd3eee09a812f002601f403d85450aae213c1fc8ce5026a04bc03e83e5078e12ac6034ce583ae04bc0988c13173e33945958c55807a2f340728beb057a3152672c357026a04c41ad8133206600cc01a83a3035910461ab813506b604cc0198035082206b2648c65f0c35302e15e81350262075c0d7805d1815316e2f4856898ab427461b4c0b962e2c8c604d09d164d301e0028c18980b00145d6c69b14252ea61ab835b002a06b21fdc0c107f60cfa5a3c2f90d4d2c3e2b5865f0b552c1e2f2822a947728ec10f4adf8882029a538c4410462029a166c5ef059a1a42525c2ad02f101c620e807093e70ac41548178929b093484848078396201a4a3c4bb086924861d18ba8923b00cc01c84270d9d240610182071919120e15384950182251c045447f890614fc23f48ff854e1962424d027109123e6297812291cf40a410d863491c712ec21948d9893e125c1ca41d38afa007427384e50a3e11d41cb41d183a2074c1b0468d88621a341ba4241a0de0902460c3f5078117762ee8a71211922d61008360916315ec82f48a188ca10c244dc441014922161e1841d10ef147c1ff485781f603923cbc191002a15b42bb8a650b5305645cc8179065a05a6154802880a301443cb83db02d2215c0ee81e30b5206dc24581cd0d9b005436682b3055a226c0ac4871839a06da366c0330d9a2eb2090c3370a5e048242bc16903711ffe27f85548bb30cc4359416980a20f6c2ec81dd03c206bc3ff816906c11ffe3cb8051031e17d612981528bb3014400a879700a230240da80510f2e0f6c0e581c706c20c942d4801502e516a63cb819100a1122e0db81b90396071c0f0836084ab35e41f48d7a81c315b483e40518f2e0f6c09d813900a23bec07083c70782122c12a856d1e020f4c672859b839a42ea245c13902761e5c0288efb01c20f1c1e18f0107a633940e681b71142019427f86890db5095620d887081c304ec09c80511df603841e082550916106c2ec448b827204ec12a8eff01c2239c2e98f0084ab1e5c52587970ada04ec09c80511df603841e083e50786147c1ed8ef904aa0e640d3908102ae05640e389ff0b5216b42b982b51e0a0d8483288fd118223b4316902b11c6322c24d847884ab000c58340e181c2) (ReplayFast.packedGroup 6 0xbe4524888b1851030609989610262264c09789cd0aa604941a0877f0e4242e42998a7d0dba14c454584f5091e03041ac45338e42124c06145318be6182461484f90d4d145e09a894503f607fc4fc838515290cee13c8135025e0494098859f0c6e03341758937067614c429b8533091e1224249849513b627744eb89e10a2e1614017863b0d5607e40fd81ff135a16844ef46ab8aa604bc151829f135a26e430886dc8c77154c1ab812f109a211436086250cde17cc304882a8b0b15141a4863b0d69145e097813106220c5c4df863d005d0cee0978637019a04d449b82eb0b3e0494098833b135a07ec1518517005e256c4ef86d7082a1aac18889bf0c7a27842c28965054607ec097813106a20d6c021804912d2030c0ea871f027a14d438646ab85461dda28bc59f054604d409780cd126e0bac09286d1062e1dda19dc12f0c6e033409a89370b3e09e4092813106a2153441386f306760a6c153829f137e27844dc838513be105431e802f0eda189431f89dd0a2e1b0442587d50d56222e30586b68edb04bc09880cd0c7a00bc09a8937082a0bac2a981250eda28b435589e30d2617cc65086a710861afc3ea463d8a8a0d2431e86b48de718dc066812f111604c4379831306220c5c4da89bf005e24c443ac545069221d2498c1670a8a0d5c1a8854d06b60d242aa86b70d4a06b435a86450f8921d635a89d10d651bce31b80cd026a04bc49b855706b61bcc0ff85db13bd20ae35389e28de718dc066859f024a209c17586f28b43155c1ad85a12119209e09786d70daa277c1c289e08dfb04c40998ade8c6f04c41a8854d026618dc4d186b70dfa182c30480a68eef07ec37946fd8a9a0d4409886371346155435b85e10be604bc4bb8315026a24c443a859f0aae0d6c4d082a7092a1ddc846899f03fe10544ac882b05d20b9c15f8983130a18542b4898b1302161432e8c3f104e093c37e81d5008602324c5c35706b6052c0d6816b037120ae0988135126207fc24a82a70daa17cc2a28125069207e4415898a92b304c431b89a30a9a0d444abd01d0aa91dde098854d06a2155435b85e110ea1a5c352c5450692165435a4637825e04c44bb8315026a24c42cf855705da18dc4d082a7092a1ddc352858112b21a643498495054e1b4c2a28125069207e441589568d4b1a6415384950eee1a4c3698131026a24c42a281250aae0d6c1a4908d133e07fc0fc834110561c84352895792ae196a352c8450d321a4c13c89970d4a195464a89d18bce1a524cbc13106b6155c846899f105604d44988415092a0a9c369812f12ee04944cb853b0183043c0604997892a15141a486a1131723fc4abc6250d691dde098812f04f215142ab835b069232643bb86b1005e262c2c0908d12ad262e097813112ee146c3698135126204944ad899f03fe10540fc835910561a8432e495b8aae0d6c2ed47778da604c409a8931024a155c31287770b02196c41581f912b307dc0ff8983151e267a3bbc279193204c42ab835b12b118de34c813104f2155c1ad86370d2632643bb8959a11a323c4abc5d3133d1dde13c871d826a04cc38e87770b4600ca3bbc135026600d238ec013170918de34c85530a8a0d5c1a486370d6219bc2f086948c6f1a64097813112ee167c13c86370c7a262c0568695176d09e62a283490cea1acc13c446d8e3a1ddc2364955826a04bc49981ff139d235e097813113a2033c4cb476f825e04c45194735825e04c40998955019e2562355c0cd09f2278a2cfc12f026204cc4ad80cd12ad0e162ab835b0b3e423213cc54d06a219d42aa812f026200bc51a909b13262a6427c89cd0a3604cc4b08135128a1b442a281250aae0d6c2ed8a950b8607fc20a85c114622a1c13c83f9070a1c9c37e808a870b12242498a8d070a29f213cc54d06a219d42aa8a352136155c1ad85db152a170409a894503fe170c35d812f139a04c44c98a9909f20be428d832302662584368812506922d0c2f9873503d2057435589f902ce294c056829b06961dbc13c46ab83fe0a8c0fc83fd108a174c3554735826a25142ab835b0bb62a540ff813113260be446b813312c204bc4e683db024a2ea40f18735183e174c3f286f71f56306c2ca8c26968715341a886750aaa28d484d8a87026a25142ab835b0bb62a540ff812f139a04c44c98a9905f2146c191813312c21b441ed8545024a42941ff81e30e6a307c34d87e51686308a60fcc59183e2a440578baa8e6b02b414d8735022d42961fa8b7b0d362dd251ac12f026219f433c8a34a13704bc0988677146728cc4e9508185520a42837d0050f420dfa63fc3710f1a1e447da901506fe31fc219503784020752165c2cb045940c616481b6a057147423d50258a020422805c2b50c2219ca802c139000d3f7e1ca8419072d3f5e2f386969f930f0c7d8c4172081320616e824d044e08b42af8a09036e0564100832d03963f7a635c441015530c616e81b6981314bc3584abf86ca2afa5cdc1e503be0d825cac22d055208ba5bfc149154f246c10e4a11857a06da4d8c32502b640142d7483580820fa47d68fc91069257620b85ed190e17b45088fb10879254e21990370d0924fe0f2808f06c2031401948df86860b6c47e9062822b0c5416388df022901160228c08926b0dfc5ca879c8dcf1b9c3da40d18f6a1ef47d787691809)) (q (ReplayFast.packedGroup 6 0x2f942ed89cf13be19ec4f34063821e033c046802f025e04c4074854506921ad42f3835d17b604bc09a855706b6176c49c86b9026217243fa87eb0b7216ec1e3804b0376018c58d40cf811a00bc097813101d20d442a680cf20c6155c1ad85db07ca04d409780d3010302045a240d3825e04d449c89df0d722f6c0eb83e5026a04c42e587f50fd616e42dd83c700960eb40dd83bf00c63362067c54506921a64067408d825e04c42ab835b011a176c4bc408d825e04c44bb896f01d200bc2a28349011a25f433d8be5019f1a4c060c9d10d690236097813101d200bc5ed85d317ae21a41a8854d0aaa1adc3529062805f04bc09880c1011a0364069895b12f221a409989510a8a0d2407880f3005e1ad432185950c8a25d44b680b11756174c5d3402f81e617cc07880cf0262030404680d9026a04bc069892d12b625e420a81ff0dae04cc4a8827907b604941a8854d005e418c18b8555193225f42e984ef05da1a9c6478843108a15dc2ba87d503f230ac631848909260a8c14d872c81e703c42b180cf0262030404680d9026a04bc069892d12b625e420a81ff0dae04cc4a882790aa60d5c1a8854d0d6e03cc4be8695005e13bc1768c99062e174c0888c8f092a15cc337897a81e3033c09880c1011a036409a812f01a624b44ad8979082a07fc36b88690266254413c855306ae0d442a680f10d6e25f427782ed01e600bc34983171932174c64781110912124c24a897512e225ec33785970c7215a2088c12f026604c44a88553024a1be41ac884705360a9c360896d12f6189451640f38a9a0d4435b887481e3033c09880c1011a036409a812f01a624b44ad8979082a07fc36b813312a209e409285f301e225f427782ed0d4e210c3ea848f091212544b9897512f618442c2896b005e0a7c29c40f18262030404680d9025e034c43483510a9a15542f080f10c2a15a2078c0c1011a03640698131025e21a40998607014d033e060808d01b204c409780d310d204cc2a283510a9a0d24287851312ea00bc35a86b30c82190c2b486950d6e184c30a80a6811b04d4097855706b6033c499808d082a176c4e7408d81821cd404688d7092a04940978131019e25bc27880f301e200bc289853b054e0442078c0c10e6a023446b8495054e03cc0978131019e25bc278812501e214ec088c723018503c6060808d11ae04bc09880cf12de13c439a850f0966272c24a812f110215141a8854d06921ad435986250c86190434a85690d6e17cc30988ff0f7e2722046c0f3025e033c060813102220234078850f0a26272c2c2802e81e704bc067888102620d442ab854d06b61b5c36886d3139e00bc4e9908d0d4a1ada046c12f019e04c44b780c10e6a154c1ab848f0912124c4e489cb1386161401780f312aa045c04686710ce6402c31f8609136e26ec3b782f3053e0c743c1408d81e6255409789cf022204d4499835b069204cc2c085a313560a8c046870b06be062c0ae85c30b8226cc4e381e900ee00ca08bc12f026a24cc098896f0aae1534021804b07c62712079c55706b603ca088c12f026a24cc2ab835b082a104c4e789c301e7167484640f1818204bc09880cf12de13c439a81250faa1bfc29d884320721c8c07889cf070a26ac15180c281e303040978131019e25bc278873504f20d442ab854d01e217cc35b876f0d5216c44e288050e9d03c6097813112de0d442a68b4713a61adc30589b7053e030a067c0f30a9a0d444ab813502620304067892f12b6265420a81ff025e03cc01786d101e2145439a8279024a1dbc34984ef1932174c647871d11ae0a9c24a83590faa1a8c414865c821f0d442a6906281e704c406080cf0aae0d6c07985db132903ce07880c10a2a033c39a854502620d442a683490d6a1acc31285e7021e235c24a811109de266435b85f301e623fc3218645103e26444c387330166045a088c0c10e6a125415381350262033c49784150dae145409283510a9a1f5441486590be61adc34a410f8a8a0d2435a81350262033c497841503fe1b5c28a873506ae04941a8854d06b618f42c28987132202b414d8bab0912174c573865f0d6e2ebc53c876e81e704c443683510a9a13bc2758999131e181c35b40f1826a04c406080cf125e1cd4097833d0646043418d802f130e256c31e899511ae105424140c18676155c1ad851702660cec4b080c1152e125415385310262264c09a8945025e273409281ff082a043c07980f112c9043e0998961026a251409789cd021a120a079c10f082a07fc1ac834101e61bec365410f83fe044408783fa818314c419d813312c204c44c98135128a04bc4e682790aa60d5c09283510a9a14dc06082a305360a7c4fc8a5314920e1431e8a95005e105428d84f50d6e19bc36e8c290c4a29f427c849318ad13d609989610262264c09789cd024a17cc308860b151630a427a848f10bd14c619d855706b61b5c28bc5db1529030619d859f0a6e145c09989610262264c09a8945025e273413c855306ae04941a8854d06b60d043bf833f0df61c8429990b906be29f406089f90f022a2c29886b70ce630a42c0859d09f21aa40c68a95027a10542d9808d143e010c0ea40c18676167c29b8517026a251413c83850182105454a459f825e27340988323063600bc31e8a528a6f04c419d8993025e27341a8854d05e2) (q (ReplayFast.packedGroup 6 0x81c85985ac876b0f241da48e790ea1ef43cc4815888236ec6cf8d75088e36a421d80a90156116405e80fb1a72353c020881504c609ac1158d8491af005c55b488b818a00e2440c4ab076921d6020800690db35ac3998d7090d3365c3998da4909b36243998d8e9097113c21d484989021274054484787aa0f02402c4410abe20146d44845802204dc1e4866b0ab6409c81083b30705210e8138a2510570e0c413c3e515452016402843a903f0b7c274481383762fd2406c1370c6d146e51f800110820f9428d4805815210f424e851d09011fd626b8c8b12ba410230ad027216218523f9c4fb0ab11f8e2ae837507322d6a397c011026e168c39790188fa7411c21847bf9b3a1ccc6da47bb8d4e3e923cbc01720211c4e6c5843b0e2634b23c3d07701711e0e25c80411fc51e060dd8a111f4d0ec61d884328eef08d461c476f85ba08b23b6c0ab0456421c13e8c828e9f27d41dc4735886612dc25c8d6505c234f2399c3c90b451b0600882350d811c4e054845904d608d405e87128e5b004409b8c6f0fca168c3aa873f0c0616dc0a447238d3616fa38fc3c9088210f405584ab01f63f440208d3c8e3b40143f2470d9aa6356409c8d5f0792156c858837706e20004420837b109119ae2ad8fd5216231bc80a83b50cd63052385c39f16a91c161e48d808e03111c6b58d771ae212dc51f83c90f1e102453146f3896e4062352c0111b2a363c34d86a48dbb1f9413586db8dee29b4366cbb31f551b060a481bb036e0af419d46ab8cc216b2354cff11fca2dfa353c2630c991a963018811101a204c858874d206a1cfc5d08bfd0b6a052233ec4010cf306dc337cc8905c91966008861c8caf073c80b4645858612ec327464387ae1562320c4e3005d18f611a863b858612ec520463989ae322c1eb8a368c6f40642d1862b89560f1c1e1461d88ca10c43da87b31f6a3f1430ac37718fa0e0a309d0a1086518463688c488c1704ec601416d826a05b2304c13b0fa5181e02087e28b7b04ec851433b826e3fd2188c311067516c60c886cc8b47004462145a18ade26c217bc2f905ed167e0f08bfe8b3b4004828459783ba2fea092c5730249045e2b981168b2313e45a3458580321c0229cc5f1087d14de2b98ab28a6717c482742a786560a9a298c57d20f1146e2ba89208a2f0cdc6044513866e23e2282c57d176913d658f879689530aec25444f1865642aa277c5f1045d13a62f8822c89cf143436d44b3873e18ac2c84495878e0f02249c6bb045a08ac15e82630dd6239c247c4ab08b210fa244c41d0131120e18584118a0a15521fdc39f18290f7e1a3835505110ede1648b9a870b13a429e84e686bb11ac1c0433d89fe152a14fc12b053e1dfa19dc2e7052e1bd218bc41907810a9e34582a38a421aca13cc2350f7610c20c5c94302231cdc30140f78d2a1a4c2f3890c81e70f947ed40d38bd211dc21f40818bca09441164077834e055a031c415011500be0a18063025e04c4074802f17b601dc5e680d3026a03dc5dd9033163600fc08880f317ca1a5434c85bf0fda1fc47d78fd5076e0f940978081168a269c83e40f3825e04c4074802f00ee034c5ed83db142619d4079812f026203a4017807701a615141a486b304f10446017812f026203a40be8135026600cc0098b4481ef00bc097813101d2018c07b869517ca03cc5ed807701a604440c585bf04f3187433b86791501062e03180f70d2a15141a486b2824b15ac32f85a4822f15ac32f85a68223004409a81330fe21fcc858873f06e62cbc1cc810f82fa00ea07bc12f026203a40178bdb00ee2f3406981330d3216fc3f887f321621cfc0088a3f14e20522079c077181503c650285ca8183050c5d64063825e04c4074802f00ee2f34069854506ae04d41a885570a9a0d6c1a485db01822f8435a90630aaa2f9435d806317be178c55284b7134a2a6c5618aff1606252417583df09f2010c07b4063825e04c4074802f17c21aec03b80d300c62f6c58683db0aa60d5c09a85f30d362eb433789a916122c0c4a78a9f05d2012458585d50cae1e1a060c55706b6176c5ed83db0a8a0d5c1a8854d0692179c2ef85e90aaa2f943598bdf154a1a6c25b8afd1606170460c4077825e04c4074802f17b60f6c1a8854d208206e40db83e50786075c0dd83c700ee1adc5ef80c101e2179c5d68be481e304bc09880e9005e0f6c2a283510a9a0d245f086b500ae418c5f240c1825e04c4074802f17b61a545f283db175901de5ed83c7036e06ec0dc81d707ca0d942a2855700ee2efc0f183ff0afa03042b4856b17ae174c84587050b7903061ed85e10bbe2f9402b8be080ef155c1ad81b903ae0f940db854d069205740f48ba900ee2f1c0608ab902ba0d9420840cf83062c52060c35706a20d6c1a485df0bc617945f08aa5178602362318ba480c700bc097813101d2018c067808d01820d942a683510d6e2f6c2e986a517ad0306097813101d200bc06981430181034e5e683c917b50306097813101d200bc0468bdb0d320f6c509408d819e02342a283490181033e087808d805e04bc09880e90a8a0d245f2808d0d66033c33d867913c9033e4ea89cc811b04bc09880e9005e2f942a683510aaa15141a489e313a619f435989ea8103075c09a812f07ca0202031c02f025e04c407483510aae15341ad80630aaa) (ReplayFast.packedGroup 6 0x354a425d0090861212612382df207e06dc1178847865a00a2386cd5b0e1a355a419cb81174120a604b8060820f041c0324105820a073c02e481587921e0a402cd91088e362a3f1cd7d088e360a39ac34706aa065c5b8471f866a1922321c3d50c8511c62af855d08e2236421d471388d6358a37ed0411f92328a36ec36104fe06640bc46bd8a460472330cd4507d2350a31cc333024518ae0998131014517f619a86b2881b13fc20645d98d72192228dc2350e59124e00e8bc088eb08d411b406d984a01b221cc62b08650fbe25c83b8846f08dc0a343d18abe15743268649093a149c23d4279846a004421882790f663fc47e281490b6e2e8211bc17d15aa3e9204ec2850455021e0ce803880db157c0438441013a08dc1f78137002201b46b98d9d18de156c3f28819204e3f541e88d910876116423b8dbb1a6e09cc43a901f1a9a2bc46de43d188820fa47d6837f08b20da4440843880db0f440368011026e11042af8c6f1fca10ec23b8475102a2fbc21e80a9015602f408384e50bb2157c220813718de10ec22c87150a36124a2eccd25107e207c6a0451b826e1f940088874892734bc13980b887a3004409b84411ad62fbc1c68d3e80db04dc220806d002204dc22087e517de0f446c488751a850f4609b855b204e157c6378fe5087611645f7843d0a3a02ac08384e51f5a34bc3bb83d080db157c6b58d6917de0fa421e8d3f0ab612ac03643ef846e02742af8d531ab204e438f8d5e846f0274220810f026e004411b8d9d17de35341c6c041145508de09b8441088e1f945f78d471b2e004409b8874821f35842238d5a813b1bf4220809d07de043c2b0855f087602ac005847508e2041c1c688470ab1043e09b8237021e04dc220855f092636f4637855b1032409c21d8d9108561bf422c838307ca41041e084c1099a0f542ac8d3708e62014139901e892711042af843b026e110437e855b204e157c21e84c1099a146c2ac83d509260f0228dc4731091124e22c810f085604dc220855f07ca124c1c18712892711641f2852507fe0e0c7e48d8f09561f8a1f7c09d026e08dc60083ee892336942238db487df04dc637855b0fca3f9480a902707de36446d3882b08ca34da1f7c6f70dfa11042af84471a621ddc6be822d04560b2405482d504c60ab41b08fab03922fd211bc6fd0882157c6b984471ada10ec05480ab087a116424e8107099a15641ea83c107ca0fbc7dc8d68813b1bf4220855f1aa6358409c84471ab61dec05480ab087a127408384cd0ab20f5436e8d5e810f021c46b8087013a0b8443685710b0221343df81370ab6409c3f280110abe08dc24884931b363eb422c851b1a960104802451b89b610fa249c7330e5a08d41e8c81f1af508de00881370ab642c41ba8c6f1fca2cdc81a86ef0abe0e7411b8d9b07d228f46a58d350eee1dbc6c042378b46004409b855b21620dd42058c6f0eaa157c399872d07a21a6c5b28b61046a08dc2fe8d7b09d2124c15e865b0d0220a435e87d4892336843998db885c3354c6ac81390ab642c41708d570ae2146c6af42e18272156c85883e91abe28fc0008840813b021c170809d0abe168c1e383c30782130426683ef09222dec33044918e6a027459b90350b460f1c1e083ef0786133426084ab191604dc6378fe50abe15c42c0849116ea36e42ec8db71a6a124c41f8d808923168c00881370ab642c41ba840b18de1d542af872d07a208d411b863915561a6c15e867f0bfa13a436886bb0d7a124432d8b57182118e65c28660821f157c31c84d720823f2483d409d802204dc2af855b0b461f9481390b1078e1cfc1ba83c307820e6426683e507fe1074087809d1b21043e2d183c707820f9400881370ab642c41ba83990fca1cfc813855f021e02746c7410f8b460f1c1e083e5078612ac00881370ab642c41ba839919161f9439f90270abe1cb411a87e3013b0e0c22c843b00c2017c0dd809d021e05123f1cd951af22aac15e84e88e6b1cd46b946618ab211c442545d988ee157c2ae83c30782322c26084cd07de156433086470bb2193239ac1370b460f1c1e18c8b095635dc6b8872d155608d415e84e91acd0b8604382e11aa51b761e18bd5191612ac69e8d6515560af416184e91aa90b8669381391abe1f9437b8b37206a1d346b0861d05c2355230ec1390db90b862af84e904560af41318fab05be359434d8bfd0b861a02043c2e1010e18744348735002204e42ad87cb216211643f147358e6a20cc397c72f1b3520ce3998d2e8edb118c3e5473582721cbc3e584651b11187609c85611ab6356463787e5202a1bdc3868d570c3a2444005461d8272406425c84b71a7a359439a8d5504d63eac0eb8486898f131c1e1408785c220cc60080871a6204e431b423988ae128c05140878272021c31b8d8a810f004430e8b6d16d2369c09c855f0ab6168c3f290b10c2a0f1c39f837508d6117c23483c307820e6c6d4851f07fe15242a780971b4a115c030872d07a206ec11a8237047214ec5978d7d0d3e05fc3b6808706b208040ec893c90670b8409c8d5b0e02355c2ae87cb08b21e5c2b847018272349c23287ca85c3354c6b98d6d121a35ac00881370abe35c43808a3f0f2a1e443b490150eaa21d42198d3f09560b846b3823510661b7a486c80d1ad923fe27d8503078523e60da8c8903d2)))) (q (q (ReplayFast.packedGroup 6 0x6e24ebc4b913ab0fa480149d388ca1e624e8c0bb01b2087a4e7c9cf0ada15bc71849cf9bc215ac6f249b7936e15b42b78f92939b0e7c38049cb93e21c023e4c04109721f244e4c4471841271e3d78aec938b00440078ce0938731947f049bf88ca04ec13586db13221ef438b9021086a035c05d49bb888e26646e449b9a04e1c024dbcee10ad63b7a4dac23500221aa609d86a893673a242b58e84936304ec51549ad8a5a047a4d5cd1f0ad6346a4d4c3d30386014a4bec137002225f42ad4939807a24e24d2c18320462e724d1c447114126861e98fbe933f00f4003472f82761cba4ccc701187a2282412c465088e20943804997873e24d62238c7f078e0f0c1e084ab07ca24d24cac37b0b91264e13589918e8e1d9c602498f958e001c1e387bd149e0f0a4c5c3d30f61261e01e9020930b0f4c0e18af293073ffc7d249818ece08724bec39f204e42c41bf8c7d0f6125ee235826f1f6525e605e80b492ef04e436d87e492eb0af45364969846a25a2234c23508d125ce26e904092e342b43d8496f8e72051a4b6c699058125ae1e38c7b06fd25a639e876716fd25961bf8c7d07f525860c1873d0e8e204e0a28813173925760eb88f28ffb252c3b4817d0ffa08724a7c183129d256e0bd82ab02ed209e2329027144a209c3df492d8f661ef47f8892c91df23bc3b04959850a31824abc08f00b925560d185f492a31a6c54e494f84d6058a4a4c0bd0171251613f817a927b08c40a34939800e24de3d087bd105524ce2328fcd0e0124c6427855d03c61ea42c290070e5524be39f892d8ed22dfa28dc4470a35248622385a28d5331bc35489429223078c0da4279888e09e2149c2930065193e3da864f121b41dc47cc0d50175175e13785d691cf010c03648d785860cea41dc7691075220623288e690db0b7c0db4869888e184e25c80410c25213629e854907f121261cf8b0507f51b263648694908b12ec80c47e3850a1ea23eac2850c991efe23283828dcf119437388a08e770ccc08f472fa1422282386ca630f1d16d61ba90c50e01163e1cf8ff11f8a1cc459783fb0b6a163a380c46507011a960e790308d3b019404b83d88cd714f42a3847a8cb707240db406d980201b230ac0fb014918466ce84471b2d12461648303036d117e6b984471ad901b6612806c87370ad433942e185f613ba0c5c3c10a3e138a087c28502e9030618182fb036d01b6036810f0316110406082e11aae36446c48d8f002204dc2af843d09560f241cd8af10c4e350a1cdc1370462365434d82c1037606dc15e8aaa85c303042af8441087611641708139073602246ce439b85c20304248839b002204e411889431fe205240dd81b7036a322432b82df04c20d540f44449824e18421cdc0110896112409c855f088210f4255843b08b208c44a18c6f0fca156c7f888370dee409c0a48147070206ec0bf81810736117a27bc42307b1117e1c181b7036a0af40eb8fab08be3eb46d044b58d361a12248c55f088210ec22c8d5902720222170c0c10882354c6b581370abe10ec22c8088858305242df874d0e7503062af8441087610f425584590462135c0608011058236446ca81371b1e1a6c4a18c6f1fe220dc0a4891b0d090b062af84410876116421e84ab09ae030400881370abe110421e843b0a3a11641188571058235cc5bd89430fca156c7f886f7204e05241c181bb07ca0f040da864303ae34dc23988f31b750b062208449089608c42af843b087a12ac28e84d909ae16041608011026e11644a18c6f0fca156c7f888370dee409c0a4814707060e040dd81f503020e641cd83e5078206dc0da8c89057a0bec0eb82e51f560b8422fc6870d0a1a6c3688519063a1a745b9835885c306dc17d8b850c86091c24d88f88583004409b8b4f16a635c469f8d770d36250c6378ff10e6e20dc0a481470bfe1a140e081bd054a0b041fe40c19aa635846ab8d651abe04e434d8c6f0ab620dc813868507020af41b480c0831701b4087818b1aae3644170884d1aad0b865ae82310fea1a920c5c06d03160b84118845f0f7d11a613585d488bf1cb46cd8011026e168c4a183c71fe205240dd81370fca0044032887501f6352a0c5c18b021d0d061238360831701b4118818b002204dc1a0845f16f636d43fa8dbd0b46250c6378ff10fd620dc0a485b50b6e2ff222fc06d046215c42c0872d16ee2dcc69a8011026e168c4a1855b1fe23f1439b8615028e0dd4300860308d6117c23481810736196c27b8c10868335cc3968d708317357c6a98139169635843fa8d650d36062a087c06d0e0220140878011026e08c42488341096a369c6cb89430fca3fc40a481bb0d8206dc3f1887505ba351a25ac137088e36741e48845085a19aa1a0c10f0e1a35b46d38341096a1f8a2eacfa50fb21d840dd8faf144606d225ac13718de3f943bb8d308683369c225844916da2da45b58491002204dc118855f128631bc3f28ff10fd620dc37b8149028e06ec0e081bd030206dc61881b5109234c415e8d4703ae36ac7d5869b04e22ff434283410baa12d43ea470d821e004411884471ae61c343f1860b04d634da386cb7b026e08c42af88491b7a250c6378ff1202a05240dd8d37186211944a38d4c8e0301b4380870d10d21efc118872d0e5d1c0603682310e0220346d2872d1b4d1c066ad8d570e02) (ReplayFast.packedGroup 6 0x298a4a9c4f51db511861b2838e88b708540658c5706ca41546ca40dd88c2116c09d84bb0586238c31d89530f6e1ecc3de86d305e61c947e28769043e02cc4cf80dc908b3f8c22c8573108a1e24531c7971ee51e6609d90190f3229b2422c4590f120d942b98595108924be3b48c91149e3594008892f046a36f2527c01b149d211609d87e5128640643b48fc509560f0c1e38377001e21145428c2a908b1e5c64847898276211206eca6301ba000427c837706ea102c3c44fe382761f2a648cf151db61ddc7c44c098bbe3242577cc0915dd3f66813896a9273003c49c4fd395fe340a7e6cedf187e3562586c26d02763e8c30590291f5e2c32577cfb51f5e0dfc57781609937036c21a4c95909e078c3958585036a0b6c0cd8fe8973300444b2c39f12c2326c81389648d1b004434646db88c609b436d8936963f097c31047c380221f0a3c3d093163e06445cc81c71929030e06187869f7f156c1d88a2a8007000c000901906de3f427dcc0d9017523be232826f1836193c06d80d711de2aea327c4650c9e10d2486c90d0f693ede001836c9893000c6244f7d88821882607ceaf181e166c6734d1f8bc21de24c9c139132533ce09c8a2a89e70e7c0c184f29947194c2d5436d8ab6409c231838106da1f2a53fc26b14fd2c3611882171619328624b864c83cf0a1c0f3817a816b049c09580b498ff12dc63f4c9987a633c264ac59f06c1323e2d582110bb531fe7ec8a3e98e7118c2184a8384be2a0a615cc2b18e531ee8138a250e020db44504c4988ca156c3e59027189131ce2cd8cf498cb010425c85bc8e3b1c741358c6f14da1c5447c4c6381961da46ca8f4718ae1cac2bd82bd15763e2a514c463145131862ef870e933f003c4cf45a98aee16a262ec5df0cbe186262cc59b1a192b567f28837043a2b543424c5783c6415c62b4b3584de2cd262bc72b0f520c941724c518bd615cc3874c4986da1c024eac465096e27525efc4b9008240645ef8fd0988712ec25c8f7290271bdc40940bf87d202fa61fc5770f2530f625d8f72987339fc3098f709853138c1e14c23801e308a516ca2d2041309e09c81371c81308e01e898e952b21d454a4c21859e06da60ec4b918392fe65fc8430952b12e454a4a45948a06da577c17d15dd1b3636689c0945b119c51646b5866e1ad2516c717144a28b25a7c26d02763e8c5a787e4983f0b0c51c484b88ce111c425883e9837119c137813b0dda16f438a8fe50176036455d4c1184de119c3224c098ba217323bcc46704de04ec3bc4c0582fa058a601c4b907212ffe1e58cee81e7156c51280f297bf0dbc515479981b628aa079c79909720104079498197be26025fec0411b2d2f7e09d902097b700f46594bbb888e28ee09d861293eb12e44fa83ee947304ec51d479f8e4a3f943cf492d888e28e23e1c235125a2722237c7c308dd18f6223863c81e7116407983968c830d242a6835105ca19025dac4b91e412ebe1e58ccc8e731ce40a24bab90da40fc4d2c1bb03ae2692409c18310252e9e29386b295d309bc5744a3784d609bc79447ef830604dc3f74a2d945a257a3f7c9431f463fc415e8143165d1de651b860b0c1211043f742c7897e1de41634ba59f56085c0a449f193e2191a4b6c23112d91f4e47984670fa52e86233826f027631bc5368715202a257c06c8434970b309c2cd8cf2930f003c4c347ef8ca61fba5c0c26f0ec92b0e25d8ac296f731bc40c901e96ef2d442cd8caa96eb119c4258aba962b2c7c58a4b73807e32aa5b8c5df16db197c30f4a27944e06e25b4c1cd0f712d6e1e985be9343003c4d04b579c9e111c1ca4b558cbe191a5a7c6f70d992d1e25e83b88907187c241861a96870d845cd8b2d85b206c258ad093163206445cc817902b208041968a6593e60d822d4ca65032616a2586cc5d02c52c2e4f980289613304c2cd8ce8960b0cc41444b0382762a168068a8495ff166c0e68c5495fb213c0f1859c950b09ac3058a8502c52b9e37b8ae695e30b0c5994ae99ba609ac7314ad58d322b52573cfa304da0af430581b915bf08c40eb8c7302b12b56118862095870b0c3754ab384d62982508ca110ade15b47be470d897201041e4870c954706ec07c4a9f82722b1a4c9d0211325203e135880e953b073452288709537003c6714a3b84d628ea54cc26314752a1e0088a86952f2a2c09b87e480db01b465c43b1800242c451283b106ed1c363868376952b1ef43d7879908b20e5c1f28c1c951b13741e146dd83ba1b72545c235125d2a1e09b8a2a946b09ac7874969946a25a2540c03d19611b760f086dc94fb04e409b8eae8fbb023c02f46278972189a3cfc0df0166087a1cac7dd08b20e541cb839907ca1e7a522c1b5057a291253cc65508ce1822531d06b086510e68588a2508720dda529c2310c15293e1fa8ba915d1292681983e2948f42c45128a39948e0dd251bc4670f9528d68588a2508722e82518c13f146128ce8208803078128c632985bb0d320e2a516c0d70869287e7b7856b1ed52846769856b1dad27e648d821e93e31934198904c90070ef47db88030a6127ae137901e93cf0fa459649e5808212e47e943ef80820fba3e4c3c90f91278e7f0807b037214b4194811e93c3060c51c49df88ca31421d9c4651456156c8138a250f7e0ecc21a49dd9e3215ac78e49db85b6)) (q (ReplayFast.packedGroup 6 0x1bb439785bd0e2a111c78e826b1f72116a06ac57300060d947de80d50a6e176422389df0e5e0f1c1e184ab0c9e09ac6a9856d16ed176600185730a6e358406e8cb88a6f057c09e836508ca196429b806d20bd14de215845f1b7a09ac32240d588ca04ec49c400381aa281c29b801101aa000c341860708ce09bc32289530bb204ec27a8c031d9d1a0e27a8ed88a6f035450385368c6f007457e45d986ca41622a8c577033a154229bc0d5019608542ec846704de191431b853718ca3dcc6c4863d803215dc64a45378aee0d944c685368c6f119c2bb863718ca3dbc6c4884b0b0a064c76746078c0e111c4258b75057a1cac27a8d568c6f119c1378365183618dc2238b75121a10c231bc7db1b21181e2bb87931b2114de62b8d9481ab000c06a8537001e00445af860708ce09bc3228ba10c6d181e6868b691db114de06a80030c7a15d41b1856b0276417429b846704de19143038d77149e300c79045378aea1a0c6ba801b149e14dc78f46838ad60d8c2ba905d02761a0c3d582c31f3a21d43d789e51f411eae1b18a3900823f3c6cf468384d615ac1b1857520ba293c42286451b7d18f606a85d908ce09bc32286070c6f15ac68f8f148c0f09bc09d8a2d0e8e1d9c3038faa8bb3000c2ec813b1ee221d43d789e51f05176600183651f7a364a06acb5f0bb2111c10a8003051e0354008800f085611fc065863708ce09bc5ba843114d60af43da9077017603640668a6f131213ec22b849f14aa06dc1b5840114b918de76c8d0d01bb15b457f40d58bb2111c00180cb0276037431b846716ea10c43da907701aa300c78440d581aa257a31bc13b1871037606e80030bb218dc215847f088e085414780cb0c7a119c1378b750f8e0af41e383c309a22bd44de80d581aa306a31ec0030276317c76c856d1846316231bc4470f76212c4718f708bb32d7c2ec460797662aea2ecc21500060a3c215847f1f0e119c13788c91f7a364206ecb5f0bb2000c303880501b9176600185d88c0f3e1c6088f888bb30d947de813b1b262b0c6ca415f888e238a06ec63d1ee5000e06e80030cbe15ac2b9819d1622045c2d5842515ed037600180dd02be004450385d882bf000c06e85730276057c00e8a948bb317643e484f51dad176627a8ed482bf037409d8815027621a47c0400380060374303801102be17642d4c56b0b5117662ec826b0d063aba2ecc56b0bce17641e489e513ea1eac2208fe514062db22ecc56b15063b520afc0dd02be15cc2ec415f8c0e004406e863702be3c443e1c7c91e1d18de2c0856d14221f2476a415f84d6004400780dd0c6e1f244e487b50f7a3ebc3b48fa5043e08c415e81b903ae057c0be81591da9181e00180dd0c0e197c2b585e70ae6085409d8c650c26116422090830c9a2db436182a90511181e06e860701ba1eee09d88690f330104788814f84d628e415e814f02760104530453782762a52001c0dd0a6e000c303c573108a31922ecc3a3002e181a29bc0dd0f7614dc001c4b9000514de29b84b9008215cc2c08bbb1422203c2ef8a3b08822db43cc825f1db514de25c85370f8615ac49785d908821e62497c56b15063b6a3e1c581100a28443e148058f9227243de8769146a087c1618f848f87003c31bced71a16069c2074537808204ec31b88690a6d1e662b587988f7715cc06e80410972004440287c3101e197c2ef856b027624bc2208b6d0462319481084590ece1eea497c56b042a17642198c630f79203e09d8f890586067400a8a9902f1201600880410f8614dc31bc56b0bbe12e40208a3b08822db411886371e2a1e6616189fa8c6f04ec40745379f12307c78840dd81ba14dc60085a986c61b8a29bc0dd0c6e160429b856d143e3db428d8ece8a6f037431b8c4d0ae614dc76787891e12417c00485a88f1309ac09d8fd308b6261c15e87470ece06e456f8fa48a6f037431b8c4d0ae6417c00487890a6e079c6c446a788b21a9a0f3c58503c6079c7f5478981ba18dc784826b0022179c2348f6f0f1211045298b6c8f1300443cc446988d23c2231bcc770c6d1b2611880aa8c6f0d942b9898d0b021e242b685e708c20d9421586371f7a201231bc13b0c6e238c80c84ab1d5e0f0c09d8c2319be195c59982bd0d91238e00889688c6f04ec31b8a108f130d94371468384be18ee0d390908bb3197c2ef82c3097615cc471863b0f6e1ef411890350ed2302410f869904c61764341463d85863dbc4ee844711c618ec3de82310ed2087c848826b03263c22249c2c311c61ef43b4821f04d6354c31e8d7288b7003c01e8a3881bb124c06e856b0ada116c7cd8ee50a363e6222dc56b0ada15cc3c4857308b51e263c48a4f125e1ef453184471b79298e218884588b21e5a3c4cf891db6146c7c24493858603742b5856d0b022ccc3c4884509262776767863d1edd21164ee863d1d611e262b5856d0ae630941618b33108a293c1618b330856117c3c448459d5e18f478840dd81ba111c4228a631ee63e6c542c3630b29298e2b98a630ae61c3c52785df1b79298e6308f88908b0374223844109760b0c599884513f63c745038f6e93f7177c5b68c5d04621a6410e883b90761a12422c46105862ccc2208573042a211422c89fb0bbe197c5b6864d0c8e0aa458249fb888e1e5c7884845897627ea06ec5731fc61164422846101ba) (q (ReplayFast.packedGroup 6 0xc7c46a82e90f751f1e75d86bb1d791eee42e8895025a014409b81390f7622ec1268d52878b04dc09c83c48f7707ac09b813b053a41b217ac2ef05ea22ec04d88728f6f080c10081dd00a21eac3d9c1370272354a3d5c24d02a51e7e1a3811a8f3314b447a85c7115e081c2e089128f2f04dc09c81dd1aa51e4e16e81b08f13084c04c478785aa0b7c35845a18bca093c11585a104591de62f1843c8e970cb410383608e17004409b870a8a070f0c21e843f0a061bf624b86fc8e7313ec24b851d0ab11cd6404861e8e5f00fc1e583b88cff12dc33f472381ca148c075472188b2194238ec1d714111bb61288bee8dbb069c4a645af84be16ba21cc44708711a367e4850b07c51a0e1e987228a2b197425f876310410b1e05d8435062a145416341718af61b720b6c17102d9196600a87868c9f003c4c5464586ca412a309c015162918462bd89588b630d542d842f78da60bda226c0110899181e2b58c088bb315ec3f145bd8ad63172249c367176111a62f4809c88bf004c62244078aea1e5a130c08f002600da0b7c2b304c1036e25582bd021603b206bc4ab01d9035605c85bd1f4902de5bc816e8007000c15f80b68187006400585650285000e05b83fd01aa119406b800f00060e7c4e68825126631ec3ce84b90ece1c544e8826b19d22da478e400387fa035400180c31e32274c3db86ef13ca3cb206bc0b707fa0354001813b110226fc78c839f104a272c78e803d0ade2c2205bc3fd01aa1194203839f139a24cc3ce84b90e2a3f944e8826308be02dc00884691ab102de23289331332110409d89cb01ae036c05b4469803229443d4445f81aa1194203839f126627343ce87151fca2744135813b0f4212e44cc844107fa3ac400885d91395101e1fe80d50006101c0088edf13a61edc37789e51ddd101e20383fd01aa000c09d88811b3204ec44088ef03ce3e52203c0d501860ff4001813b1e323ad4008888087fb31a400a80d508ca04ec20383fd073e27344cc89330f3a1e8438a8fe5133e2744135842b18d2004c5bb856f08bd101e06a846518d20ff41cf89cd12661e7425587151fca41041e183e5078e21244e8826b0026354a1fec36501aa000c061836d9f7a35ba06acb5f01aa0db415fc38f0aca15840048b1482871ea42c2872b03ce0c9420340d586da050c06a8011001e0ff40e68871036a0af40eb909d1e123c3c3e482be87fb050c06a800f0276340c3138d0886db050c06a801102763b3c3138ed4828711840a142bf981e3abc2b78f1084d309ac52240d596be03520a7cc010ad103560a7836d029e0afc13480031ed603547b88a791ede36242f082430ef10afe0a78269057e0db61fe82bd0e5604ec3138d8e857f079c6c4414f84d20afc0a7836d07fa0af4020813b0372075c3138f0f08b704ec559436d9d9e3c242b78788829f09a40a7836d07fa0af4020813b036e06ec31389e11e1d0ff625c804102763194374879f0dd90db6784818d84d606320a7c26900063dac7868041029d0afe134813b057e0db422383fd0c2636221fec269088e04ec3098ecf1e121e241c6c5611f790db609d838d1edd0afe13482bf0f7611a215fc2690f323dba134c46104d1079e2bd801903c6213c4a281e684d32d7c0a142659f7a35a20c6c94f03061d1439c8fe513f1050e30e871b1ad103566218f711ee60b0c59a4087884a2a3a001c00301aa15dc10a819d002a2c442a88735065a0a3415782ad0066021c213800b0bb63232001c1430022003c06a8577000613d40ce855104c611943228b110b0a359400a8b4b1952195c36e41438286000c09d888111de03540c68577033a16146cf4143831a000c09d888101aa15dc232858109ea067400a8b110aa2161413186451f9a2d8c6d086dd028615ac32f81170b5610945479016828704ec4408b6516c2030c232842b0c223674450872f046a050c3de406d807a01b2121c019126106361b2838f01ab160400180c301aa0634121856d001e2e140d38c7b04de05643b38a028487004409d836d1d75063606a8003027622042c080c311de3c7c1b28fbd1ae9030e06189be81ab160400180d5018600440c682430ad62a0c75889d30f6e1bbc4f28eb6848716040618011001e090c2b681a7081e33a467887c919dd090e75c8eb10f923ada0c6c3651f7a000c06a800f0022160406183650b2a06342238573048615b46a94243a0be2ddc2498ebc831b33c406e8eb881870044232826b18f61d1c3b38fab02c6087c7d281ef057e0a740c687510e961c848388243134620943da839d0185050e38c873f0ed2051c0a4845b043a07d41328269057e0ff206ac003137e03542ef856b027622042b980cb0e1e050c01e8d6b19d2177c2b585730e1e304c009808f15fe3ac4303844118ba2db418382571736278a303c08f0026119445087c70d1a1ecc1e383991fe205bc5bc8036828703542ef856b0ae61c3c00189bf02762204810872f0ece11045b6823104be087475882bd02860e222ecc0db01ae1c643b480b7843a02dc2dec231017a02a229bcc7d06e5116e47c821e81ab000c06a845b027622042328537088e268c3da87b30f7a41dc7d78fc50ed22a2c1ba83990b7a3ef42b085d914fe2c222ecc0131d6233841358949188916f66b58d590ada29fa29bc13b1102119438e8f1c88b704ec4408465007a) (ReplayFast.packedGroup 6 0x22c37d87508277014403182df05aa02c409b813904ee3aea031c0b1010a014409b813900c60cb4198828305d607c2031c0b100a207dc1168063010a0f6c1548029036d018e46a8137027202c45f68be9010a01441ed88af207e06c418982771d7609f409d889503de076c3ae81130df607fc45d830306c2082c106885d00c6244a0ffc2e70f7504ee02880b1036207dc1ed877d045902c602681e303720214028828104f60f6c164836105ba01342ec81e3207e1abc48c88af0b8e170c47a8913042626b45f84085809a01441ed81371196021409d81ff207e0a6413a85d920a2048c0dc81b505aa3fa423f86af056e241c48c88650c5a02c46f3427580a207fc81f8085026e04e413a85eb03723aec16a827684eb0214028813b03fe40fc11482d504ee09d214cc5f1045509de3128139026e3af4357901a84eb04ec0428051026e04e475d82418bd608aa0ffc13b010a013402881e303ca08ac0fbc137027201442f585ef03fa07c675d901b1d7904ee0fb813b009a01441ed818789222e6a0b3c2d5037104ee042804d02760ac402883db03720b547f5413b919622bc18c8051026e04ec09c889503de0a640ed875906be1dcc0c382770246091c02882510c4a160409b81390cda3ae432a8914824700640b9408580a20934042411b83fe2222042c8cb009a01441ed8241047a0b5408d808510ca048c3ac8167115e2e6c0d782b7053d059e1ed813903b6059c0f583608247021443288cb047a046c02882df11760a5c09d81390ee609dc31281f10576048c48a88890c5207fe28b891883e3232c11e813b11760a5c830805105aa09041ed813706c2071c0f84085919608f408d805105aa22ec14b8241009a0f6c09c812b010a2e6c1b088af03d6071c0ed889f053e044c177821106961b5c4894085919608f408d88bb052e04dc09d80850eea1dc43ad907102ce22bc0d781f183fe227a0b3c3550272076c0f781f303e22254489885d034a10a4846411b80a20b7c16a831d06362464444852f0d65021602882d505ba04ec09c812304ea2224058811f0a52241a026c05102ce046c0268249048101360b38051049a046c11e804d07b6014416a836102ce046c04281af048a056c1048050853f0554104c55f0455046e0b38085009a01441ed832d05360d8412282ab02362354096c1af02a5046e0268085065a0f6c028816705360d8415789150daa046c4448245055a219445d812d02760b9c18a829f04121d7c162429b8592419a120c2c9044d08f61138050841322240938085065a059c096804d00a20f6c1b08295048a0abc15588bb122a08ec48b820905be06bc0aa856f0a850826444805117ba235443880cd10e607ee286810882370cb402883db1902046a0b3c051026e04e46a9816703f63fec1428539120e349c6b184671ab5059e09b8d27026e01445ee8d3d11122d3409c8d531692059c0968085009a0f6c086820906c20a5413d88cb015a219415d82b3056e245445d8895047a0b9c17788d5035e227a11ec137027604e437a877f067e14d48388773030e08f432a8276847704dc09d82f30bee0902104c13700a22f7469e8889059223540668873061240c402841ff85de08ea0fec5eb0bde1aba0fdc167009a01441ed82f5044e07dc125836083ef091c0284167810a04dc09c8166825b021409b813903fa04b40b3c1e11aa504b6096885d03f6225404281f7113e06bc0fe805107b604dc09c877d044e059c6a941fd810a04b442e81fb112a01340fe8345211d07f6096885d03ee227c0fd88950296072c04281af11aa07fc489804d00a20f6c09c83610e96122c19a822915ee24642f785490aaa0fb46bb412d85d2244c0fe889510aa00840054121815a375a042c8af010a07cc0f8891305d22172042c8af0242013402883db026e04e4209888903b61d641af8773010a0b2416a8361052a048c46582ab030a2252091c29500a204ec09c827504ee02cc0568625120e219415d89150c5224642938786810b22bc09c812104122174209888903b61d5c3af8113025a013417583db0276235409188730536139c48b86d305da0d2c14a808506c10a6e18481b0810b04ec45781210826222409c820910ba076c3ab875f11aa048c439875b022604b417580851196235427389170da60bb4188834b11760a6c04d8864810b2354209888900a22f74175813906620a0448c8d3f1aee033404283ec882706e417ac05105ba4122090c05106420c4c18f891911aa222416e812085d301341744209809a0bac10488ae85d740fc02842098412244c174c4290bb508262e185c5123223d447e904c83130b740754123819a0bac162408589ce21ca026c04d10ba084c48987b7115e0d1c02885c30b8a246447a903f209901363db88af069e07ac0288139010a22541048211113e1e4c489879f11120c7c0ed875d0df61b2c0218049009a21cc472850b021102161a380850246144c3cc8918810b0d540be87b7115e07ac09b813911120c7c0ed875d0eb21bec1af80851aa6022c0c481851622104c2c082a50af623742528914810b1edc457813903d6222418f81db022604b40e3889f0b2e2d4c6948085119602b414c886505ea0d2a042c89f0f6e22bc09c81eb11120c7c0ed811302fa04b4042805116a60ba411088bb05de1eee14e834a85d3227c3db88af1112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13404282a7035e049c16f8ebd05ba309c0238afb09ca3ac47e1850109fe13f422c88351d5e11dc0c2812111da21f44948905114e22fc2db804f0bf60bda095c12b070905a60938139026e014404282df019a3af416e8c27008e0af402680050e362bec1c28eb11f86116441a8eaf003611dc041818507ca1a1c3d683ba824f021464e804c819b02140268c9d024e014404282d505920f6c06681e317e205a413d816d06c2083c2c24169824e03345f881e300a2021416a82c907b6048c1078aaf06c1049e04282a7009903360238051010a0b7c16a82c905ba01341ed8137019a06bc0ee836104f6049c3b5801d02f227cc0cd82990bba0e14271880309fe416c6af412780a2021416a82c907b603340ee836104f6011c16f82dd009a049c271813b848e0a62093c27b0a8e152427d84fd07fe0f041c285f108760a6424082b51f5103361ed859d024e03340238051010a0b5416483db08f612042f8828508d215ec3248175056a1df48594127808e153c1ff812703690336023805107b604dc08980cd0276106c20c8505030e05a46b14187921e22b42e1890a82d304dc693813708d6355a09dc59d07fd03360288113026e14c4066404780a2021416f82d505920b7402683db026e14f428f85210a46147402384cd02d207c414c813b134e074c089827b06c20774066c0cd1aae1c4c693413b82760214026851f0a42011c0b4805107b606d40c383b70f65061e042804d0a3e1484291851d008e05a402881f105320b7c09b813904fa0ab46eb8185030d04ee042804d0a3e148409d41f1810a013428f852100a20b5416481f1035e01441ed88ab041a0d020f8c051048e0214026851f0a42011c0b4805105aa0b241ed8361036a0edc3cb416980a2093402882d505920f6c14c813b02a60aac1b08203042222aa09dc541035e049e54788aa808f0134290851f0a82014404282df05ba0e141e0804702d20d541228127034a04ec0d7908d115504ee0238169009a147c028808505be0b741c283c1048a04ec115804707b6157c10c4169810a014416f82dd009a0e1428f83c1008e04ec16a82c907b60d840e390b3049a0a7a09dc05105aa0b241ed8221024e0aac7f490b2824f150429e8ab902a502c602882d505920f6c2cb836104f6014416a83db0162157c111821902b206bc0c78fea81630f6c02882c905aa08ac122813a808f013428e852100a2011c05881138bd60a142bd8650816301440268523008e147c1ed808505be0b741c28a33134e04dc6ad804d0a46147c4d381371ac6013428e851f0a4204dc05887e7019b23c448785c7115902c6026851d0a461484028808505aa0b241ed8137035e07741b0829504f61f9c443890f113a231c09386d1064618a446782b5057222e444982ef03ea0f12023c051010a0b7c02685230a3e0af41ed813702723af475987b3141e0edc05880471d7502c628e852100a217ac13e864b056a08aa023c1370272011c6eb40ad89de42042744085816201340dc811302d207c40668085026e04e46eb867500a20d0c196833509de08bc75985e50bd60cf475d8185058a119c468890f015a147423e849d10cd03360dc81f1026e04e405880cd1d7907ae014886c819b06e402885ef019a0cb411740cd837205a404280b180a206e40f081dd07b603341b0827b0161033602881eb03ee033213bc13704ee09d449442c5a01e21fa066c1b903c2013402882850db20334166829d861640c2066c0510372078402682850db2044c0b481f1026e08b42f290431aca033409b829d0d36358214ec1371abd09de726869b1c9d033609b81b706120c2c43d888d1252236c06682758d7639420ffc051048a09ec11e41f180a207c4113822d0abe1e140ac41f1849a01420b4c04d0372044c0b44187911e219c057890e82d3078c02883db03e207fc0b48121030a17ac11782a9030d05a60f2805107b617bc4368169045d04860f282a3024107fe02883db20ce09145cd4121911e078c1ed8137027207dc5cd82a905662344090886683ef124402841f180a2079411681fd0bca157c8438c9f044e078c09b81390f0a0a441a682af067a07c449488bf124e17dc84c8eb883e30144116855f210e327c0ac8185826e04e43e341138372013402883db0a460ccc08981851902047a0c2c07900e6078c199852300a20f6c09b8139030a2e6c5ca85630bd617bc2f881fd1bae3aec75e8eb308ce1aec487847f08fa12641c9418580a206140f5c491044d06161a681e3066601441488491210d04ae27184fd0781044e0dc83331fe60132058c247044d02160f48201036d0156105805503a9018e072832f045d013605881b900a2013403180b120ce02141ed8b9b048a0aac0ac855f045902c60318085009a01441ed82c905aa04ac05881130277165c1b0412b80a20b5416483db04fa2e6c5fd8360823701ec4d6807e8227021402882d5052202c602882df016222bc0898321063e046a089c0850556225405888af03de0ab4432812b055e245436a829500a2088445d82df0272076c11d8113122e0d2c27382f110e502c604282ab00a208840968063810a013402883db026e04e4058806305aa0b7c09d83b704ee09f475d413b80a20214031822111760b5416483db027609f41b081b503d60f6c09b81391fd2082c106889510ba244c14e8415030a) (ReplayFast.packedGroup 6 0x12ec7684071800a12ac8208525009e014402480cd0162158c09382250f520b242f586b10bca0f6c1e18071009a04dc23e85470a9604ac13b812d8976356a095c1371ac9049e0288049019a001425590410a4a02c42f5856307b60f0c03880471f92013c0dc81b70e5610041ff847d003a127458580a6819b0b5483440b187b6014400284ab078601c482085250092049c06682b5055202c48268fa908f90336024812700a203341ed800509560f0c03890410a4a0d840ee859d03720884058847a824f014406683db000a12ac1e18071045609ec142847f06c207742ce40cd8592030411640b189360f6c028800509560f0c0389041009208ac117849105aa41347d4847f0b3a15f400e81dd14c901c62f880708093013c0268005095601441ed81370272309c75e84bd09763ac40248eb280e3012c64386fc809f0014255805107b62f740278071019a0cbc0588029186102c6504805080e30144123804f80a20b7400284ab01d62f7402683db026e04e42748227065e28240db820106120d8413d8ebd1d6612dc75890410a5a2c02026c05107b632040268051048a049c02782ab02a5013e02680b100e20144122800509560f6c09c8299009e0f0c7e483e30412166a093c04d069a02c403881cd021201441228005095604e409383c3009e0a6415680a2824f073455c8fb107b902c605881fe82433c6c1e98ce880e301440268245000a12ac03883c311fe142c05540cd80a200142558bdd05ba0f6c1138a09036e0ccc0144085849e2c1a026c05107b601340e381cb06c20b54042832d049a08f2042c16700a10136028829b009901c60288005095604e402785f11435013e0278f2b1cb612f478b404f809e12ec25b8e58809f2ed4732404d80a20f6c85987aa809717c421e40498be2140a023c8ff0df9001602883db0272013404282dd05920b5416f8047009e04840958071204a0124002804b06c2071c09380cd19e23cc41e9905b042604b2066c04f00a2021416a82c907b6012c1b081c70199049e0278051010a0b5416483db00960d840e382df009a0cf4066d0b30199012e028808505be0b2402687ff00a2013c122804d010a0b7416f80470242012400282c900e240940958139009604ec14c81af055603340938f308277014412282950272012c2f8813b053213c415582af193a05a40338c991e6105a6475886f116e22a4476889111d2220c3698129064607bc11d404b89c613ec0554049809e02c4042400580a2021416f82c9009a17cc19e82dd00e24094023812102560014024804b20b6106c1e98853025a3ef43c4404b800a0124027804d00a2021416e82df008e048409582c90be60cf4038902505aa0f6c0e38361048a012c57d8385053205a415788bd120617e4492404b80a2013c04282d505920f6c0e38361000a012402682dd05be011c090812b0be60cf4038902506ca05a40258fbd091105a6028824507a622dc2fb88e90576028a025c87b11d6012c4314005809e0134028808505ba0b7c16485f3067a01c481282d5057a0f6c002813916422c9466a8cf519de12d434d8839105a21ec39487eb01be049c0dd81af038e16ec4598361063e07cc14a8245117a0bc437a875b03b5049e0268051010a0b7416f8047024204ac82d81b508362bda038c04d00a2021416e82df008e0484095804f039a0194030850109ca31a4126802102a501260278051010a0b2416a83db00920d840e381b500a2021416483db02722e6c6b840498092014404282dd059201340219025009e0b7c0238245055e0aec14c84e309f6029a024c051010a0b2402782d507b6049c02481c706c20144122909900a2091409c855f0ada08ac796827d0caa3cca024c04d00a2021416e82df009e048416485f3067a049c0219025009201c40da404980a23b142fb824d02d22164024886a825b226442d886e825713f41de84e4824f014404282dd0592013402190250242013c02382df10f201441ed824d01562bec27d80a3077a128c4748559009610744304121809e011c028808505be0b5416482dd009a0f6c095812106c2091414c82ab025a049a0b4c897114617dc452412780a2021416a82c907b604841b0804d05ba0b7c023812b009e091414c82ad036a073481280a2824305b4028808502d2013c2cb81c7009a049c27882df059204e4090416d97f6013a0b4c04f038e077c0da4127809a014404282dd05be011c095804f05aa0b241ed813b06c2071c09383b70369049e0278051010a0b5416483db009a0b7416f8047025604ec1b081c7024d04ee122827d0531049e0da804d010a0a9c02882d505be013c1648139035e02c40f481218406081c066833d1ae20f846bb8d730d3624a42e0891e819b093c2b78154809f04dc09c80cd1aa604e409b8051010a0b7c0668ebd057a05a40eb812107ca013c75d818514321a1c41b87fa809f04841f28051010a033416f82dd009a04dc09c804f070a3acc1fa8a7d1f96375a027c051010a0b241ed8169173609f4090804d054e011c027829909820fc415a855908e6192a090c04d010a05a402882c907b62e6c16e804705be04ac090827d027504860288137027203340b4804d010a0a9c16483db1736049c16f8ebd057a3aec0c2888f02421a1c14c883104c60ab410d8dd710ce02bc80f404f80a204dc09c80cd02d2)) (q (ReplayFast.packedGroup 6 0x2d140218c5306ca003c12283c3078212ac1f28b5f16ba0f8417582e10f423ebc39280df01660e3c5a840b3870e04d4099906f07320e0c01d80b318090fe6142855087db214458e4245857a00bc4288fc106a20d6c5e4402f825e04c40178ce5005e0e1c21484e3008a09141fc8c3707da304c51c800f08f22caa1f6c4e1071d091601784e3008a12ac23e8245082a3f04593800f026204cc44d83ec848b3f0424482450a6a003c0088b1c8a6b04c40998007052e1ef43b3843314e2087223ec02f082a138c0658fc1187601147dd800f052e1d9c4bf821c885300bc0978131085201140734429805e0eac214847d08f23ef4589447d805e003c1e5855b096500be1a4835105ca15142a6802f09ca06e41e0804508fa14d42cdc00f062914d629a8fc1162514d61b38aa0896710741dc447988f23f02252c251103d11460c184b2870f04d409883870a6a2c5a1c3c35106922d042528b9f007e03cc228838705ca21445c7800d06290e1e5a084a501e611445cf803f0c5608c45f58b97001e0e1a228c5450a9a00bc22884e4894b2d042528b8b007a166c5c7800d026a04bc5f88cf31725167639f82cc8b3712945c58b410c5608c44288b970b3608741de87668b370b0c0798bb6894b18ac271845107f212ac15e8ba317d612945cb4589801a0d022adc4ab09c514d602f8479849e3152228c12f026203921fcc4d909c50e1e15e8980806303cc1ad8349207e00c41b18c01209503ce09a8133002611e40798535070e00d2079c55b002604d40978bf106ae04c42ab854d06b603cc5af894107f206b45248c8a81e7004c2c48535175203cc09a812f17e22ea42cd801300f6075c22840f3973e2e8c0798415171511461358ad708a1166e5c98c17000610545df45898ab6004c09a85530aae04cc61a8ba90026114420a82df186e2f0c0798c3a8ab7156c29ac5351f79156e09a801302660e8c01a454b9f5e0a6a2a1c29712c114d61b2800907f114ae2f782df045d143616f84ee89c30d941b3841509c10fe62a28135025e155c1fc807c89c315142a6836506ce1382285c7491f55141680a82c48a073ed414d44f18022051a248c4910869139e14b880a89c704bc09880e6897f0af425a44a5826204cc118889b1481124600387bc8913154c2a684571f8d11f62a2864088a3151409781310a9a00bc07284e08853151409781310a9a0d9c26f80e6883b1bbc1704175832615dc0ba441b90320b1220cc37f000e1e8220ac545025e04c42a680e701ca0b8c26f424f98160d9412790410a8a155c0058fbd002e0ffa127c1bb078e01141278011026a04cc11f82e907323fc45be803a800b00145de4413800a1db2044c00501110fd60028b6e87e700147df43ed800a263a1f0c005133d0f6e0028b7a878b001451643bd800a261a079c00501e50ede00286f2876700145ef43ad800a189a1cdc00513410e4e0028ae0872300141c84389800a26121afc00507650d2e0028970868300141c4433d800a1e0a191c00510e90c7e0028880863b0014558431b800a2eb218cc00514250c560028a2a8627001480c4311800a3f6a181c005188d0bde00287ca80af001402b42f5800a2bca179c0050dd50bc600288d285db001442042eb800a1b92174c0050dc10b8600286e8859b00143f242c5800a31ba15ac00512850a7e0028ada853b00142ad429b800a40a214bc0052041001e0028006852b001450e4277800a2aaa13ac0051fa1093e2ab854d1572302c1de84791695091612f862a847f00143f0423d800a2b1a11dc005183108260c7824504120562112c4a11011088e1268298844312ac3844213850a0b84234410f8af6043a108c24d02a9083e2bd8285040d08363388ae5094210ea103c179040605ea09bc5430ffe04dc2aa41ff893a128c21d41f78bd63ea408981f589360e6a04ec5eb013907ce6b583e91ad107c60a5814d0c4101de2b6807683df0a5c10b823e83d707ac73a8c3d1ed107ae0ed8f79097a39da0edc4b9096e3a020e9c3ad09da1bfc3b184be830f00541444185840600ca0b6c325052105a628686b682cf07340d8413b838e067c0ab413984422b3c025413788a21de2083cc550ab2190c083412d855221b4423903e8257086c7d78fb508c609b42c48a74824f09f4123822a80a3159c115822d0556320a027c56b08aa1de42f1843b16e2147439a8480809b028c0548507021101262ba8568800b0f6c02880490bde0b7c0278005207e2e545cd4005809e012400284ab00a20b7c2f7869707b601340938229066206dc45a81b8824f0124175804d00920014255805105be17bc34b83db066a07aa038c2df15f101360268049068a0d540f482ea809b013c02880490bde0b7c1ed804d03c207741b0827b045d013e02880490bde001425582df053a1a52026c051207e012609b8005009a013c03880cd06ce01243ed8137009e013469e8137000a01340388127097a3562093c137009a3592066c0cd1ca6392425b8e46819b41d425e84bb1db901c6024804f000a12ac0289041019a01c40f183f720ae06d4093811f17e1049e02883db04160d84058c27b155d01c60248005095641047e4807106ca41541ff4071800a12ac03880492082013c026852b07ee0fcc02881130956014429c8137025602c40938e491b8209d4232890e824f04dc09640b19c8a) (q (ReplayFast.packedGroup 6 0x151c27242878a1a04b440f427f850e09fc127442188422a3a3b1d0b1144a24b23afc5e9087d1d761cf834b1fb20a720e8c24f03a2067e0cf8152847f0f2411f47358e6a3ef469447358eba0d9c6f883651bde0fcc1b38df106ca37bc39a8dc3075a37d239ac75d06ca37bc15a82cd1fe21da439a8cc1007e0c5239ac3670e6a11045f7823104a2097c6f58b7f1bad1d762b0800f0022330457f8dd68eb7097c05547598bd612ca3abc2dd044d1d46009808f02351d3e1cf89e88e9700fc1e582f0839f0d340e785fa8e9300742be81768e7703ec02e46d98db2286203ec07d0e7601fa39cc36705c6121c00580ed00e61ce2077c7031f8a014c1bb80ef18d51ce61998ff885a70b4c34845198da2146429d435d8a060d7219fc6d106420cfa39aca931be11a2634487fe8e5315042a7847a8e4b00fc13a41358abe04d2195c64d0c920cac5d34207840e05ec4f985588e2b03ec051471387922e441dc46ff8bc62c7a37ec55d0ac6187a37dc3230f5d1bd625583128c830e7c3208aac8de70fc41e046eb83fe0ff2374c46717f2257a357c1930b5d141e28384568a23094458343d1888e0eda13dc4a907a108a6192832f01c908462ac833301c907f61cf851082d70e7c53a4085845202142ae816b04210216114833503fa082413d86b3174e1abc29f82850faa0384042867284f70b7c13d46d9956a0e0a13dc33503fa413a114c33504120804127830b035e00a40fe8229050a1b6434a86ae841309ec10446e58bde1b52107c5eb024e005404e857b050a083c117855902f50e5e1cb8fdf0a3e13ec46c82ea86c3071c47e824e8407080c1aa834706c1035638a8fe501a901261b180488943128465046e18ae62d5236ac2df092308b4248822e8d9f2b2456e8aba88e717a421e843b098211cc175452d8a5a2afa248c2a9092206e2365c4bd04e91b1e2be8c0c8d6309fc14381d08d0f03e44d284868ce30f4c1a5466d8e7a13c2213c0390066109c1d4465d87a6070c160465587922eba321c0e71fde03aa320c4590ef60dd22fdc1b7036a0b6416785fa8c5b0f241a5462b87d21442314c3e905d9189e0c184f08a6f409c858853706fd180626e90b68bef157c26c85f7087d17ee0ee824e8bf3131450d43058c021cdc15a4135826a10fa052c305014917de2af84d9008e10f22eec49d0149175e29c804700951716564846b0f3a20644f545c1879a0c6a19bc5ef215204b43b7411f866e047a0b8c01502e108e61b38239015516de1b383650a43148426f45a185fa166616d824e8ab7178c5dc42a18542197208fc52f023d156617d8327049d155e25b827481ef25cc26e82e301ed154e2818a748a9b175c55d454596ce0b1229ac26d1bb107be17381ee8a6337b46fc84631be11446281837e89c70a6c7da8cf3075e0dfa270c011147d100e1e58f4c83a7144420181d289672aa43b782dd1412091c248c1b7065a00a2245c57d0a623f7c28f82ea89133eac4fe80ba81e3174c078829a832b06540cc824e88fb0d34158804c88f30e7c1b8402f805e1682023c02f008d04b6017812c88e300bc39c4429805e414a20ac02f168505c60178170881300bc3fa43fd805e190a1f6c02f1901074601781d087c700bc245439b805e2e6a1c3c02f127d0d860178fea86b700bc8594357805e3fa210cc02f043100a6017802886a300bc3e04349805e1df2175c02f0ab1093e0178360847f1024223874e826b00bc2ae83970a3e3f7c21d84710fe504c64af8be311e504be1bb81079f8a0ad204cc0990d9e325a079c57b205d02ce28187be80630fa451e402f806200bc12785530a8a155c2a6810707c501161cf823e808717c422a82510c4100c6605802f805e00c40078fc1008500c60178045151a0e1c2a2855707860f0407984d716d62d141fe8b5900620ffa057c465052901160598045015e00bc097813102690116017812f0262011409ac9af082901160598bcd079604d4022803f09c62f32059c0b3007a0bac1e5813485d702cc01e8351026b2ce411e41338d8e00ea059c02f08f2010e0798b12805f00bc02180b3026611e409a812f167e2cac1758b1306461ebc51e83e500fa006c1f48b288267010c017847902660bae00883ec826711e401780430166032c1c383c107ca0f0c02282eb0be204d4097813316262ea45f88b2916460a54837839f08d611641cc8b31167a00ec2b98c510b3227c2059c043005e2fac057c4791635010e02180b3015e00fc01e8bcc815f15142a6804301661394007802f026a04bc1a48bf1015e2f345f28bbf079612cc25b8bd30096110454f40af808602cc017812f0a8a1534272800f070e04cc1ab835b085211f464284b9015d0d6e0178043016615142a684e506ae003c63a835b18ce012c220839b18d90d6e1c3812f026612ec057c49113b202bc4b1435787960d461e98c6c86930d241e58b628693003c1ab835106b60d2424484e1179a2f9455284b7096513865b1833d16d512262a2854d09ca10a60258441085111f625e84b28853003c11e40b397d600ba021c02f17d600bc02182eb118217c405942eb8a8a153461440b380860d242a286b30166091600780df807a0c52059cba9001e0e1c5e38bbf07860f0402283e5052e1d1c059826304e62f848378295073e11645eb85730ca102ce09a812f1f56075c009807a8087) (ReplayFast.packedGroup 6 0x18d43198443088a1afc1528514829f16d474685e100920d8c2be814e8bab111c0088235148e19b22dac88100921aec14e82c5053e409c40c8a7b0b6a3a142ea8e75139a37222eac17d0e921b1c0eb8263107916d602488810aa2098c1ed845908c6101c73a44f388ca0bda093ca0b059a098c39f893d160d012672c8049024e22042798e850b6a2d7c73a839f0baa26ec74445d58b5e05f450545b584c6210437444f38dba21ca093ce4716be39d40938e8909e6372444084471346119437387b51a8a0f9483b8faf00262f9c05d44f384c61ba444081271d12111c4378240824f22043e981271d0a13cc2328dc8824f22040938e6900221f4c2ea82310ae6197c2b587870882372423285b48fa7049c374c8831cd116d614587b51141049e2ef85f30022220412881270a22020413182831b9211942798e85136615cc32f888d0c0e16d41808399049e06a42d5404996be01222a5c459080d01267458e59009239a41368881085639d4231828f08fe152a024c88100923a242238e8b1cb22d7c73a8dc90dce1f4c37483e503ae042c5078d448a97232443f404990fa3a2c72c80490a963a12449c251112614422a5c1830a9501267458511009211041288893810202a4062816c809317942b580491cea104c440489188821e1a447c7870822181a446c44104a21e1a444c44711020bdc2338dc8910f0f4c097454b9b92152c568448d8bd215b42464773863a3a12396c367071d05d6220872c81c305d43b980e090e721cc734488384d63722145cfb51f5e0e04145816290df08c443748819d060d9c43fcfbd1a8921f60178e468e2315ac2f1871090f709440274397802e0e5a43cc3d305e921d6137860a90e737242b68b0290df1cb474342d78bd20b5a436c3650b2905de0bb8af7022d21ae2b088699f7a34f2433c24f032e0a42432c4b70e49218e1f4874a90c312dc25e8e6a90bf08c4077485d8bd210f4023875e860b111c182430d84da260c7d541fb861a07ea3ddc34f03d111ce2f48473099a10f2208c30108211bf6161821c87e30fc43dd4499893e12647e146199ea61a6c7a643078ac61bf4183861890b717c424848599b4a174c6d14307860e155242ac41f0751214e2f189668a9b1aec2a643578be20d5c24847d585d623fc239435b93fe28041e043578faa0b2416a835706b521467108e1f0d363892427d0370371130e2f684c31435212e7f781b88edb1ebc3b648478a2614a216bc57b01a611dc16b843a908b110406a4841849a090241cc22f05f608aa419c01115351df6266877c8c47041c1b9442f888e188c2174831888e1f4a416c78712da16f2410c3c90b7d13e670a84471c1d04a609484f910bd186e2f086ad0c35205615882b7014d077e1e4892b076900a60ef81e5005215640db48138082329a048c24f07360242278c18309e1067e0e3819e8123004c048811a855f115415741dd83ba203e164824e9017157c2ae8b19049a20bc0d7822c85af007416b44f1856a0b347f886f709e220260b1823104c60a623c4c45907b51dee2af902721621dec1c0450b84d60e7c2858aad03ae1e744f781b88ef711643bd8788900b2f040098cb68d1300440cac7a9059905ee0bc817b03c20652157c55f087a15ac1168689055d1f5e27083c90fad200e1b385948ff7118c3fbc29d144a251a165c24b05951fd62318936826b11dc09a463f802233ca157c5f108760a641c582af0c7e08321b8d027216225ac1b847f387920a74858837085c30b8400386ef0edb1e54571449d893a1db23f3c36321291f96158855880b3016452647e3861640da3f0c2b300511f5615582b105311f3e24c847a8f97065458847c78abe0ab4159822a8f830b54093824e8a430fa456445178a2e039407685010a411ef613689908f770fdc17546cd84da1b3208ac3eb02291e663cc872b07ca0af436747b79a7e01046b547b3893a117a3d6c2b714951eae3d58f5d097a3d223d5c4b909763d4a2c4c03d0b1105a61868168885305ec4ad90650851173650285cc8f531cfc4094589838616223cfc32900f50e1e1c38105811e04123ccd041134e327439545a5991e16923bec4c105d518c61e48a3f06e611041cc81248b5b2b4c136817d0c620cc632985ac8547197c370864d06620a8a103c2630481027604e8285040e08ba35bc1b90cae0e6a16bc4fb11b20b5a307c257104511e61cf8479159a0e020fac60f03e908461a3821089ff13fc35b438783be0e1a39ccae90ef9136e26d87388d970104365465d801e19721b0c1cb06c107de14281f681eb0be407a448b80822d1a16bc01d0915018e16b8062833715ac0cd46e18bbe1b823cbc57714191e2600883748f0f15ac5b84611802a1842344c3010d111ad62bb903a8a5f14bc35a4729802220ca1c3c013070d19a632f85df0ad618641838b708a4f19342938648833715dc0cd86690b4d1776232831c88e31ca423845298ca2192433587290a52126c1754591840a2382282c5050869125e24b85dc85a71ab416940f58b2213e407a45318a621e1c78984651e511e1e233846b1e151e16703826d1c751e0e715826d1c011dfe24f80a88efb370c1368dd28df309cc7b2446f88de1be23bac4d505d51dce19380288ee30cd4014476d89fa147417541258b7a1f3c0924045801e01123b5c3e90fee3eb2272c51d0902)))) (q (q (ReplayFast.packedGroup 6 0x37322cec39f0c55143616f8e9a840f0b1415a90151fe214340c18627141608c4103450d9d3639e44d18dcc884b02d400d801700922d7c21280110092143415285719cfa0d7c6e84425931a15ac32f8011084a1b9432f80110bce39ec737851587e611043c3823101121a9c305444591ce204a1cac1ab006502de05b8260802f01241ca8e4b1c9a0f2428a8001002e39141cf89e6802f14540008e4d0792111400b8b568a2b39341e482a51c9e11141a58e44888b0d8c222439580920e547228e4d07920a7c14e86ef0e9a42c41fd800115d90fee15283fa872b0d8c72683c9088a393c22382a50002005c1ca43fb8c62393a152c447050f041c51f401b80920a1c00d8e491d1e00441528e77073e1ea44b087a10f2a0a5c1bf83af07f50a966168d4680370a1c152801b092600441b385150baa17ba28ac36707f104d62ce8514803702d41438493026a006c2f384770876034c2b886170c1a193432386c30d16421c1ef9012850f1abc1438e491d261b944da8e6a8b6b179c36a42878d5e1ac414383670e9e26d42da474f9f7a3532173c36705cd101e23b84068d5f02d4024865f0ad61abc72480111d22417c212c739037606d40eb89010e923ebc0b0817d022e16ac21285da8e931e343f686308e730f24008882d08821f5c39486990462181a374c26305151abe35780b48dcf1d3485886308d5f15ac1b386e28c132814577433f82fa328a096cb8d028d02d60968049016a1824728833f1cfe3aac7518677853a3f541629015056a3f1425b83c9076a30541bd8b3a8c1304b405a8b5f009218241629015017e2cec2338dc68c1301243198e808a970b1480a854b167502d605a860889c70e7c00884e30695182674a856980d6353a272c29b1f5e253c6e9433f985a353a05ac0b51cb604b419f8e4104c639940248e5f0c121ccc72a84410be215a219fc0b51cb604b47208e5f1cca139419f8e550c1301241e482cd0e661da422085690bc6398411a8781063515a63c4843a867f397c19f8e6489cb390472f8e65067e1ce472a433f89de0af402487330882012c0b2c4ab05e502d60968049016a098c0b28e491d2e0ad47e2829b04360b3437b8b5f1cee058c0be8e91079230546a3839904c2336c3a5872503860dec18c86770c690596096816516be0cfa22ec0f510410cfe147817f86ce01240bf82e79f7a352a150c3670bdd05fe3998441009613947e1416586ce21ac2b485f1051d02d60bf80b51c923a3c0c182cd0dee2b446e540b58d622d7c14d8faf05421abc0b280b485430b3439f8367053208c431383f882ff01240bf82cd05361bdc7da8b5f1d220f246a38e771b9611fc2358273159223cc52e83e503ae3f841ee417f8d7e2d7c2c086e7016b0d9c35782cd0ed20a6c10d8faf20ee3ed42f785b50d8e11747d5816308d61ddc55d818102fe18d430480b50c160b9c19f907f05411b9e166873f053208c454481bb06ce1b1c14d8faf17ea23ca363cfbd1a491afe72486b180d634f2228c7431cda114473346af84da09cc6e2440184c6282a096c12d080106ce51181b2825b04b4147466d87961c9456c85a28bdf3ef46a14045879600fc022450d85be3a82096c5ef02590b7e22383f2825b0b7c096822c880301245af84011cfe394473180110a1a3a743168ea28a1b3944008850d06be374a286ce950a1a39c474a8e51059a1da42958ea70eee374a295c56b092510065af8049080214ac72b457d8c5a397a295ce41002211d472d835f1b8511d61b38fbd1a7d10060248475080219b4319852b0af919b67258e4508c60c72200c475009219b4295840103a618ce231808883a739ec0e98e7c880317844c680090802118c14d82c504364054319846305363ed41c183e51f5e41dc6a081311b89100673d8e6707921ccc136860b1f46230c2208231057a02ac20081b68cdb3914231829b058a086c80a8d3d0a563ef472185670c6709b44ba878a8c2318b474845d5873e1dec4b0457d9cf21fbc73345159cf239f473382350c4d11d628a852b0afa0a6c7d785b504da11d22dacfbd1a8115f602483671d2239ac1e4826d056a230c5058fc507ba05f460a839904c2351a28ac52b169e390a23acfab03ae31c47d1444590d641721fccfbd1a910df60c18a0a854b21ac24941d3879224820a7cfcf1a9901260e9814f11020a9474482c5053a3f9480a80491cea268c6e440499102111c024857b003a18440c88e690d8e291c131800f1f4a336411886b1105d0a960a781d3009215ec2b7861283a7220474581d311123a220e9c8811d16053c0e98e7508c61dcc357804884f308c444888a0829f391c440814f1d0e11147448447054a39d43858e851b920a9473a88810092119413c83f91cd10a96152817d06f91116743847503a639d42228e850b1e0ad2222c049033a111223ac88102fa37245af8e75088a17747424445809215ec6e488810cbe15ac2d5839913720a721bec0490af6220400e85d51cd202762f5809c854b2204024857b002200743638763050a1cf43b384751cd1053e7238e8b1d0e053c74488891101053e745814f00920ad439881d31cea1d3c7428c3f1a89074e5038048829f22040088bcb179e16d4162829d202a2064813814f1cea118c1528e850e160e7c1a5844306fa074c21a42a59102118c2f980490b0215441318c73086a) (ReplayFast.packedGroup 6 0x80e2c881b4835b32b40018ca481932d7c1574037806a00dc064820303590abe38d82af0dca35e41cbc0031a590246048839b13b50cc614b87bc855f10241b28b5f055d0c065ec82b485af0d94157cfbd1b15084e22d8e2683b7005c0248b5f03b60b5c2ce82ae83b70c0434482d683a7012400b81d30af215ec16b81db0b3a395a0edc1db0092005c0e9857905ae183418041db83a6012400b85790af60b5c18084f103b6395a0e9c21303a60b5c18080170092076c157ce570aca0e3a109c9f7002d074e16b830103a601241988213055e138c73f42af8fde0aba109c2d706020cc41cb818305363ebc5698212872f1394738433185ae13c4180c0170aca21a216bc1d3002e15941fc42af9ce2114414d4213985a35020edc39f0ac60a743859027088210ec22c892283a7005c10985750ae601240ed81d31d2a04d46e941d38aea076c0e980488427005c2b985690092084c2b2829d204e1484363404380861c2404083010ffd09062e88330842715d40ed41a99f8606a402541db8aca17ba0e9c29b1f6a0fa47d68ac908c6372a0d4c45909561daa069c4671675005e0d480d3002e074c0ed8213002a0272109c1e70092084c02480111a82352c14e851b056a42c41208d4c84270fa40fe8d4881e7027400480f283b706a400b81e71a79074e0d48017140e079c6a141a981a606a40e98049002e18cc0088d4f1d4618b461f8e9c83a706a40698017009239440e980bf1ca5074e69e872b03c60b6c16887ca8353034c00b804903520e8c73f81d31d02076c17982bd04250a861e5872483bb119c48441d38022005c02481dd0dca399c73d81d30e6617842208015001608dc2b0860f0462205a109c72b1a85077631e8d428353005c5038e4482ff003c15240d382fe034c00b81e71a8d034e00b817f0092084c0d480d306ce0e5c0ee40d381a60a82109c2af02fe005c0cb82d70bd20d9c3588a8703ba030c02483c90cc2301c56c873283bb1f6c6a54197850a084c277805105aa198c12781dd032e043a1ddc4590ebd0abe157817e85df0a5450a814e855f0abc02480170d6200441b388b104860b5c6a18d4b0c5a3522157c049002e1ac41b385e9116218f42b5801105dd05fe00b804902fe0abc7248e8f00220eec3088e76877718dc6a34237858a0b347f2873f046d0abe3968016850712ac13a427d84a20aba0bfc01705060e8c0bf8e95080e3a5a0bfc3a305061afc00b817f187e353a0bfc049077605fc13e83fa880f067435a858503ae198402b43fb859a1da473383671b8e20fc4298e7c877730fc6a843a3940e005a173c7d105350a0e00b82830d7e0b9c00885ed002e012431e849305df19b414e90b11faa352c2228ae285cf005c29582838c7a351a13ec3e900ae075c35a42078a06148205ac26307b5005e00b8049016a081c720827d1cae399433b8e5e84fb0d8c7e78d3e840f005c23a8e5a816b005c72080b5002201245af857d1cad07b61f48848816b005c72e80b51c821b9472a80490022081c0f680110092397c15a8fc504831fac31842078022396c29581ef952e39820f6ce61054a397a0e2c26b1b81053e20e83ba826b0fa405941279f7a3542028c5eb065608ba00bc01700a20b9c093814f00920904008827d0a1a0ad416681351f8a40140fe83af0f61053e05a8051002e049c1738049029e081c25b827d056a0b147f890150506060c3138617165e2cec22c82ef03060a747ea872f05363ebc2ef85f3173a282c0f68263038a19443a986b920c207bc2a242839cf219dc74c427d86c60a6c7d7827d0506253c7e78d40850730b4692427d985a3522103ce731d3e060c6ea826b1415053e2158049019a392c7268005000218b45af8e44824f02d41738051002e0124093824108ee053c1034241885603341c98e4e824f0b9c02880b5002e0e8c00882510482421c13e8283024e060c6a482c901210e8e2f5842b1ca60334435829f206a094404082bd0d0a1a647be831285cf005c02880b500920b9c1d183fb08ee053c02484b700220e4c2b8414f80920d8c25b8393029d0fee1fd829d053e289481a83b71676110422c85bd0dc21a6435c867e87f72a1432f85df002239cc28a8e8087470b9c008804907460fec25b854b0726101a2a5c0110746152c1fd43a387462a1425b856b0cbe004415a81271f8a1fac0be86310b56373c73d839912650e8e2b5865f0bd6004475287490e723ed47d781bb1baa16d40be85ab07320e8c3808e808b6b05840b181d704c60cac0d8447780220fea203ce7d0cee3a821fdcea5054a3aa2173c42b009203347268005053e0a74000874d21620fea028c04900a20b9c7248e8f1d2200443168b5f1ced0b9e0288049016a06a417380d305420e5e00883670c5a0fe20d4c0491c96034c2ce8e4480a3012400b80b5080e3924748801100a20e5c73540519d2e3a441e48011053a0ad485887eb182a18c41cc8d471d260c6c0dd81c319b63ef4130808f036e06d40d487e500a201721cbc477072e3a4a23bcb370dce0a72203c0b5080e1ac2212d005138d101e20380490bd20b9c14e8733204e11041508a4308750e5e1628fe50eee372a069c4770bd2034c1cb843a8037182414d4017816a006c00b8049084a2d7c2da85d50c1b183430bc0110c5a0a6c7338faf129e371a306c59d1cf517560088e7906be)) (q (ReplayFast.packedGroup 6 0x5060028d70822b11042d141038a7a040c262864281d32d7c01a859d1da103260dd82f4806b00440d68115072a00dc01a80c900d63e3201ac14109b605040d6811501d203241ca803705c6121c0eb8213007e346c07d835310ae1adc265807300de017c1ec841f018a00d20a0c18d028200dc17781da831b0e5406480e9022a050401b81db035a06340208e2708b61bc40eb813f03720b6c3a885711a35063663c8041052e0abc205826b0af9050608a8395006e05040c684db03b506365af80410bda0b847bd4141822a03241ca84d4822b06b403581150282032401b8e1a82830634074c40300221b941ca80c91eaa00dc08a8f488193004406480e9022b00dc14940e9835a03241ca803701d20fdc1af83f303b6110407c81bb090e0b8c2b88ccb01f61adc40a838681d32d7c0d68141072a00dc0748e110006076c171848701f203ec35b81e5070e0d2406280a281d303241ca8d07007e0f2c0a080371c22000c0748aa303b503260ca80c902820e5401b8e1d006e19d4135800308ca29140ed81bb090e1f640eb8233098e122408a8ffc819306b461680370282117434380c903b511761ca803716be3daa149c5430d0e01040ed414180221a240d686e5072a00dc7a5814119fa0fdc0ed82e301f21adc0dd8f5f0792031414941418cea00fc1e5829705d22a7c3f88703088e3d7c0e1814108ba26a220cc4630a090fde00883f68817010480288010f420fa42128fad029e1064205850f095a121423686d70da217222bec73d0e8e1d9c2be8fa6874f08d41804395835a0e5408bc48705c603e47de83a70baa159c1cd8117208a0c2c297c52f0d21175607c848705c63ef42b383a7073600a418583090d2a132c11c43a7802606ac06285b500660e9c1d2806f01ca03b407f87748b6b06ac44541178ad6079432f808703560d2430d839a811b0fa4046401b87d2006a043c303010e045a2d5c3cb19fd164622387288b1303ec3ee458588822fca2b8c03f079603a222fc1bb0e750e560088395080701ac0d64395806e076c0d683950ae20c5401e85691a210a4e009808f0526117a11ec40319fd001e00387af07961cbc56c823c8b0312e400084d0872b00441ca4579888231021cac3950ae300dc0e281da872b00dc0ed81ad0ae215e4543803d137e004c1ca8cc68afb0af40db81b90376075c5d24579835a15c401b81db000630b4706457587321fac0924571802200dc0ed81ad038a1b9418a803d19f215a600983958cae023c04880c50729152e0e183d301d11516171848701f214ae1a988570a4a12ac19984330fc2110430a452597de295c1a940d78216035a26acb5f1ee911d6171848706a6215c26a8638835b00dc0d681db02ba0b8c24380f908ea08040f4833310ad136e26d8ac48a2b0104268450d87d230720d6c011035913fe3b482cc835b14340d6803705de14546978d9909fe060c6bd894f0e82163c6cd45158a2a0bbe02082ee8a2b0de469786e51af609ac3058231046a013c6ce42ef87d20bba286c011035a00dc5af85ed1b1201041708d8e89ff2eac6cc44f18dee1da436644e59c1a253c7b544e388d609cc7d941ad802206b226bc4b909a30fa418844a78a4a1f9a23bc9db049d0fe627f8690835b00dc0d68bfd19e50c0e2b98b0e835b06b401b830307ef010467943d78392093a181c6e51af626fc69741ad806e06b40e2c041062906b65af8d8882830f3419e40e987f20ba2064c0031c1901e60208a80806f1024064807902ba03a40e281ad1dce05047748013011e00dc1cc84a7006605f418141c580f203246ad40e980f2032407b8e4907ee338c01e800f1326377a064c71b081203a4064807902ba0f5c6a340e981ee032403c84091a8d01e623b81c5151a25cc26e84d105c6121c07c807900b603a2268c15d07af2a341eb84dd05c6121c46f865b03d11146546860100b603e20e2c1c50e36114426883650dca2e646a08d490c3a1b6c0af83a289a31b94268861d16be371a268cb5f1ccd071622886e51c8607144bb44778e3611da263c26b08ca2a4223bc0f7098e11dc07bc4dd05c6121c07c87e301ee0cd434944c788a21874692447788a21b946a044518e36114223ac1b9036e08040f48343109d11461fb80c90006349a222c00f19510fde38d83f6883b0a74203ca25204e118c41543f781921b946aa433196be3afa064c71b019106b60a083a7018e117a0a0c1410782410426883fc82830fdc1f883fd098d03262048141019218746984141819210243728d7c81931c6c06481ad02822e6469980110662057c0a08365074734dc2ca8d38835b1b940648b991afe06b4372801107460d946c286e307f7165447343a39a560f1414e4141937e09ac23289370dee1da40b181411f490d0630e8cc8835b1c6c0d6433186621fd4231826d0f7a1da410f8a2519350abe13684e6835b004406481ad0dca2e6415783411b462e646bf80031a650d0626b85ed191641041e383e5047a2b2c14a42af807a32d20d6c4090dca16040648365035a165437182af17b6004414b876707460fec11a8777068233240e18e2887f7004417489ab1f3e070c1e983f990be0d021d1c01105d233ec7ab81c307a6217c2c442af950e00f44028cad0a3632e20d6c1ad17b606b40088da9066235f20d6c2af007a06b2157c011200a1fd46c280031a71) (q (ReplayFast.packedGroup 6 0x752203c72d00350dae6b2829580d6006a145c46b13d5053e1ea86f281b717f40dc40d787d20eac14a848f029d033626c885c816b136455f8bd51f920ffc29e852d17a1006e00d80b501ae377c06d8eeb1dba1b943ac81db019a145206dcedd07d211ac3728eed106a10fc38e81da81af172405ac01b0dca035c00d80b50eb2076c066839301b63f2c1d98ddc81b708541bc83e908a2377477085d908ca0c5c75884350ae615ac32f86090f6902d630b84650c4e02d40668390816b0fd405a80bf0c6d02d616e8ee51dc2179405a822e81af006c38d86e51aca0d9406b8d630eb234f425d83931ac216542cd8d5c81af1b946b2846307ea35842f2849109660af469e84bb1451006e00d8d5b0036035c06d828b1aa90a8e1b582f08517349c23280031892107c23a81da81b70d9401b80db071e3ab206dc0f71a4e000c69e40d78036355400d80d71ab2359425b808d1abd035e00d828b01ae312406d80b281af187406b8ebb080e3af206bcc4901ae02ca145c01b1a4d050e21c829c81d3111c1a440db86ca0f941e09041078e12ac1a583931aba16546b040d9878641047e488c507fd035e1f283c1208235946b183c70956118c1a5842f086a28a46ae8d610f6a0af42bb856b043606dc31784210ca61e8a00dc01b01ae050c06d8edd1d8603640f38eb301d209ac14581db0082264c2b488328517121c13cc1d714b1050e01b89ed1d65035e00d8ec31dda035c76e83e901b6138c0fe8ee70ae6050c759826903763ba41e4808d063219ec59940db8036377a06bceed1d86377c06b85c51dd5035e6ef846b0f3227ac30d8eb280371c6c00d8ec107d2035c6ec84650f7e0fd44eb879b1d92076c3778a7b0bc20b8c24381d70b9e1ae434b84ab076a3b1a06bcec11d9a12dc763808d87d20a747ea83b480371c6c00d84650006076c046813505c61cac758850b022e3b7a046c71b0036000c0ed84650bba0fd4046813508ca3b7c77089b70ae6197c0618eb104d60a2c3b087b504f23e92046c46501b6189c00c81e301ae0f941f489a71dca3b7c08c85170f2e0a3200dc71b011a0a8c0f38ddd1bae0fa41d981fd03b63784243857303ae378c314801b00020a944e742a38e3602346ee8de907d212dc0fe8393200637846f284590ae6177c32f82a313e223dc2ca408d8e36191c31e8659076602340ed46599dc62d3c758463d83c6121c0ed863d0cb2118c1d98ee28cb3275c18e8ede8c8f1c6c30b46379dca18cc77b42e788d60b9a315c5e50965101e232840683ab0a0481b81d503720d1c17245c583ce187475941e986860d3c0f490568a9b09dc48d831a81b33bac1038edc81af3f2c4bd86cf01b20af40ed8fcb01ae25ea271ceed1dd63b741f485c481b70854147862708ca145c7728ebd07d23f2c27180db0d9d145e137837908fe1aec2a68a73057a145a313cef713aa3b8a203c9eb080e206a30dc4f1103902366f3848703ae375c0468ddc883f0a5420f8d58852b0a54228c3e91ab103de22880f68c2f377c6f38de9017e37722a6c46b0a9918461cf810785363ed41c08acd020d18366938d651aaa17146b1443f88d61b621dfc37707060f1c1f283be808f011c21f46098dd20142300cddd0e36349a034c73b00d2215a2d2c6670b4917563398fdd0a7e17f22a9c5e50aa515f613187568aa712cc0ed452f904e0a72239c77d089e11ca23cc29d204e42c423c4317862e14bc7678ec10aa63b7c215839f0dca03344998ddc8aa73b7c1cf85530eb23b8a297c3170a5e15f42ea8ed3006e3bd47258de10bdf11943fb45d58baa0d9418b8fbd0b371774693457d8a5e0c5c2cd857d1da600dc77a875918623bcc50484b30376118c0eb85e50db23bc41f28eef07820f1c18d457d8afa0b3437b87591db228240eb88f31bb515f61b28fbd0eb20e7c2be4317862e3b740358d58862f0c5c2eac71b1aad0c5e18b85c98e36356a18bc3170b371c6c6aa431798d2004c18b8d5c8ae317c42b84317873e0d5c18b857d9ac60d7469343178eba15f424c83a910aa0c5a2bec5f1088a15c642d85d7056e02540e484cd00761bac0304543849e07240da452f9d621c6c6a94507888e141a287c03f0b3506c616781b081eb00fc656405381ea014a283c3cb001e04ba282c39b03711356171848701f240dc82286ad0a5d131e0548507014513161f08d1881d303a401a8ee6895b28dc3c18df0894b00440078cdc867f0f245ff40938732024a124c20904910b9e13983da81270b3437b827315a20cfc173407d812601f2003c00f000d122e1f087ae850306d40db83270f7619ba078c6b901e10926140824888fb3c8446b8f1c82cb0af40b24471849a207a021c4a5008511b60088d52888b0044222445d839a080c8194375839a0132083c10706e9116e1299090886f0f24365441f807e32a2205c69b104109262cb824f04920b24274440387561eda1fbc5f1096502b62f882dd15524194056439589b61eda1c3c3cb09150be63b68f3082530be409442a38ae60a8a13ec00f1351010e13e8042832f15dc0cb4349801e221a183c2ab10cd0bbe2ae8306856f0b243e04211868a0842157c2b708f903ce2bd80f28527309432c409d8af60272109c03f102506b621b847080ab0c2402a4035827a00d2077c00f01dd063625e814e814317c426782dd0ede2aa405087f901c9) (ReplayFast.packedGroup 6 0x34626a80d103f618741cf871b126a34da0fdc1fb08ca142a0fdcd2f1f7a158405d40d181a2187463480131a65034670e8f9304d603444d1416392aa093a002c39f0c5a0c7400080048177201c05d80bd900e04ec84f824e8177179c16d86c307f102e630e8e10814f09ac0b187470e8a1c5c5128fe508ca02ec05c88a1086a087c08580bd088212ac15e80a70d2a03b40fd4517865a3f72033c5bb0b1a1a64329806682f305ac0bc87a10abe2b9a216c3931c7500163f9842d000904ae28b81fd02560fa468b45179a2618cc69145159ede3db40748d0287f30fe434b44a18156028c2508457095219ac32644d5834a13543dc81c70b42289c2d745139f0e34347c180e91eed13560d2856d100e0684127811b08ee2c340b4cb031a71046e16d85e70fbe1b0c34b8a2f0d2205a408d44bf859a2c0c5738e1688ef201c0d281a1073611da256c1d7067111b66578d8f1a860d746ca41a1838e06840ab445b8d7629da217cf591eba15347ab4415805206d2203cf3b04aa02ca1e6c2d90e2a0314127416d845605b41164397804a01321c8c40f039a068420a436b9c322c0c7a3435d879a1b2a169c1b9038e0b3e16c824e852b153c14a42b7842a12b208bc1170ad104a63698128809f2d7c02742a7803a11b2151cb5f10f50a362f582b6846f004c153420f8b62007202bc13d00ad06960d2845a8033006400e41cf87c202ba0e2c5d710b612ac25f419d80a2101a0cdc3c70dea0f0a0ccc05116be3aba0c6c61d1bb505e6136812b02d61d843da879d033227020bbc2cf1fd9029622780a4828b0a741cf81fd0eba0dc41f2836f208212ac2a6409388d6024c1ae401d803a01445038d568227020476b401d8e5a007204ec5f108e5007600e8d31022600742308d97028a36ac04e82071b520a142f5801107d205dc5548d4682ef2ff40c6409d803a281c6c5401d8226007404e8179028a05dc1078d3882f3027409a801c813b11846978461022602741078d9e813b11840a28179022500765038d2d0226083c00e8a071b2500760a28467003a1184089839107ea12e425b85531b79007623081131b12007404e8d9f0dca05e66d0846707b60fd413185111b3905de05f8d3a82e3075c0dd8792828b1b94089c1cf00ae0142057c7950f42190202bc0110e5a015c6be81cf08c235ec0578d7f022615dc00a8d8102ee0a946c141138c663612057c70503d9015e05781cf033611840898dab1b2e0fa43a58cb3028a1ad40eb8057085e36a20a2cda30c5a3692089c17902261ad40b882cf06d5044e2bd801506f20b3439f81130bf606ec0a2817d162206bc1b5417982f215dc0ce855104c600542cf82c5046e29b480a8231057a06dc292891d0f5a0a320bcc01506f20b3439f838f0aca044c2fd81bb028a05f40bc859f0519066e05781cf08c207146cb848703c2075c07c820103760fa43a582cd054632cc39f85d10cae2a2442c824f046a066c6d341c5839e02bc2308487058a071480a85e10a8a13540b890450a260b4a0e2c0f903760b3439f8a89046a0e5a057c1cf038a35046be837908c235ec12a8041015e34aa280c3d301dd07160e7846103b607146cb8bfd0c5236920ccc819057a06620e2c003038a34ba271ce0902d6380a0bdc57b02f509fe23284631c4505ee13f801502f513761e9831a89a309540598dfe88e7022424784d088a311cc42e43a3874634ca21fc3e905e110a60018d2e87772f6c6a343979b3a0d7c69b416f8c2a05bc5f741cf940e35e43968a07077600546c58d9508c2362425b8397071e15941508caf039e34b409c8d9302e210a21cbcd8b072e076a21cc497090110be0e78170808f178c0238778827309bc09c442181ce14b4321441f90761b7a169c5e105a5106e26e8a8d0d1a03aa1ddc3bb16be35e21ddc3bb080f2d7c6ab43bb8e5a0eec203425d84ba324a203cb5f002a31a46c58d2d0006076c23a8cae85ff0bfc05143bb86fe2d7c2308d8886ff00fc543436b82e2411407e87230c710036006854a862f106c31a4239876a02242168732841700441af419988c61e2a00cc019018504e623383da8037006c768411b815613ec11c41138f5a27cc0cc80391046127c21340b1909a044a00cc1e3003204e439581b520ae0b5408d820b0162093a153c08f00650a8e2e6829a852b15ac2d241f59eaa3d5c3278cfa82ef067418183a502ed06a60768c8301cd065e2b184b28273078c50441138a3e137a06bc50109bd02862f882dd15521dbc09c8857099e1fe2028c36b0dca01441f483ab052a035c000801b06d602840e98d6500621e9c7da82a306fd028600081a90be22aa4050876e80a30dac372805081af0dac37280d68143028409c40d780a20eac14a801b06d60fdc0e980410be2035a079c6fb0061014614a8d59052a0de41b5821500a20c5c00d83670bae216c25582bd1aca03cc2ca8d6104ee357a079c29500360dac2eb84ab10b60af420340518776356400d836b0bae216c25582bd054e101c2bd8197050a11a408980f303ea0142203cd6505e6358a1ddc36b0bb227b47718ddd08d60c747e6436b80360dac1dd84db0756076c03580410c52357a1ddc01b06d6102414a8d5886d70dac14a801b07d2357c046829d0956409c7d683bb0c190dae14a8d55052a0dac2038d5900360de405a8d531a7a2bc430041d583d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5404c40fd8ada15bc2af855d01fa07d619a851681fb15b42b7855f0aba061c12780fd094106b60cf856f11f606d40dc82d3079a05340628823098e153c24f8099007503fe2b6856f0abe1574129825902a20b4c0db855907be07d2053c007100e029c5e2815901fe01340128c69035a01e603c8213009106b614e8fd5060903fe40380bd014e427c31d815902fa001c16c82d303ae0ccc19a832d01da12ac3ff80ff0bbe1884220816118821d1a07fc0ff018e12a4815864a81ff02a426381ad044a192a053c0bd000e08c412f80ff06de0c9c57f81b7063a029c00082ec863b0dec255831c86f741041e18fc9157214f41ff40a786f6068420380a686f72c0c18a800f19490dbe57f823103720af41b540a7814e330c6e283bd10210dae1b582cd0ed208740d084071bfd0dae15a82cd0e6e1da410e80a7067214bc1b584bb1ccd0c161828b0306dd0c16697865507de155c6ea40ff84be08c484f80bd100e001c16c82d3036e1dc41998211065a03b407f84ab15fe0c7426f851d0c96194c1828d370c3a0dbe0d08406863b0c7419cc2b50e6e029c29783931e85029e0538e06863b18741c98d3681af0ce407680e50d8a035a13dc56d11f606d40dc81cd05ca0c9413d804c85db0c5417681eb0a2a0e4c0208e7c85db0ad439b829d144a3f54176861d06be268c7a742ed85da111c30183f310a10bb67108dd1006238f2174c39b05a70b4c0da42db88da1452141c1b5036e075c56081f58baa0caa08dcd3b04e636fa05dcd370bba36ba053ce0b12a23812022c1f51e79001e0228409000d01863c2826b0df1001e0228471008a2d7c1b3800709b6018479d8f411cce0f24020828305e1018608d80a7000e018402284db06ce0a748588fd51f7a02e42f68b5f04260ee4255843d08820ddc0078cae80c301140038b5f06ce3ef46c44007814e15b402285ed0176001c17481cd05b60f1c1e48061011e3602174c56d01720b6e1b384791f7a35fa003c04509b617b408d80b90ada0d9c23c8fbd0426001c65a40bb814e15b402280bb1e962d7c1b381fd05073ef412a40bb8176046e0e68871036a0af40eb87fd059902ee02280bb0bda136c024811b06ce3ef465840bb814e01142b683671f7a3662053c04516be029c05d810980d635e205dc0a7008a136c57f849316be057405d806b1b1232bc10983cb017a0b6c2bf86c305063f5a05dc0a716be11dc5818d2c814f011457f85ed014e02ec03580f508e502ee26d8aff0bda012467c80bb02363d2a05dc4771af5029e02284db15fe17b4053806b042611ca053c0450986136c57f88070212073c2498b5f02ba029c05d857e839f11543ad40a7808a136c0248aff06ce11dc3ef80791962367c007826d014d06961e484788237003c0e74067801e33ca022c071008a019c08d871b1af9046e0228067023615847de8d7c823701140338b5f1e922bfc67d800f1e7a35f423b8f550c5a3d5a022c07116be011438d804500ce046c6bc856d0ade35fc4cb8d828237019c57f82190376046c0d242b799ee3d0443c8f3e834b360465683d305ea35fa08dc0450432071c57f836500ce06942d083610372075c08d85e10b5e097c3e2869702fa164c25581610c3e05fe2bc87468237360465680e91b050116033811b008a15bc2b6817f0cae07340da81d70736094c5348152808b2bfc23b82b702fe1ee412f81bb008a33dc01f83cb02f1011602283c9000a0ad467e803f01dd05fe15b82e919ee3d040bf8f4285d30ba4022ccff008a3d7a174c0051ec203a467e42b79e763d2c7a68cf9001e19c208dc067023615b415b856d0ade3cec7a58f4f073e20946ff411b80ce046c2d781a705d1046e08d82e99af60ade6c0826984d235e20d0c0f504aa0bc417685aa8237201c57f81a50342093c08d825505363ed411ec2b701ea0bb411e82f0856f3cec5758f5084d300146bf40f1856e25da05cc3c907962012033cb5f00cd029e2b684e7052e0ba411887472122056c0be81bb15a63e5c2808d1680cf029c03380b91ed2383c1358a9d01a3143c68240b9814e019c707826b153a264468283bd063a39da033c0a700ce02e40e68871036a03e415e81d701a242741d68dc681a3384c0018e7a8173143c30e8cc480cf029c26a80b900ce2bfc0e6887116d215742af8269036a0af470981d71ffa098c13689551c2e03c47ee4067814e135405c80d10bc215bc3dc85af04be201c0dd817d06de019c7b640d18c3a385466280e91c25029e05380d115fe07342b0826906833ef469840d181a2029c1bd804506810dee05384d50a1e346a068c0a701a207341348e1b0e3634c2068c0d1073e029c1d88f8f1a3a0dec71443b1814e034415a8fc50c9e344438d8cb286f709ac00785371321034626a80a71f1a389c1358a9d1322346c1de831d1d1d029e26a80d10bc215bc5b487b90b5e097c40381bb02fa029c1b7837b0caa0ec4665800519990ec601f817886f7178470f80671c390dbe6348025009a0c76171841a80cf0ad42e987310fd6019a0fdc5a10a0905e600780ef05d1034626a821502ba034423f828f063a0eac0bc826b08ca2a741ee81fb14ba0d7c1cf836f133105e60fd8179000a38da18ec61d063a0e7c0bc8e3b126a388a18ece330db63872068c4d501a216740fdc1351c5e38c4223829d07ea1fcc1d8837b05d9) (ReplayFast.packedGroup 6 0x440c180af0e7e1bdc404814681fb060c096837c81b30a6c5058fb51f5e05f47d5826103ae0e644e140bd865a1c7a044c3e90476123c04440b5827602d40e581fa816b10540ad40ab8abe2bfa052c32f0351021e166831507c200fc0244077833604ba016c69b02220ad2015c1a7010e01da003c02b000e14cc1268299064a0fb40cf8187101d001e01680bd00562d7c1b3800702ba02947a38f4101563ef40e6814502a63cec21b8e66815700b400380bd00562d7c0528f471e820b143aa856f1e8615b479f8b37206a1d3414e90b10d3630cc617855f027a33dc007834907a60dcc220831b0b7210f40df85830b0e12ac2ff84b520e6282a052c02b06ce001c0ae8fbd01fa00ac1b38fbd005a15b42af80bd016a00ac1b38fbd005a15b42b780bd16be001c2fb810b028a02940e3814d02a2061c1bd902501560d6c220829d06e2055c1cf8cfc816b35ec6c081a51afd019e1ea8828805b2bfc05e802b16be001c06c802d1e8e02d47a1402d800e02f401583671f7a201c06c802d029601e40338cac829700ac00380bd213e0d9c7de880701b200b4052813b18d208640b3814b053a0d6c6568157817a00ac007853707320e7c6bf8099133500b65af80b307ba04dc12a81a1005a3d3c67c86191e9a0f4c55e40bd80560d9c003815d1f7a02f407ec1cd001603f40a9c0fb08b905162fb810b0cf102f601583671f7a02f4095cb5f01ff187469640bd81fe02f2085cc6904b2072c0a981b7004a0bfa07fc56d0ade157c2ae802b000e03fc14f874d059a1bdc01583671f7a001c30e817f021606ec4aa828281ff0a7485882cd0c3a17dc09583e1100a334c66781451995029606380a4817b001c01580bd01b3201c09b80d8817b0a7c3a6829d21620b343b48b0301fe02f401583671f7a001c08581bb02b6055c03b823102fa252c0eb8b2d02561bf41f08cd28257373c65f864f1b99042e0858ca51a6e34ec2e08d348217331c70f885116b503fe015880718d20d9c7de80b302ce08c410c81bb000e04dc06c8b03059a0a7414f876921621d3408580ff19a638e43278e34821700ac1b38fbd000e18ec1188d3b01ff1bf46e78cbf0d063742052c547014903c642b8715021625e206cc4550dfd02e62f482e0816b3d0410c8aff0376137467b40b396be02d2054c4550f7216bc38481cf0bc607c418487fe81330d9c2464045807e32ea015c15d00560fb4126819f030e01142af822d04560b541468290808b00ac12680bd02b20b540be8401044d00ae00380990056073402285610255011657f802b813200ac05985610ada2d7c7de83bb053a42c4022861d015102ce0158099016602e467d82451cd502e6015800716061c6c7148cc91c5a372c1ae8e1a816700ac04c8d7d00560eec58180a980ce332204cc0a701fe058c04c40a7871a02e204cc0a702ba001c5af80990ada00ac14e90b102fe0112053c0a700562d7c6988b0303423d22053c15d00562d7c00380a70ada02640ae829d216203c402240a781fe2d7c84f821905a60dec0eb84ab0056001c4a5817d0b5e34c430e8f5719f60f4c217402b96be00aa026c2e5202500ae015824d009a020e5e281cd0d4a157c0a98c8904560aac0e8404d805609341f680830abe08b416a82c9009a1f1c0cf824e810700ac12683ed100e056c0ac81a3009a071c12782d5045a0094842402b81520e3457f880701b202a4053800703460e6c05e8fbd00261c6c0dc8329010601ec1f280b30b5e097c015804c816711fc1c280b303d605840ee851281670a6c0598fb5070609fc23183b31ba5068e12982af02b10366054838d015202e6403909f05d102a600380a90ac2036405c81cd0257002c07ec67904b24224012815281730364054856d0ade029c003812b00f203f40f58515017209d2095c12b02c21874733824519ed036607f80d902c7073439d81b5191208140b140d9815215bc05380d903460a6c2898faf035a25740b041a381b202a42b680a7035a075c0bf829b1f6a3ebc27189cd11e636c20bfc2cd0c3a13c469c41698c3a35e20b0c4f91c260d24662412b82560a6c2978fb509c504ae30e86db1c7638dc0748cd081ff072c61040d98152029c118825304b2054416981b703ae0af406c829b059a3ed43b4821d02c1036606c84ab01fd02a605380a9025605a431d8bc501fa12fc79d82691e8105a657f80a90256097c00382db01fb0a7407e800f18f63292095c0a9100e31a457f812b02cf0e5c0ac412b84be08c40038807015219e457f80bd20ca23f41bd836b09561af415e84ad01fd02a605380a902ce18ec5e2815b037604ac15b8b0d1b2504ae14d82cd053a3ed485881610c3a2b9c0958e330c9e38da0b3c0bd02d20b6407d821102cd05a605480a705360b347da816115ce05a20b0c255047902a6403909f017a0b6463482d3036e0dec57f81d7095603fc0ac817d004a05840bf80a881ff029c003823104be03fc289830d067103fe19c852f0db610b207ec0790629029e0538fbd002615942b08567017a427c0f281b503720d8419283290c921944041849b094d029e003815d014e026604c80fd030e15b42b785610abe157400580ff04f5061e1a680c506ea255207fc1f5033e061c12784a103963f9a07ec25902a219e204cc56f0ac2002c07f819f035a03f40d180c51046131c2a7849f0076)) (q (ReplayFast.packedGroup 6 0x5046b988d7038a359a0a0c0b9019235dc04c8d750166178c0818d67021f175c0b28490820734fc5c08d28816702cc05c40e18956175a05cc0c91aee02a46b980b91a7e043c08180e0821f35ac5af8cab16e60f2c0f982f081c30ad43f58d6b01f635c420581bb0d3a1cea054c0b91a7e35ac5af80990192178c2ad80a90e12067428e866d195603ec21c40b99ad603246bb84bd0082050204ccd710172067404c8d6f0bd2032407080a91ae503860648d7716be35a434d8479058a0f1c1e983c9106e32ac6b581cd17ed02e607085731ae2004409e85e9019235dc1b3810f02a634fc05c8d6b0e1e16546b9869b11ce054465541539ae200442f480cd05c235aa087c13d0bd20d9c08780cd1ad62dcc050804e821f15cc0a984031ad60fec38740e19ade2d7c6b480110bd21842064c72d01910216104828508d2043c01784ef010a03840fb40c98316066c5af8d690bda1024064419b831610241ca418b800e00d40ce4159832205620c3cfab046215f2091c00f19e900ee062803a81470644612829302b2083c15481e30245015602a80a2830717c41ab849903fe00ea0bfc1cd0be9058e2cb816282cf3c3c0e18ce6806f001c01b416387c60b442cc416186ce15cc62d41578be202ba029c053006a001c028405396be00d40038ed50cea0f241d5815703b6136c171848701f23b440dd8319059a0a743838a250a56337c007803f01d2014a0abc035000e3b541d6829d003617b402090b11faa279400d836715c604b6008812c82973edc18a412589660122001c215000503de10a804e80470af40784021812e0254011802105d6176c35540c988e635aa05bc3c310ee0f0202bc18b0785013e02780b703ce015a05bcb5f000602dc77d8ef9009e032477e8f0100220fa433b82a507923c1c78181ed1dfe1ce40dd80f91caa12e4286870d03be052c3d240c9809e000c77c80b71df604a478040b780063be405b81631df902de001806b1acd000e5af804f0006032407b85e7002204944da8f1d0cbe15ac16686a90e7e08c430f84410b462e241e38121073202dc6b541259e123c640928f17022f17746f740f78006045c09e84091e1603dc0b0411786ca013c00181830b2a102400881670d51000e064804f022e3c247878f1506ca000c78685951e22057c34d8f0b019a395c161885d0956107a001c01107121aa467382311bda055c7858077000611045f78e5682cf08d40b341178192045c008817f03063c6c78c8389069633a41e385891ad505fe166876903063c8478d804908fa3c640bf86fc83070d944be836c82ff08c415a87eb05361d0c2e9839f0e16163c2c58441146104960358d6a822f032402781170022049435482351e3a059e793852f1bed04962ef865f0ad61aa411884830c0e1e1c20881b6822f15cc08b80cd00221c4435482351e39045e2b98011022e1c44166873f08fa1b0438d8d72822f1c440f740c9809e049408b8ded1e1e0eac09e83c902ae3c2c001816703b63c3406480f882cf0f241d5813d02ce076c07c81bb0e723c4411a859082cf0f24008804113ca1f2425c870d0f4a3c44389814b888215d208bc16707d20a6c14e82b51f6a42c43f5801102961aa411a817f0c5a045c6f987bf1e4505fe6fa87bf1e49045e0088631022e35ca0b3c5e7075604f426d81d3008211ca0a5c863053a3f541f48ceb047233ba09bc1fd075e0d2a092c3ab009e04f400881251e1e3c546f683c91ad2059c25b8c7f047e000c2208f1103b604dc786838905ea052c67341379e1e16f433487390aaa06ec0e185090f9a339a092c011024a37ec79a835f1e5604a6399808d088212ac09b41258022049433b835f1be9049609e83ab053a3f5401881db056a1fac008886302520f24399808d0c4611042558399026e33ac0bf862d024a3c8a0bfcf27133a0cea09bc5e9087904a66b8806b1e49013e5af813d0032013c0948efb1df237ac09e8019040e3c12094cb5f027a00640948f13027a00640278f1f1aea004c55b8f29026a37e2094c04f025204f400c813702cf3c2c0abc36704c904de09e8019058a0a747ea902700221aa411a81370a420fa46f88df51bee08841da41379bde3c5c78e826f026d04a609e8019053a3f5485882cd0e0e013c0ab8f091e1e13841e483ad0022146c221844103b61aa41188bef19ce00fc397874b0386219413e84af07ce04a418c4157853a289416687690e32059c20c841309d6118c09c8875144209bc09a823302ad059e6f786331bd9013e09e8019009e1c6c6b341638a5e37aa027cb5f009d056e11886a882af2744163413788aa11ac06a404f827a00640ab8f1300220d940ad8f2908121aa411882351f7a3cdc02781e9026d056e2978df882af04f400c8157027a0064166873f00221b04354815b1e163c44204855b0e123c5422c84ab07b6085c179415b827a006400886a904620b3439f86c1058a206438d81e91ada102409b815b009f11542f1804f0716208c10641619cae000c6f6415786ca3ef40ab415b9e720a2c6fb4157885614c46b488430539054e69f803d195505461de83d303861fc42df414d859a1ea46d1414b811e117a0a3c365028b3ef4696413b859a1cfc2d18b89078e0e6405b412d9f7a0672088c0fb09b21082049cd311b52024c6d1410ba162409c26c85390096116422083be815f) (q (ReplayFast.packedGroup 6 0x1740ce408b86ce00242b383630aca023c3a8807b0116047c294405d80520d942b2801700ba18fa02ac029010202ec05c817700aa080c39d405586ce159c1b18565040206bc127832d06660cd402a40bb820a0e6a05cc3650aca005c04dc19d150e01761b3836500822ff42148d7a80ab02f432880ed093640aa014c02900aa017413182790372415c0da832507ad017602a8567045e20e4115800905aa093c04a81c900ba06d404d818480ab091c01480090ace08ac13182ad055600cc02a8279036902765fe8a86805300a4040800481330f2478740298052021404c8347069e0d5404e40b387923c9204ec39b0ea102662b3809904560274057c2ad055608da04ec3251906093c17e89568133023c00482fb013215643cf824e81330acc1588236811700240454029810a159c116822f01020aa40048005011e00a4045c32d065e01ea014c0290ea102162b384b2810315842b286130031012e4058158805b063c4f98154800b00146b380991ada00b46b58d71009601b43e48d3f047e12dc19b8d76809700146b380991ada022c6b8802d1ad60a1c1d6804b088234fc3768b72809700146b38d71005a35ac1e480991ada155c1d68d770fd234fa002cd71000a012c57f8084800b012c002856b0ada239a002c0991ada00b46b58d6f16be00146b4404b995600b42878d6a805b02646b680af1aee35c402580b3013a32ac040806d088e00b411880fb17de1c5425184570a7a1324321409d813235b4074809c816702646b680af1aee34fc25d8393010201b2057c6e50095021607b819c810302646b6804b16be35a414e9027010235d40428d6f0bba34a2040c04b013235b40b580811add0276315806c810b22340428d69013235b42798d28810b22340458085008635aa045c02f054d021604c8d6d0b5235dc63f8d708097021404c8d6d16be35a46948465009635a404c8d6d1a5217744368d6e810b359c6ba80991ada2d7c6b485311a5209bc20988450589020604c8d6d1a522d7c6b48081083a35d2040c0991ada1194021804b87ea01b2021c5730ad602041288645111d008e000861d16be001c0ce82b51fe20b34696802306ca1b0436d87a90745008e30e8023007b329401f8d2e80472d7c003819d03160b147f2829b20ee008c69d8d2f1a5a19dc69a402384d63e9410f8231004500866128612801b010c045800d100601b2006c00d053e0b34377803d1a96022c0218b5f1b1e03246dc80311b36314401083e1100900f63ac808a801b00342f98043011600f404c80070be2032402584e90ede0af40e98d5101c209da006c0430116003401ec01d03260212006c5f30be20264025800709d20a640ce82bd04c6003434d80b3056a0a7c14d8a0b0fd640d47d7813f0d023eac2e185ba801b001c0ce808b00860324008809d1b42008465e803d001902762f8804105c1022e02180c916be02bc04c800701720eac07e81d30082022c04e8d94811702e41d58043015e026400380fd03a602ec045806d0be212f413b82bd009613a207ec0bb008602bc045806d0be2012c3b740bb81720a6c7da8b5f1b1e36dc2908d348173010c057809901922d7c14d8fb51f5e02e46ca8dbf023634ec7d5846b1592171c18b40b9808602bc04c808b00da02ec14f9035038a02e205dc0c916be36846cf8d8905ce34ba05cc5f1019236e46db810f1b3502be27a801c81170a8c021c0430132007411180430132092400e404380862d7c03680b904c603f40868d8d0176022c05740bb96be02e4131810d1b1a040c14e810b014202ea086c00706fa0672081c00700220672045c001000e06742f8829f06fa022c81a81c51b5902e605c80fd800e2a1c0ce40bb800e067415a8ff10be2111407e8cb50cda366205cc299000e06740ae85f100021444036804b056a3fc407e8dac815f001c0e98041000e06740ab8d98811703245af8d95019218446d9406d80da2d7c6c8406d80da369c0458d73003a13d405d408b80da369c003819d0022022c69b406d819236f469b80b9003a35cc03682e71b7501b60368d368043175c26684c106ae0d9c005802103061f541d2857080db067400e8d730bd218746c180af1b5e36d40088cf300da04a46ce406d8eb231440368d4c81730d9c003838f1ae5022e14e846506be210c6ce404b846202cc2818099000e0674118804b08b205d421d404b81920264003819d16be36540578db3002208c41c08383080a0e7402586a10d460c042d981bd1a76040c0648b5f1a7636545c38b83053e29ec1f580b906b207642e5404b81920f940868399000e067400882311a76040c025808b089a1e3c3c8817d0e9a1d542dc82410c0904361e383c907823682045c01109c20ddc24a8da0809703245af83670462001c0ce865d197a34ec6ca839d080a00445c38b830882112c1b4804b1f860b04206851d0142091c12581c1037a0474093808b07d614ea045c69f03f2022c187810d049e025449d40b981721462081c18104ce25ba05cc1f9089209c41908488816702640168441009612ac13b82bd09de098c15a82cd0dee3fc4003819d151206ec0d94099819235dc05c80b3033a02646b8829f206a00bc0e28d728133359c05c8b5f1ad202646ba829d204e040c26c8d2914ce2b22081c0991aea03240818d76816702e40648d771ae20a7c81a80b31a7e) (ReplayFast.packedGroup 6 0x25603f800307920cfc0e68eb68113096c044406780d6025202dc0b700b623840da40338812196c0e4866f00ce1df42eb4027804e00ca04ac005057e006203fc46100fd024e0278198812303dc0cc408f9cb6022e0058cea80cb01fc001806519ea00fc0918314811315b41c8406980d20b4a041c3e3003101d600389c480e7004419e406f800e076a034c1cb0361018e00584a480bf002c72b4055888e04ba01cc28907be029200fc01f02a900ce5af8f0a804f1b94795807f0006218c67580631cb600a43654025896e0a8467b401f84620072004c009071d007627f821c8017007c00e80fb004a185438a800b08ea121c32b82e307360d4c42b8257099601bc22b805f0a9e0f62005c0250e2a185400f801d01f6002402e800b02ee020c16c80270116115c12b8038804f14f427d8642804b007c00e800900ba002c02a80c508ea05dc0138082803f03ec38d801f06a6039c82083291fed007e38d84d3003e038c31c81b8803f215c822801f036a072438d81cd033a06ec01983cc803f215c16c904509a61c6c0d7873b0f9a08141e383fd049e031c4aa8615022a067200ec0fb156e007426c811101ce01d4820401d80d62adc07d8069033a00940dd801d00be007c38a803384620c0200ec01d08a6009402c807307b21504019884a80e71154227806301f6215c07382fd099e0d440e483cd013e04ca019c033035e215a019c6390a820f62012c01d08a61f3401283d8804f072416740258e76108c3e6401d80d201ac00e8ab700c601a4035803301f618542ad8709003e017c1e385e303fe0094013851d16be120418180550376067405485e300e602240678d9880e72d7c6c682f51b1d01a607d81cd206602ac3e685f909ed018e03180fb05ba062403488570a4606e463480730c71022e2a3853f09be190a041c0fb06a6215c29184df09f613f4045406981f60cdc16e818910ae148c26f84fb09fa18545f787cd0566092c0e4824f04222822031c5f101f6018c1b3800b00d2028202ac73b003e0152019c16f01f62fbc1a182fb006501a6165876f05ba091c1eb806880e300140388cf100fe143c001407181063ae4038804e810730b4788807f0006020c730804100d6135c7934083985a3c440e6807f000603e479c808300d63c9a041c9d51bed01c604780711cc20cdc79c807f0006020c79380bf0eb23cda041c07107ee3982038c0711d7201fc0018df716be3c44008831f1e4e17c4191804105f101c61f68e61010633c40388f3900fe000c1c387a51f8a1b747978f310c9e023e5af8f1081070934041407f86ca01fa001c09116be023c04b8eb11e1202540498efb011e025c001408f811e045c78c40978122025c06e8ce8812f3c6c0d385af01d23c72001c0031d61024e2f28093024902566f78f1d002202444ef800500ba0482049c0110196001402e808719d102460408f16811f2d7c784408b8c2a007c02f408186ce01fe7de800480f7037c0244065800a01760048fbc80ab0024005403381d63fcc072402981663c5a004c56115fe0024014808106c6013c0194039849e02540e4873a80670144757400980aa017403d806503160d142b385650012192429386b28013015400482a9055a0aac01c877f00ba015403d8009055a0aac01c8033012e0d8c2b08565075240b42d3407b80120d8c15c82bb0cca198c213406586ce159c1b1856500ca02bc326852708f61f3c3d9406585720aec11b405d80520d9c040836308fe0a3c02e808b00ba0d9c0408029051e0d8c2b0856500ca377c707878301b20df4049406586ce0d8c23f83650aca01946fe8ddb04da00d4536860b1c320b1415e82c304624054292801680cb118c04888c9006a14d202ec05d1bce00d4047405d86ce0204014828f06c611fc02a805d00ca3d1476c826b06fa23247bf807f0356031411b406586ca1194464826b1d96082c7a8405d80520d9c1b18f771eb609ac06c8da880ab00a41b3808106c6015423f828f00ba01ec032808f01363ddc7ad826b01b1026e014836706c60d9404d8f451f163dc413584b7119a02ec0588fe0813700a41b28465119209ac7658f671ea219dc7b1408f86ce0d8c1b28e171c7e379c7158e230cee38da032c07b00ca00a41b3805500ba0204147836308fe022c04780911bfa376c136813b0b0a182a048c36508c623241368dff017e382a047c07b00520d9c02a83631c1e1e0c06c408b86ce0d8c13988c908d6119c5a78f3c80f700a41b3805501020a3c1b1847f00f623241b1807f0116023c2318d2c811f0d9c698408b86ce0d8c23584671b1501fe1b38d391b520d8c2328d9280f701fc136807a80ff285c6c2407b84d634e2032c02906ca159400b809b0012023c05d89e280bb062c02e806501761d42032c05d03160d0c048405d8316023c004805d017601fa02ec18b00ba105c2c4405d83160d8c1b2884d07b2162202ac02906ce0204004856706c6159402a805d00ca06740478fe100f604641448529090e4132032c05d00aa00a41b380810012159c1b18565006a01940478fe100f60464144904d0a51019602e80290102019414480fb0451019601a805d00aa0d9c2b383630aca211c045854306ce159c1b285650202039407382fd00ca13f426f85b70a3a1942045c3670ace0d8c2b28847006a017402a836505b2035a02ec0550116)))) (q (q (ReplayFast.packedGroup 6 0xa7c3778011003612dc1db872f072611046578d0b0bbe00be1628fbd0c1e15843548ad504620af431081b9036e0c2c1cd402b8002007c01a8d0f1b2a1c6c2878f72803f0004003818c8037000400d8053053e1bbc015801f053a2894069850f1a1d00ae7c58d0d005312dc397401f8002006c0298e19053e1bbc00d84b70e5e331200dc01b0002001c7b88ecf006a3dcc09c8e0c803700041b2861d0289005e00180170e36006c79e8f4900ba218c67d401b8006007c003801b000e2a1c020801d03b5007e00180071dba01746888011003a021a00bc05d0e36005c00f863300520096001802503d60a7c377872f19ae0eb46844029800e1b9401a8330804b00740128f46803f01d400f8f3b003a0a7402483c51c19007e003805108c6004c01a82cd053a1c6437b902707060f94098801f009200746ff401f8ff6131200ec0851f79005e38d8fbd00ba159c00b8f511a2e01d42598086802f159c2b280070766005c259850f1a0100360a38d888007003400f802b000200a4035801d00da178c001836700962d3c69c85951a650076006801d003f000c1b38fbd1a5500764da802a8007011401785e9003a000401580030756001c1b382cd0646076c00f866d00163ef4656401f8002001c00183ab003a0b3419181db056a3fc401785e90056007c554823104c605240b88a58808b1874000402f8002001c00183ab005e01040ed815d015a000c017803f008e01141038d0100ba3612022c0470006081c000826b000e000c1d5802f0082076c1b3829b0c162ccc83b8231057a03c47de8044808f00040038003075600bc02081db007e2d7c023804f00163432027c00104d6001c00183ab0082076c01f8b5f06ce0a6c3058fa320ee08c415e80f1009b3ef4657404796be0422019cfbd1af100be00e8314803f17c43b7401d802200aa001c001000e00a4028800d000600bc0238001006e00a41b38fbd0536086c6c38d2b08b63612001c02f008e0a6c7da885d099a130422880cd0bd200a40088611000615cc0178001006e2174266868f08a2153c06685e9005205741b38fbd03d200741ea80330782007c1f290650e420e0a001c54f000635fa023c3671f7a011c166873f0d8201b2023c02f008e1364026821506ce3ef400e404d805e013402384d9099a085400080370052156c22c829b1f6a0e0c1f283c107aa0ff424e849704ba19f2026c2cd0ed2013411a8aa7074d0136005804d005e000430e8037000e013c2288161029e239a027c215000238f403087651ba10136014802f0022000430e8965136a38c2017c0010056013401789b50c3a3882026c5e3005200ac0088001020e0e64026803516be156c22a88030e1214742408547052a199c177404d805200ac01785e300960b14026855b08aa116406a8e1c809b00bc000826b1c39012e0088610805f00341b38fbd1af500b60ca8000801b01ac006402b8002001c035819c805300a4035812b000100a61b38fbd16be00346bc40278016076a010c5270c920cac06d401f800205740f48037009900760008037000e05740ea4019800205741018059110a0f0200ac54907aa015a004c00101820b2482b822704c609e2002c39905363ebc1628819053e29ec35d826d0b5a0f6c2e8899480070fc4009807c80030004002800300120064061820e800b000414980048007000c00280010b2e01fc118825304b2093412780c303c200545af819102f605cc14e82630c16409c6ff8f511e76095456440098012000200cc00500960002001c003000a000400c855d02b1006600280210001000e0028001049a030c002824d00ce094c00081630b2e096412781e1140e000c03f801d00d2006200ec0050002094c1188083057a007200cc255062221843d58e72800b00640004003800200640008c2500020a4c0028003000201fc1a2834d0412425c172872b00f100160008163031e001420780a2800b00040c7800300fe090c0bf80788007000400a8001000a244403f80270aba065c57f85fb036e000c0c782bd003d009e0008005004e2f040164027800217ec002c001039a028a001c0f51af500060178001004e013c0a580010052013c03f80030b3a18a4796802b1e65000603f8003007e0014014856f00c6009c027800114b602d403284b700e2023467740718ade02245e2400180fe000c01f80010052013c5b4813719d9018e03f8003004e0ecc031402f812600a401780290c5601cc013405f8766076a013c081004e00a4040805f00e2003c5b48cea80e302040488efc80bf020403f8003062a00fc020808e8053020402f80711cb6013c03f8003005210fc01f808a80e301fc001804100be02040278029087d017e02f807080c7013c03f8063000501c6038804f00fe000c26b806280e3013c03f80030082018e09a8dc280bf017c038806300fe000c02a809501f20f44032406380c6029c002405f827a017c031813d00e701fc0ed804f00fe000c2c0805f8e6a01fc001835f009f2d7c03f8003013201fc001804f1cae0204785805f012e339c5b480731d5d025e785848b07dd013e027800b19ce01fc00183cb007e025c75782b502ce03ba04bc04f00fe000c0058ce7079600fc02f87b9037605e2027c05f04a2097c0278eae80bf01fc00180811e1601c402f850719cd017e03880811e1601fc02f87c30005) (ReplayFast.packedGroup 5 0x45af800f006a005414e8a25204e0b34006801102ba017400980171f7a33e42b285670f523d2c0438dff08ca1c044d1843507323d3c25585b5004100565af800d001e0044287801b00ba0d7c661400f8002001c0288330800b00040038005001706740288c2d0019001600180050022000401a815d00ba2d7c007800b00460a0400a807703921aa4220805b0d91003e0028b5f00ba003401380251a5e000400782c4804f000431f80070082009a002c00500462d7c00680010c3a000c66488631c35008e001800106ca18741a0400580560a74011902706f200bc0028459155a000422c82f708820fd416280110066000c23f8e211c3a056c3c3400580520044000815d005e021c4d8829d0046289481382c5006a00b4556838105ee0fd421a8441095600cc01e8e251c4238740028fbd14be183c7118567004300e432f8020806709ac06a402d800200b41318976805b00bc0118465002226c44da802d1c4200f470e827f0bbe297c81e402f802200041b2861d02be259436d8fbd074500a6011802900572d7c0064029805213cc2d18313078e12ac1e18cc6805300440008441088e00a468a86a9005a2d3c1188d130f0e345a014c011000218744b286db0051008e0008011000e0eac5af800d076626c41af837f07e60b7c0ed84410046000401a8fbd0ace334c66784b7005d00a635482311996333c3c38cd0804b000c6cb401f801639aa00dc35f1a55003e23284f304d62112006c003001a003c02e8d8a801b003c0008007001a0a7400d8011003e009c14b80411b11007e02e800e8037001c02e819c801b003c02e800100360eac0b4800c80370004003819d06ca04b401b82150052203422084471b2a0004003819d059a05743d4801b1cf239f4021889280370a7451283ab128e00340368d8d08ce010c6c9400f803e003c00d83650099006e00f800f195e003c681801b19ee1b94012400f803600ac0078365006600a60148045800230c450481bb03ae0b3418086f7030d00a600080071d7e1d643158a091bb63b6476b81d71061003e015800f0036000400380291d7e3b3c16e83cb00aa044a014c01b000200d414f86ef008a3cec0148f46808b00ac287801d1b1100ae00180010056011401a81eb001e0a7c377872f00f50116015801b0002001c75f8e451d9e1b9462182a08057003c38d80df1a85007e00f800305ae3da200fc00301a1006e00d800300021874707401b800203fc022802b0002007c16686f7053a2894008801b0c4a1c6c6818c4f18961aa411882351ede011c22084310866168c5c484ed09620f3c242846f0e4e253c1d040478f0e1392022c02b003e)) (q (ReplayFast.packedGroup 3 0x4003871b033a004400080070e3606745af800d00122594007829d0a6e0e6400a80130a5e34ca00ac5e509220b545af80010e360d940ae859504a2144400c816d060e00ea009c0031b45003e007871b16be003400980030002001c0ce8015008a0c540a68d310776239c62882e71b51005625d839300d9004e00080070e3606745af800d008a004c29781431ba1004e00080070e36067402280031a8d003e0018b5f001a1c6c3728dab0a5e34ea002c00516be0034007871b002614bc6954013800635f2007c00300022d7c006800f006a004c7a48f5d00060fa414e874b1faa33ec018801e80272d7c006801509a2) (q (ReplayFast.packedGroup 2 0xac004800d00ba003c0228001000e017c3728049010e331c2f78d18801f000c004800d00ba003c6888045010d003e004800d001e000400380f3008a076a007c00300ba1b947c88d21079600fc2128000801b00043728007008a003c00681da801f000c0228001000e02740ed400d876636842f78d2e8013) (ReplayFast.packedGroup 1 0x30002001c0028009001600440ce801d00ba01bc41983b31389002e00080070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35055 : (runProg 6 (evenMask 217) (s35055,get4 s35055 0) p35055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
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
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h7 h9 h34 h50 h51 h53 h55 h57 h68 h69 h73 h74 h75 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35055 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1229 96),Z5376,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2029 u119 119),Z6392,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7346 u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z350 u69 69),Z4212,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1397,Z5720,Z1397,Z1397⟩,⟨(R Z2240 u75 75),Z6646,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7460,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z705,Z4661,Z705,Z705⟩,⟨(R u96 Z1549 96),Z5867,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),Z6990,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,(R Z7583 u118 118),Z3339,Z3339⟩⟩,⟨⟨Z991,Z5083,Z991,Z991⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6164 u7 7),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2628,(R (R Z7123 u7 7) u118 118),Z2628,Z2628⟩,⟨Z3616,(R Z7788 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3859,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1281,Z5480,Z1281,Z1281⟩,⟨(R u112 Z2070 112),(R Z6432 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2997,(R Z7374 u75 75),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z504 74),Z4353,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1426 32),Z5760,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),Z6710,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3175,(R Z7480 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z774,Z4717,Z774,Z774⟩,⟨(R u32 Z1581 32),Z6049,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2430 112),Z7021,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3437,Z7611,Z3437,Z3437⟩⟩,⟨⟨Z1028,Z5184,Z1028,Z1028⟩,⟨(R Z1843 u4 4),(R Z6264 u75 75),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2673,(R Z7151 u7 7),Z2673,Z2673⟩,⟨Z3651,(R Z7848 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3876,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1331 u10 10),Z5584,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2136,Z6512,Z2136,Z2136⟩,⟨Z3037,Z7398,Z3037,Z3037⟩⟩,⟨⟨(R Z590 u4 4),Z4477,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1482,Z5806,Z1482,Z1482⟩,⟨Z2326,(R Z6919 u75 75),Z2326,Z2326⟩,⟨Z3234,Z7514,Z3234,Z3234⟩⟩,⟨⟨Z897,Z4843,Z897,Z897⟩,⟨(R u32 Z1642 32),(R (R Z6106 u7 7) u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2474 112),(R Z7071 u7 7),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3498,(R Z7700 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z1113,Z5257,Z1113,Z1113⟩,⟨(R (R Z1920 u69 69) u117 117),Z6300,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u55 Z2795 55),(R Z7293 u75 75),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4037,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1355,Z5681,Z1355,Z1355⟩,⟨Z2202,Z6596,Z2202,Z2202⟩,⟨Z3086,Z7420,Z3086,Z3086⟩⟩,⟨⟨Z654,Z4589,Z654,Z654⟩,⟨Z1511,Z5835,Z1511,Z1511⟩,⟨Z2343,Z6951,Z2343,Z2343⟩,⟨Z3317,Z7543,Z3317,Z3317⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5007,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1658 96),(R Z6137 u7 7),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2509 113),(R Z7092 u7 7),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3555,Z7720,Z3555,Z3555⟩⟩,⟨⟨(R u85 Z1185 85),Z5304,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z1975 u98 98) u118 118),Z6342,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2924 113),(R Z7314 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1238 96),Z5393,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6406,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2984,(R Z7351 u75 75),Z2984,Z2984⟩⟩,⟨⟨(R Z377 u7 7),Z4233,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R Z1407 u75 75),Z5729,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u48 Z2249 48),(R Z6656 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3141,Z7465,Z3141,Z3141⟩⟩,⟨⟨Z721,Z4676,Z721,Z721⟩,⟨(R u96 Z1559 96),Z5871,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),(R Z7004 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3393,Z7597,Z3393,Z3393⟩⟩,⟨⟨(R Z1012 u4 4),Z5132,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1799,(R Z6168 u7 7),Z1799,Z1799⟩,⟨Z2648,(R Z7137 u7 7),Z2648,Z2648⟩,⟨Z3620,Z7795,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3863,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R Z1302 u81 81),Z5508,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2076 112),Z6444,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,(R (R Z7378 u75 75) u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4385,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5766,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),(R Z6887 u7 7),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3182,Z7487,Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4729,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1601 96),Z6066,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),(R (R Z7055 u7 7) u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3447,Z7616,Z3447,Z3447⟩⟩,⟨⟨(R u68 Z1034 68),Z5192,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R Z1865 u98 98),(R Z6272 u75 75),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2677,(R Z7156 u7 7),Z2677,Z2677⟩,Z3665⟩⟩,⟨⟨⟨Z261,Z3881,Z261,Z261⟩,⟨Z1338,Z5603,Z1338,Z1338⟩,⟨(R u34 Z2150 34),Z6532,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3047,Z7404,Z3047,Z3047⟩⟩,⟨⟨(R u68 Z611 68),Z4492,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u85 Z1497 85),Z5815,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2330,(R Z6925 u75 75),Z2330,Z2330⟩,⟨Z3260,Z7519,Z3260,Z3260⟩⟩,⟨⟨(R Z908 u50 50),Z4897,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1646 96),(R Z6113 u7 7),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),(R Z7076 u7 7),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3506,Z7705,Z3506,Z3506⟩⟩,⟨⟨(R u85 Z1124 85),Z5261,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u34 Z1930 34),Z6316,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z7299 u75 75),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,Z3739⟩⟩,⟨⟨⟨Z331,Z4124,Z331,Z331⟩,⟨Z1372,Z5686,Z1372,Z1372⟩,⟨Z2207,Z6604,Z2207,Z2207⟩,⟨Z3093,Z7436,Z3093,Z3093⟩⟩,⟨⟨(R Z668 u69 69),Z4609,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1521 32),Z5853,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2347,Z6963,Z2347,Z2347⟩,⟨Z3321,(R Z7547 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z968,Z5058,Z968,Z968⟩,⟨(R u34 Z1723 34),(R Z6141 u7 7),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z7098 u7 7),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3561,Z7769,Z3561,Z3561⟩⟩,⟨⟨(R Z1199 u119 119),Z5309,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 Z1989 55),Z6349,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u113 Z2933 113),(R Z7319 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3848,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u96 Z1245 96),Z5405,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z6416,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,(R Z7364 u75 75),Z2988,Z2988⟩⟩,⟨⟨(R u68 Z385 68),Z4277,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R Z1411 u75 75),Z5741,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2259 48),Z6672,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3153 u117 117),(R Z7469 u118 118),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z740,Z4692,Z740,Z740⟩,⟨(R u32 Z1573 32),Z5942,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2403 48),Z7009,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3399,Z7602,Z3399,Z3399⟩⟩,⟨⟨(R u68 Z1018 68),Z5142,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1813,(R Z6240 u75 75),Z1813,Z1813⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7142 u7 7),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3637,Z7802,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3867,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1307,Z5537,Z1307,Z1307⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6498,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7385 u75 75),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z522,Z4405,Z522,Z522⟩,⟨(R u96 Z1450 96),Z5777,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2307,(R Z6893 u7 7),Z2307,Z2307⟩,⟨(R Z3206 u118 118),Z7493,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4763,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1605 96),Z6078,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),(R (R Z7061 u7 7) u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,(R Z7624 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5217,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1880,(R Z6284 u75 75),Z1880,Z1880⟩,⟨Z2748,(R Z7161 u7 7),Z2748,Z2748⟩,Z3680⟩⟩,⟨⟨⟨Z270,Z3902,Z270,Z270⟩,⟨(R u74 Z1343 74),Z5649,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2168,Z6572,Z2168,Z2168⟩,⟨Z3051,Z7409,Z3051,Z3051⟩⟩,⟨⟨Z626,Z4509,Z626,Z626⟩,⟨(R u85 Z1501 85),Z5825,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2335,(R Z6930 u75 75),Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7532,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z927,Z4904,Z927,Z927⟩,⟨(R u96 Z1650 96),(R Z6118 u7 7),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),(R Z7081 u7 7),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3514,Z7710,Z3514,Z3514⟩⟩,⟨⟨Z1133,Z5265,Z1133,Z1133⟩,⟨(R u34 Z1941 34),Z6320,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2840,(R Z7304 u75 75),Z2840,Z2840⟩,Z3760⟩⟩,⟨⟨⟨Z336,Z4161,Z336,Z336⟩,⟨Z1377,Z5694,Z1377,Z1377⟩,⟨Z2217,Z6620,Z2217,Z2217⟩,⟨Z3103,Z7442,Z3103,Z3103⟩⟩,⟨⟨Z679,Z4625,Z679,Z679⟩,⟨(R u32 Z1531 32),Z5857,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),Z6968,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3325,Z7554,Z3325,Z3325⟩⟩,⟨⟨Z982,Z5063,Z982,Z982⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),(R Z6148 u7 7),(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R (R Z2574 u98 98) u118 118),(R (R Z7102 u7 7) u118 118),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3574,Z7774,Z3574,Z3574⟩⟩,⟨⟨(R u32 Z1209 32),Z5360,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z6358,Z2007,Z2007⟩,⟨(R u113 Z2939 113),(R Z7325 u75 75),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3855,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1275 u9 9),Z5414,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2061 112),Z6424,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2993,(R Z7369 u75 75),Z2993,Z2993⟩⟩,⟨⟨Z403,Z4333,Z403,Z403⟩,⟨(R u32 Z1418 32),Z5745,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2273 112),(R Z6686 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,(R Z7474 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z764,Z4705,Z764,Z764⟩,⟨(R u32 Z1577 32),(R Z6040 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2409 48),Z7015,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3430,Z7606,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z1023 68),Z5146,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1818,(R Z6252 u75 75),Z1818,Z1818⟩,⟨Z2669,(R Z7146 u7 7),Z2669,Z2669⟩,⟨Z3644,(R Z7811 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3871,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1325,Z5561,Z1325,Z1325⟩,⟨Z2130,Z6504,Z2130,Z2130⟩,⟨Z3028,(R (R Z7391 u75 75) u118 118),Z3028,Z3028⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4445,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5785,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,(R Z6898 u7 7),Z2313,Z2313⟩,⟨Z3211,Z7498,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4780,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1624,Z6090,Z1624,Z1624⟩,⟨(R u48 Z2467 48),(R (R Z7066 u7 7) u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3489,Z7631,Z3489,Z3489⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5242,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6292 u75 75),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7166 u7 7) u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3703⟩⟩,⟨⟨⟨Z289,Z3997,Z289,Z289⟩,⟨(R u74 Z1350 74),Z5669,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2189,(R Z6582 u118 118),Z2189,Z2189⟩,⟨Z3075,Z7415,Z3075,Z3075⟩⟩,⟨⟨Z634,Z4537,Z634,Z634⟩,⟨(R u85 Z1506 85),Z5829,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2339,Z6938,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7537,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4926,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1654 96),(R Z6126 u7 7),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2487 112),(R Z7087 u7 7),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3539,Z7715,Z3539,Z3539⟩⟩,⟨⟨(R u55 Z1166 55),Z5280,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6328,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7309 u75 75),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3764⟩⟩,⟨⟨⟨Z346,Z4177,Z346,Z346⟩,⟨Z1385,Z5706,Z1385,Z1385⟩,⟨Z2236,Z6629,Z2236,Z2236⟩,⟨Z3109,Z7455,Z3109,Z3109⟩⟩,⟨⟨(R Z697 u10 10),Z4633,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1535 32),Z5862,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),Z6984,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,Z7579,Z3331,Z3331⟩⟩,⟨⟨(R Z986 u81 81),Z5069,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1765,(R (R Z6152 u7 7) u118 118),Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R Z7119 u7 7),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3595,Z7781,Z3595,Z3595⟩⟩,⟨⟨(R u32 Z1216 32),Z5368,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2024 u119 119),Z6376,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2962,(R Z7330 u75 75),Z2962,Z2962⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z1232 96),Z5381,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z6396,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7347 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z352 u69 69),Z4217,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1399,Z5724,Z1399,Z1399⟩,⟨(R Z2241 u75 75),Z6648,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3128 u57 57),Z7461,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z706,Z4665,Z706,Z706⟩,⟨(R u96 Z1556 96),Z5868,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),Z7001,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,Z7585,Z3372,Z3372⟩⟩,⟨⟨Z993,Z5097,Z993,Z993⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6165 u7 7),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2645,(R Z7125 u7 7),Z2645,Z2645⟩,⟨Z3617,(R Z7789 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3860,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1287,Z5505,Z1287,Z1287⟩,⟨(R u112 Z2071 112),Z6438,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2998,(R Z7375 u75 75),Z2998,Z2998⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4357,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1430 32),Z5763,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),Z6712,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3176,(R Z7481 u118 118),Z3176,Z3176⟩⟩,⟨⟨(R Z775 u75 75),Z4720,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1582 32),Z6050,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),Z7025,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3439,Z7612,Z3439,Z3439⟩⟩,⟨⟨(R u68 Z1029 68),Z5185,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u68 Z1854 68),(R Z6266 u75 75),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2674,(R Z7152 u7 7),Z2674,Z2674⟩,Z3656⟩⟩,⟨⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R Z1333 u10 10),Z5585,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u34 Z2138 34),(R Z6516 u118 118),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3042,Z7400,Z3042,Z3042⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4480,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨Z1485,Z5810,Z1485,Z1485⟩,⟨Z2327,(R Z6921 u75 75),Z2327,Z2327⟩,⟨Z3250,Z7515,Z3250,Z3250⟩⟩,⟨⟨(R Z905 u50 50),Z4848,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1643 96),(R (R Z6108 u7 7) u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2475 112),(R Z7073 u7 7),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3500,Z7702,Z3500,Z3500⟩⟩,⟨⟨Z1114,Z5258,Z1114,Z1114⟩,⟨(R (R Z1922 u69 69) u117 117),Z6306,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u55 Z2796 55),(R Z7294 u75 75),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3716⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4041,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1360,Z5683,Z1360,Z1360⟩,⟨Z2203,Z6598,Z2203,Z2203⟩,⟨Z3087,Z7421,Z3087,Z3087⟩⟩,⟨⟨Z660,Z4597,Z660,Z660⟩,⟨(R u85 Z1512 85),Z5836,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2344,Z6952,Z2344,Z2344⟩,⟨Z3318,Z7544,Z3318,Z3318⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5024,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6138 u7 7),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),(R Z7093 u7 7),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3557,(R Z7725 u118 118),Z3557,Z3557⟩⟩,⟨⟨(R u85 Z1186 85),Z5305,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6344,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2927 113),(R (R Z7315 u75 75) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3842,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R u96 Z1241 96),Z5394,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z6407,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2985,(R Z7352 u75 75),Z2985,Z2985⟩⟩,⟨⟨(R (R Z378 u4 4) u7 7),Z4236,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨Z1408,Z5733,Z1408,Z1408⟩,⟨(R u48 Z2253 48),Z6664,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3147,Z7466,Z3147,Z3147⟩⟩,⟨⟨Z724,Z4677,Z724,Z724⟩,⟨(R u96 Z1560 96),Z5872,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),Z7006,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3394,Z7598,Z3394,Z3394⟩⟩,⟨⟨(R Z1014 u4 4),Z5133,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1808,(R Z6234 u75 75),Z1808,Z1808⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7138 u7 7),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3632,Z7796,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3864,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5526,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨Z3009,(R Z7381 u75 75),Z3009,Z3009⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4389,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5774,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,(R Z6888 u7 7),Z2295,Z2295⟩,⟨Z3184,Z7488,Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4732,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1602 96),Z6070,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),(R (R Z7057 u7 7) u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3452,Z7617,Z3452,Z3452⟩⟩,⟨⟨(R u68 Z1035 68),Z5197,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1871,(R (R Z6274 u75 75) u118 118),Z1871,Z1871⟩,⟨Z2678,(R Z7157 u7 7),Z2678,Z2678⟩,Z3666⟩⟩,⟨⟨⟨Z262,Z3885,Z262,Z262⟩,⟨(R u74 Z1339 74),Z5624,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u34 Z2153 34),Z6569,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3048,Z7405,Z3048,Z3048⟩⟩,⟨⟨Z618,Z4493,Z618,Z618⟩,⟨Z1498,Z5816,Z1498,Z1498⟩,⟨Z2331,(R Z6926 u75 75),Z2331,Z2331⟩,⟨(R Z3261 u119 119),Z7520,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z920,Z4900,Z920,Z920⟩,⟨(R u96 Z1647 96),(R Z6114 u7 7),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),(R (R Z7077 u7 7) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3509,Z7706,Z3509,Z3509⟩⟩,⟨⟨(R u85 Z1126 85),Z5262,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u34 Z1931 34),Z6317,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z7300 u75 75),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,Z3756⟩⟩,⟨⟨⟨Z332,Z4137,Z332,Z332⟩,⟨Z1374,Z5687,Z1374,Z1374⟩,⟨Z2209,Z6608,Z2209,Z2209⟩,⟨Z3099,Z7437,Z3099,Z3099⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4613,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1522 32),Z5854,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),Z6964,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3322,Z7550,Z3322,Z3322⟩⟩,⟨⟨Z969,Z5060,Z969,Z969⟩,⟨(R u34 Z1725 34),(R Z6142 u7 7),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2550 113),(R Z7099 u7 7),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3564,Z7770,Z3564,Z3564⟩⟩,⟨⟨Z1201,Z5312,Z1201,Z1201⟩,⟨(R u55 Z1994 55),Z6350,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u113 Z2934 113),(R Z7321 u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3849,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1247 96),Z5407,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6418,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2989,(R (R Z7365 u75 75) u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u68 Z386 68),Z4289,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R Z1412 u75 75),Z5742,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u48 Z2260 48),(R Z6680 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3155 u117 117),Z7471,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z743,Z4693,Z743,Z743⟩,⟨(R u32 Z1574 32),(R Z6030 u7 7),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2404 48),Z7010,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3424,Z7603,Z3424,Z3424⟩⟩,⟨⟨Z1019,Z5143,Z1019,Z1019⟩,⟨Z1814,(R Z6242 u75 75),Z1814,Z1814⟩,⟨Z2663,(R Z7143 u7 7),Z2663,Z2663⟩,⟨Z3639,Z7805,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3868,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨Z1312,Z5540,Z1312,Z1312⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6499,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7386 u75 75),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z531,Z4413,Z531,Z531⟩,⟨(R u96 Z1451 96),Z5778,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2308,(R Z6894 u7 7),Z2308,Z2308⟩,⟨Z3207,Z7494,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4773,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),Z6080,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),(R (R Z7062 u7 7) u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3460,(R Z7625 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5224,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1886,(R Z6286 u75 75),Z1886,Z1886⟩,⟨Z2749,(R Z7162 u7 7),Z2749,Z2749⟩,Z3697⟩⟩,⟨⟨⟨Z272,Z3938,Z272,Z272⟩,⟨(R u74 Z1347 74),Z5658,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2169 74),Z6574,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3052,Z7410,Z3052,Z3052⟩⟩,⟨⟨Z628,Z4512,Z628,Z628⟩,⟨Z1502,Z5826,Z1502,Z1502⟩,⟨Z2336,(R Z6931 u75 75),Z2336,Z2336⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7533,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4909,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1651 96),(R Z6119 u7 7),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),(R Z7082 u7 7),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3530,Z7711,Z3530,Z3530⟩⟩,⟨⟨Z1138,Z5266,Z1138,Z1138⟩,⟨(R u34 Z1943 34),Z6322,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u55 Z2841 55),(R Z7305 u75 75),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3761⟩⟩,⟨⟨⟨Z343,Z4169,Z343,Z343⟩,⟨Z1380,Z5697,Z1380,Z1380⟩,⟨Z2218,Z6624,Z2218,Z2218⟩,⟨Z3104,Z7443,Z3104,Z3104⟩⟩,⟨⟨Z680,Z4628,Z680,Z680⟩,⟨(R u32 Z1532 32),Z5859,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),Z6969,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3326,Z7555,Z3326,Z3326⟩⟩,⟨⟨(R Z983 u81 81),Z5066,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u50 50),(R (R Z6149 u7 7) u118 118),(R (R u34 (R Z1735 u33 33) 34) u50 50),(R (R u34 (R Z1735 u33 33) 34) u50 50)⟩,⟨(R u113 Z2603 113),(R Z7104 u7 7),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3575,Z7775,Z3575,Z3575⟩⟩,⟨⟨(R u32 Z1210 32),Z5362,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2014,Z6360,Z2014,Z2014⟩,⟨Z2946,(R Z7326 u75 75),Z2946,Z2946⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3856,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5416,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2064 112),Z6426,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2994,(R Z7370 u75 75),Z2994,Z2994⟩⟩,⟨⟨(R u74 Z497 74),Z4337,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1419 32),Z5746,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),(R Z6688 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3163,Z7476,Z3163,Z3163⟩⟩,⟨⟨(R Z771 u75 75),Z4708,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1578 32),Z6042,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),Z7016,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3433,(R Z7607 u118 118),Z3433,Z3433⟩⟩,⟨⟨Z1024,Z5147,Z1024,Z1024⟩,⟨(R u34 Z1819 34),(R Z6258 u75 75),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2670,(R (R Z7147 u7 7) u118 118),Z2670,Z2670⟩,⟨Z3645,Z7816,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3872,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R Z1328 u10 10),Z5574,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2133 u73 73),Z6506,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3031,(R Z7395 u75 75),Z3031,Z3031⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4449,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5787,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,(R Z6899 u7 7),Z2314,Z2314⟩,⟨(R u55 Z3222 55),Z7499,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4782,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1628 32),Z6092,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2471 48),(R (R Z7067 u7 7) u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3491,Z7697,Z3491,Z3491⟩⟩,⟨⟨Z1095,Z5247,Z1095,Z1095⟩,⟨(R (R Z1897 u33 33) u53 53),Z6294,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7170 u7 7),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3704⟩⟩,⟨⟨⟨Z293,Z4013,Z293,Z293⟩,⟨Z1351,Z5671,Z1351,Z1351⟩,⟨Z2193,(R Z6584 u118 118),Z2193,Z2193⟩,⟨Z3077,Z7416,Z3077,Z3077⟩⟩,⟨⟨Z638,Z4545,Z638,Z638⟩,⟨(R u85 Z1507 85),Z5831,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2340,Z6939,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7538,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4932,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1655 96),(R Z6128 u7 7),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z7088 u7 7),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3540,Z7716,Z3540,Z3540⟩⟩,⟨⟨(R (R Z1169 u7 7) u21 21),Z5293,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R Z1972 u98 98),(R Z6330 u118 118),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7311 u75 75),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3765⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4181,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1388,Z5707,Z1388,Z1388⟩,⟨(R Z2237 u75 75),Z6632,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3115,(R Z7456 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z702 74),Z4641,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1546 96),Z5863,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),Z6985,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,Z7580,Z3333,Z3333⟩⟩,⟨⟨(R Z988 u81 81),Z5070,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1770,(R Z6158 u7 7),Z1770,Z1770⟩,⟨(R u113 Z2616 113),(R Z7120 u7 7),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,(R Z7782 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z1218 32),Z5369,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,(R Z6382 u118 118),Z2025,Z2025⟩,⟨Z2965,(R Z7331 u75 75),Z2965,Z2965⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1235 96),Z5389,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z6398,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2972 u50 50),(R (R Z7348 u75 75) u118 118),(R Z2972 u50 50),(R Z2972 u50 50)⟩⟩,⟨⟨Z353,Z4225,Z353,Z353⟩,⟨Z1401,Z5726,Z1401,Z1401⟩,⟨(R u48 Z2247 48),Z6650,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7462,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4669,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1557 96),Z5869,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),Z7002,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,Z7586,Z3378,Z3378⟩⟩,⟨⟨(R Z1010 u4 4),Z5122,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1796,(R Z6166 u7 7),Z1796,Z1796⟩,⟨Z2646,(R Z7126 u7 7),Z2646,Z2646⟩,⟨Z3618,(R Z7790 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3861,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1293,Z5506,Z1293,Z1293⟩,⟨(R u112 Z2073 112),Z6440,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,(R Z7376 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4361,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1431 32),Z5764,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2285 112),(R (R Z6885 u7 7) u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3180,(R Z7482 u118 118),Z3180,Z3180⟩⟩,⟨⟨Z777,Z4721,Z777,Z777⟩,⟨(R u96 Z1599 96),Z6051,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),(R (R Z7053 u7 7) u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3445,(R Z7613 u118 118),Z3445,Z3445⟩⟩,⟨⟨Z1030,Z5186,Z1030,Z1030⟩,⟨(R u68 Z1863 68),(R Z6268 u75 75),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2675,(R (R Z7153 u7 7) u118 118),Z2675,Z2675⟩,Z3661⟩⟩,⟨⟨⟨Z249,Z3879,Z249,Z249⟩,⟨Z1335,Z5586,Z1335,Z1335⟩,⟨(R u34 Z2141 34),Z6524,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3043,Z7402,Z3043,Z3043⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z4485,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R Z1487 u21 21),Z5813,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2328,(R Z6923 u75 75),Z2328,Z2328⟩,⟨Z3256,Z7516,Z3256,Z3256⟩⟩,⟨⟨(R Z906 u50 50),Z4854,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1644 96),(R Z6110 u7 7),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2476 112),(R Z7074 u7 7),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3503,Z7703,Z3503,Z3503⟩⟩,⟨⟨(R Z1119 u21 21),Z5259,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6308,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u55 Z2797 55),(R Z7296 u75 75),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4101,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1363,Z5684,Z1363,Z1363⟩,⟨Z2204,Z6600,Z2204,Z2204⟩,⟨Z3088,Z7422,Z3088,Z3088⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4601,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1515,Z5837,Z1515,Z1515⟩,⟨Z2345,Z6960,Z2345,Z2345⟩,⟨Z3319,Z7545,Z3319,Z3319⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5028,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6139 u7 7),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7094 u7 7),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3559,Z7730,Z3559,Z3559⟩⟩,⟨⟨(R u85 Z1188 85),Z5306,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1977,Z6346,Z1977,Z1977⟩,⟨(R u113 Z2928 113),(R Z7317 u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3845,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1242 96),Z5395,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z6408,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2986,(R Z7362 u75 75),Z2986,Z2986⟩⟩,⟨⟨(R Z379 u4 4),Z4245,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R Z1409 u75 75),Z5738,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u48 Z2254 48),Z6668,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3150,Z7467,Z3150,Z3150⟩⟩,⟨⟨Z736,Z4681,Z736,Z736⟩,⟨(R u96 Z1561 96),Z5895,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),Z7007,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,Z7599,Z3395,Z3395⟩⟩,⟨⟨(R Z1015 u4 4),Z5137,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1809,(R Z6236 u75 75),Z1809,Z1809⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7139 u7 7),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3633,Z7797,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3865,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5529,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2084,Z6448,Z2084,Z2084⟩,⟨Z3018,(R Z7382 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z518,Z4397,Z518,Z518⟩,⟨(R u96 Z1445 96),Z5775,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2304,(R Z6890 u7 7),Z2304,Z2304⟩,⟨Z3191,Z7490,Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4751,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1603 96),Z6074,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),(R (R Z7059 u7 7) u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3454,(R Z7618 u118 118),Z3454,Z3454⟩⟩,⟨⟨Z1037,Z5203,Z1037,Z1037⟩,⟨Z1873,(R (R Z6276 u75 75) u118 118),Z1873,Z1873⟩,⟨Z2679,(R (R Z7158 u7 7) u118 118),Z2679,Z2679⟩,Z3668⟩⟩,⟨⟨⟨Z263,Z3886,Z263,Z263⟩,⟨(R u74 Z1341 74),Z5630,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2159 u10 10),Z6570,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3049,(R Z7406 u118 118),Z3049,Z3049⟩⟩,⟨⟨Z621,Z4496,Z621,Z621⟩,⟨Z1499,Z5823,Z1499,Z1499⟩,⟨Z2332,(R (R Z6927 u75 75) u118 118),Z2332,Z2332⟩,⟨(R Z3262 u119 119),Z7521,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z922,Z4901,Z922,Z922⟩,⟨(R u96 Z1648 96),(R Z6115 u7 7),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),(R Z7079 u7 7),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3510,(R Z7707 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u85 Z1127 85),Z5263,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1934,Z6318,Z1934,Z1934⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z7301 u75 75),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z3758⟩⟩,⟨⟨⟨Z333,Z4148,Z333,Z333⟩,⟨Z1375,Z5692,Z1375,Z1375⟩,⟨Z2212,(R Z6610 u118 118),Z2212,Z2212⟩,⟨Z3100,Z7438,Z3100,Z3100⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4617,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z5855,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2350 48),Z6965,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3323,Z7551,Z3323,Z3323⟩⟩,⟨⟨Z971,Z5061,Z971,Z971⟩,⟨(R u34 Z1727 34),(R Z6143 u7 7),(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u113 Z2552 113),(R Z7100 u7 7),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3566,(R Z7771 u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u32 Z1203 32),Z5353,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1999 u7 7),Z6351,(R Z1999 u7 7),(R Z1999 u7 7)⟩,⟨(R u113 Z2936 113),(R Z7323 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3852,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1254,Z5408,Z1254,Z1254⟩,⟨(R u48 Z2050 48),Z6420,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2990,(R Z7367 u75 75),Z2990,Z2990⟩⟩,⟨⟨(R u68 Z391 68),Z4293,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1413,Z5743,Z1413,Z1413⟩,⟨(R u48 Z2261 48),(R Z6682 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3156 u117 117),Z7472,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z748 u7 7),Z4697,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u32 Z1575 32),(R Z6032 u7 7),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),Z7013,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3427,Z7604,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z1021 68),Z5144,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1815,(R Z6244 u75 75),Z1815,Z1815⟩,⟨Z2664,(R Z7144 u7 7),Z2664,Z2664⟩,⟨Z3641,Z7806,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z3869,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨Z1316,Z5541,Z1316,Z1316⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6500,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7387 u75 75),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4417,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5779,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2311,(R Z6895 u7 7),Z2311,Z2311⟩,⟨(R Z3208 u118 118),Z7495,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4775,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1607 96),(R Z6082 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z7063 u7 7) u75 75) u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3465,(R Z7626 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5230,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6288 u75 75),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2750,(R (R Z7164 u7 7) u118 118),Z2750,Z2750⟩,Z3699⟩⟩,⟨⟨⟨Z287,Z3954,Z287,Z287⟩,⟨Z1348,Z5666,Z1348,Z1348⟩,⟨(R u74 Z2172 74),Z6576,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3054,Z7412,Z3054,Z3054⟩⟩,⟨⟨Z632,Z4533,Z632,Z632⟩,⟨(R u85 Z1503 85),Z5827,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2337,Z6933,Z2337,Z2337⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7534 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z931 u81 81),Z4910,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1652 96),(R Z6120 u7 7),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),(R Z7084 u7 7),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3536,Z7712,Z3536,Z3536⟩⟩,⟨⟨(R Z1147 u118 118),Z5267,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1954,Z6324,Z1954,Z1954⟩,⟨(R u55 Z2843 55),(R Z7306 u75 75),(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3762⟩⟩,⟨⟨⟨Z344,Z4172,Z344,Z344⟩,⟨Z1381,Z5702,Z1381,Z1381⟩,⟨Z2226,Z6626,Z2226,Z2226⟩,⟨Z3105,Z7453,Z3105,Z3105⟩⟩,⟨⟨(R Z694 u10 10),Z4629,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1533 32),Z5860,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),Z6970,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3327,Z7556,Z3327,Z3327⟩⟩,⟨⟨(R Z984 u81 81),Z5067,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u50 50),(R (R Z6150 u7 7) u118 118),(R (R u34 (R Z1736 u33 33) 34) u50 50),(R (R u34 (R Z1736 u33 33) 34) u50 50)⟩,⟨(R u113 Z2604 113),(R Z7105 u7 7),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3577,Z7776,Z3577,Z3577⟩⟩,⟨⟨(R u32 Z1212 32),Z5363,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2016,Z6368,Z2016,Z2016⟩,⟨Z2958,(R (R Z7327 u75 75) u118 118),Z2958,Z2958⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3857,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5453,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2065 112),Z6428,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2995,(R Z7371 u75 75),Z2995,Z2995⟩⟩,⟨⟨(R u74 Z498 74),Z4345,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1424 32),Z5747,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2275 112),Z6704,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3165,Z7477,Z3165,Z3165⟩⟩,⟨⟨(R Z772 u75 75),Z4709,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1579 32),Z6046,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2428 112),(R Z7017 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3434,Z7609,Z3434,Z3434⟩⟩,⟨⟨(R u68 Z1025 68),Z5164,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u34 Z1820 34),(R Z6260 u75 75),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2671,(R Z7149 u7 7),Z2671,Z2671⟩,⟨Z3647,Z7817,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3874,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1329,Z5576,Z1329,Z1329⟩,⟨(R Z2134 u73 73),Z6508,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3032,(R Z7396 u75 75),Z3032,Z3032⟩⟩,⟨⟨Z565,Z4461,Z565,Z565⟩,⟨Z1466,Z5794,Z1466,Z1466⟩,⟨Z2315,(R Z6900 u7 7),Z2315,Z2315⟩,⟨(R u55 Z3225 55),Z7500,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z883,Z4819,Z883,Z883⟩,⟨(R u32 Z1629 32),Z6094,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2472 112),(R Z7068 u7 7),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3495,Z7698,Z3495,Z3495⟩⟩,⟨⟨Z1108,Z5252,Z1108,Z1108⟩,⟨Z1899,Z6296,Z1899,Z1899⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7171 u7 7),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4029,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u74 Z1352 74),Z5674,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2197,Z6592,Z2197,Z2197⟩,⟨Z3078,Z7417,Z3078,Z3078⟩⟩,⟨⟨(R Z641 u9 9),Z4569,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u85 Z1509 85),Z5832,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2341,Z6946,Z2341,Z2341⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7539,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z936,Z4993,Z936,Z936⟩,⟨(R u96 Z1656 96),(R Z6134 u7 7),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2506 113),(R Z7089 u7 7),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3542,Z7717,Z3542,Z3542⟩⟩,⟨⟨(R u85 Z1175 85),Z5298,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6332 u118 118),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R Z2892 u118 118),(R Z7312 u75 75),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3767⟩⟩,⟨⟨⟨(R Z348 u69 69),Z4185,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1390,Z5712,Z1390,Z1390⟩,⟨(R Z2238 u75 75),(R Z6636 u118 118),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3121,Z7458,Z3121,Z3121⟩⟩,⟨⟨(R u74 Z703 74),Z4645,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1547 96),Z5864,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),Z6986,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,Z7581,Z3335,Z3335⟩⟩,⟨⟨Z989,Z5071,Z989,Z989⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6160 u7 7),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2617 113),(R Z7121 u7 7),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,Z7784,Z3614,Z3614⟩⟩,⟨⟨(R u32 Z1219 32),Z5370,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2026 u119 119),(R Z6384 u118 118),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7344 u75 75),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3830,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R u96 Z1236 96),Z5391,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z6405,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2978,(R Z7350 u75 75),Z2978,Z2978⟩⟩,⟨⟨(R (R Z375 u4 4) u7 7),Z4229,(R (R Z375 u4 4) u7 7),(R (R Z375 u4 4) u7 7)⟩,⟨Z1404,Z5727,Z1404,Z1404⟩,⟨(R u48 Z2248 48),Z6652,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7463 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4673,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1558 96),Z5870,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),Z7003,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3380,Z7587,Z3380,Z3380⟩⟩,⟨⟨Z1011,Z5127,Z1011,Z1011⟩,⟨Z1797,(R Z6167 u7 7),Z1797,Z1797⟩,⟨Z2647,(R Z7127 u7 7),Z2647,Z2647⟩,⟨Z3619,Z7794,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3862,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5507,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2074 112),Z6442,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,(R Z7377 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4365,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5765,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2286 112),(R Z6886 u7 7),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3181,Z7486,Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4725,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1600 96),Z6058,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),(R (R Z7054 u7 7) u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3446,Z7615,Z3446,Z3446⟩⟩,⟨⟨(R u68 Z1031 68),Z5189,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u68 Z1864 68),(R Z6270 u75 75),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2676,(R Z7155 u7 7),Z2676,Z2676⟩,Z3663⟩⟩,⟨⟨⟨Z256,Z3880,Z256,Z256⟩,⟨(R u74 Z1336 74),Z5597,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u34 Z2144 34),Z6528,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3046,Z7403,Z3046,Z3046⟩⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z4489,(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,⟨(R Z1490 u21 21),Z5814,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2329,(R Z6924 u75 75),Z2329,Z2329⟩,⟨(R Z3259 u119 119),(R Z7517 u118 118),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z907 u50 50),Z4875,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1645 96),(R Z6112 u7 7),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2477 112),(R Z7075 u7 7),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3505,Z7704,Z3505,Z3505⟩⟩,⟨⟨(R u85 Z1122 85),Z5260,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1924,Z6314,Z1924,Z1924⟩,⟨(R u55 Z2807 55),(R Z7298 u75 75),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3735⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4117,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1368,Z5685,Z1368,Z1368⟩,⟨Z2205,Z6602,Z2205,Z2205⟩,⟨Z3092,Z7435,Z3092,Z3092⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4605,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),Z5849,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2346,Z6962,Z2346,Z2346⟩,⟨Z3320,Z7546,Z3320,Z3320⟩⟩,⟨⟨Z967,Z5053,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6140 u7 7),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7096 u7 7),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3560,Z7732,Z3560,Z3560⟩⟩,⟨⟨Z1191,Z5308,Z1191,Z1191⟩,⟨(R u55 Z1980 55),Z6348,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u113 Z2930 113),(R Z7318 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3847,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u96 Z1244 96),Z5404,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z6414,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2987,(R Z7363 u75 75),Z2987,Z2987⟩⟩,⟨⟨(R u68 Z380 68),Z4249,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R Z1410 u75 75),Z5740,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u48 Z2255 48),Z6670,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3152 u117 117),Z7468,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z737,Z4689,Z737,Z737⟩,⟨Z1572,(R Z5934 u118 118),Z1572,Z1572⟩,⟨(R u48 Z2402 48),Z7008,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3397,(R Z7600 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z1017,Z5141,Z1017,Z1017⟩,⟨Z1811,(R Z6238 u75 75),Z1811,Z1811⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7140 u7 7) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3635,(R Z7798 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3866,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5531,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6497,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7383 u75 75) u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z519,Z4401,Z519,Z519⟩,⟨(R u96 Z1446 96),Z5776,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2306,(R Z6892 u7 7),Z2306,Z2306⟩,⟨(R Z3205 u118 118),Z7492,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4757,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1604 96),Z6076,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),(R (R Z7060 u7 7) u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3455,Z7620,Z3455,Z3455⟩⟩,⟨⟨(R u85 Z1070 85),Z5211,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1875,(R Z6282 u75 75),Z1875,Z1875⟩,⟨Z2680,(R Z7160 u7 7),Z2680,Z2680⟩,Z3670⟩⟩,⟨⟨⟨Z267,Z3894,Z267,Z267⟩,⟨Z1342,Z5648,Z1342,Z1342⟩,⟨(R u74 Z2166 74),Z6571,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3050,Z7408,Z3050,Z3050⟩⟩,⟨⟨Z622,Z4501,Z622,Z622⟩,⟨(R u85 Z1500 85),Z5824,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2334,(R Z6929 u75 75),Z2334,Z2334⟩,⟨Z3264,Z7531,Z3264,Z3264⟩⟩,⟨⟨Z924,Z4903,Z924,Z924⟩,⟨(R u96 Z1649 96),(R Z6117 u7 7),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),(R Z7080 u7 7),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3512,Z7709,Z3512,Z3512⟩⟩,⟨⟨(R u85 Z1129 85),Z5264,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u34 Z1937 34),Z6319,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R Z7302 u75 75) u118 118),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z3759⟩⟩,⟨⟨⟨Z334,Z4153,Z334,Z334⟩,⟨Z1376,Z5693,Z1376,Z1376⟩,⟨Z2214,(R Z6612 u118 118),Z2214,Z2214⟩,⟨Z3101,(R Z7439 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z671,Z4620,Z671,Z671⟩,⟨(R u32 Z1530 32),Z5856,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2351 48),(R Z6966 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3324,(R Z7552 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z979,Z5062,Z979,Z979⟩,⟨(R u34 Z1730 34),(R Z6144 u7 7),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u113 Z2557 113),(R Z7101 u7 7),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,Z7773,Z3572,Z3572⟩⟩,⟨⟨(R u32 Z1206 32),Z5359,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2004,Z6352,Z2004,Z2004⟩,⟨(R u113 Z2937 113),(R Z7324 u75 75),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1255,Z5413,Z1255,Z1255⟩,⟨(R u112 Z2058 112),Z6422,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2992,(R Z7368 u75 75),Z2992,Z2992⟩⟩,⟨⟨(R u68 Z392 68),Z4317,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1414 32),Z5744,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2269 112),(R Z6684 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3157 u117 117),Z7473,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z749 u7 7),Z4701,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u32 Z1576 32),(R Z6038 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2407 48),Z7014,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3428,Z7605,Z3428,Z3428⟩⟩,⟨⟨Z1022,Z5145,Z1022,Z1022⟩,⟨Z1817,(R Z6250 u75 75),Z1817,Z1817⟩,⟨Z2668,(R Z7145 u7 7),Z2668,Z2668⟩,⟨Z3642,(R Z7810 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z3870,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨Z1322,Z5560,Z1322,Z1322⟩,⟨Z2110,Z6502,Z2110,Z2110⟩,⟨Z3026,(R (R Z7390 u75 75) u118 118),Z3026,Z3026⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4433,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5784,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,(R (R Z6896 u7 7) u118 118),Z2312,Z2312⟩,⟨(R Z3210 u118 118),(R Z7496 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4779,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1608 96),(R Z6084 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2466 48),(R (R Z7065 u7 7) u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3488,Z7630,Z3488,Z3488⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5236,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6290 u75 75),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2754,(R (R Z7165 u7 7) u118 118),Z2754,Z2754⟩,Z3701⟩⟩,⟨⟨⟨Z288,Z3989,Z288,Z288⟩,⟨(R u74 Z1349 74),Z5668,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2183 u98 98),Z6580,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3055,Z7414,Z3055,Z3055⟩⟩,⟨⟨Z633,Z4536,Z633,Z633⟩,⟨Z1504,Z5828,Z1504,Z1504⟩,⟨Z2338,Z6937,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7536,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4916,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1653 96),(R Z6125 u7 7),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2485 112),(R Z7086 u7 7),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3538,(R Z7713 u118 118),Z3538,Z3538⟩⟩,⟨⟨Z1148,Z5272,Z1148,Z1148⟩,⟨Z1959,Z6326,Z1959,Z1959⟩,⟨Z2866,(R Z7307 u75 75),Z2866,Z2866⟩,Z3763⟩⟩,⟨⟨⟨Z345,Z4173,Z345,Z345⟩,⟨Z1382,Z5704,Z1382,Z1382⟩,⟨Z2229,Z6628,Z2229,Z2229⟩,⟨Z3108,Z7454,Z3108,Z3108⟩⟩,⟨⟨Z695,Z4632,Z695,Z695⟩,⟨(R u32 Z1534 32),Z5861,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),Z6983,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3328,Z7566,Z3328,Z3328⟩⟩,⟨⟨(R Z985 u81 81),Z5068,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u50 50),(R (R Z6151 u7 7) u118 118),(R (R u34 (R Z1737 u33 33) 34) u50 50),(R (R u34 (R Z1737 u33 33) 34) u50 50)⟩,⟨(R u113 Z2605 113),(R Z7106 u7 7),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,Z7780,Z3591,Z3591⟩⟩,⟨⟨(R u32 Z1215 32),Z5365,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,Z6372,Z2018,Z2018⟩,⟨Z2959,(R Z7329 u75 75),Z2959,Z2959⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),Z3858,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5459,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2067 112),(R Z6430 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2996,(R (R Z7372 u75 75) u118 118),Z2996,Z2996⟩⟩,⟨⟨(R u74 Z501 74),Z4349,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1425 32),Z5752,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),Z6708,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3167,Z7478,Z3167,Z3167⟩⟩,⟨⟨(R Z773 u75 75),Z4713,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1580 32),Z6048,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),Z7019,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3436,Z7610,Z3436,Z3436⟩⟩,⟨⟨(R u68 Z1027 68),Z5183,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u34 Z1821 34),(R Z6262 u75 75),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2672,(R Z7150 u7 7),Z2672,Z2672⟩,⟨Z3649,(R Z7824 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3875,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1330 u10 10),Z5581,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2135 u73 73),Z6510,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3035,(R Z7397 u75 75),Z3035,Z3035⟩⟩,⟨⟨(R Z588 u10 10),Z4465,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1472,Z5801,Z1472,Z1472⟩,⟨Z2319,(R Z6917 u75 75),Z2319,Z2319⟩,⟨(R u55 Z3228 55),Z7513,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z894,Z4840,Z894,Z894⟩,⟨(R u32 Z1633 32),Z6098,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2473 112),(R Z7069 u7 7),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3496,Z7699,Z3496,Z3496⟩⟩,⟨⟨Z1111,Z5253,Z1111,Z1111⟩,⟨(R Z1919 u69 69),Z6298,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7172 u7 7),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4033,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u74 Z1353 74),Z5679,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2198,Z6594,Z2198,Z2198⟩,⟨Z3080,(R Z7418 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R Z644 u9 9),Z4572,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u85 Z1510 85),Z5834,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2342,Z6950,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7540,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z958 u51 51),Z5001,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1657 96),(R Z6136 u7 7),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2508 113),(R (R Z7090 u7 7) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3553,(R Z7718 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u85 Z1177 85),Z5303,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1974 u118 118),Z6338,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2921 113),(R Z7313 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3769⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4209,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1395,Z5713,Z1395,Z1395⟩,⟨(R Z2239 u75 75),Z6644,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7459,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4653,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1548 96),Z5865,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),(R Z6987 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,Z7582,Z3337,Z3337⟩⟩,⟨⟨Z990,Z5072,Z990,Z990⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6162 u7 7),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2626 u119 119),(R Z7122 u7 7),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3615,Z7785,Z3615,Z3615⟩⟩,⟨⟨(R u32 Z1221 32),Z5374,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2028 u119 119),Z6390,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7345 u75 75),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35055 ok35055)
