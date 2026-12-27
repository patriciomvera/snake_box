import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31903 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3522871) (lf 548875) (lf 548875)) (node (lf 1342130966965370924) (lf 6346391613663047041048) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 59928820162629) (lf 9530515470) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503521126143666798638) (lf 9529622542) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 43433863667727) (lf 3309929) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136852) (lf 8043735265026314502172) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135158341) (lf 1157560355305472038) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805995245751) (lf 15972810772) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31337759301653) (lf 963877532842246168) (lf 31337759301653) (lf 31337759301653)) (node (lf 137451705696443) (lf 9297942734051098345516) (lf 137451705696443) (lf 137451705696443)) (node (lf 1794139) (lf 141304022384722) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975708) (lf 11140481062) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 105014032031887) (lf 954873077803057219) (lf 105014032031887) (lf 105014032031887)) (node (lf 1450145) (lf 8855419050058031251528) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 74774039117832) (lf 1827037) (lf 1827037)) (node (lf 3211535) (lf 13288439878) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110511187435657) (lf 3227975) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228243495) (lf 9371864807339775852568) (lf 4228243495) (lf 4228243495)) (node (lf 52232104501263) (lf 17247387668) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856946281) (lf 108861181181966) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 3309941) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 7600842271570151194654) (lf 135802102669479) (lf 135802102669479)) (node (lf 134155184308437) (lf 13154394180) (lf 134155184308437) (lf 134155184308437)) (node (lf 113643749955258445950812216) (lf 1126030756914511892) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 32437673615371) (lf 837756396606275614) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107373) (lf 9371783754641110941742) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 1126034058066739316) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889967) (lf 135251071254566) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1319069) (lf 981901280086278228) (lf 1319069) (lf 1319069)) (node (lf 117111747322053) (lf 9372081014206750490710) (lf 117111747322053) (lf 117111747322053)) (node (lf 23757406274) (lf 1098955282677137420) (lf 23757406274) (lf 23757406274)) (node (lf 3293463) (lf 9224444002425929318470) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10403029131) (lf 3277139) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176731410574) (lf 9150296715071022415900) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092566125265038) (lf 10066599958) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846348531) (lf 1125977980356362254) (lf 16846348531) (lf 16846348531))) (node (node (lf 10335994003) (lf 3277179) (lf 10335994003) (lf 10335994003)) (node (lf 3825639449) (lf 8855274911780210950174) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 141300532609094) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979451) (lf 10067001366) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8043618172539944263818) (lf 918828887084392492) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341871) (lf 9372026952319524274228) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 1044909887320129544) (lf 16980353229) (lf 16980353229)) (node (lf 2105599) (lf 15570108466) (lf 2105599) (lf 2105599))) (node (node (lf 100067236446375) (lf 5756068777307456864272) (lf 100067236446375) (lf 100067236446375)) (node (lf 1646665) (lf 1157502079175065608) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 76971317280780) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490079) (lf 16509747308) (lf 3490079) (lf 3490079)))) (node (node (node (lf 95118293082253) (lf 3408225) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 9371765730346996776988) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 17248239642) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863572) (lf 409620) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1252047979033116695) (lf 900827137522073616) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124083) (lf 9372080983420424912926) (lf 4094124083) (lf 4094124083)) (node (lf 5973401625) (lf 2105452) (lf 5973401625) (lf 5973401625)) (node (lf 9298289549712696230074) (lf 7305793443383040573466) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1302559) (lf 1144009971319988270) (lf 1302559) (lf 1302559)) (node (lf 1056831) (lf 8043708259921224646714) (lf 1056831) (lf 1056831)) (node (lf 14967070879) (lf 9076680864566774104072) (lf 14967070879) (lf 14967070879)) (node (lf 3416479) (lf 9224263857341322543172) (lf 3416479) (lf 3416479))) (node (node (lf 128105521160359) (lf 7379481334988652527632) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125765) (lf 1157559253780561928) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930667) (lf 135249326424076) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309867) (lf 9224444021117626990696) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 7822131139562495524888) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1157552657113350158) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735727) (lf 84671925010446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113809185431691) (lf 3211631) (lf 113809185431691) (lf 113809185431691)) (node (lf 1499191) (lf 9298140883638609985564) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 1318962) (lf 48933972254741) (lf 48933972254741)) (node (lf 1117028513516011702) (lf 127550328815636) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 101715094462601) (lf 1134990677303123992) (lf 101715094462601) (lf 101715094462601)) (node (lf 137451705688218) (lf 7600977387255553949740) (lf 137451705688218) (lf 137451705688218)) (node (lf 52232909905947) (lf 1157559260223012968) (lf 52232909905947) (lf 52232909905947)) (node (lf 2089087) (lf 108862791794726) (lf 2089087) (lf 2089087))) (node (node (lf 122606218043535) (lf 1144024269602144328) (lf 122606218043535) (lf 122606218043535)) (node (lf 1597507) (lf 9150566957436944203852) (lf 1597507) (lf 1597507)) (node (lf 1826977) (lf 1044909887589253128) (lf 1826977) (lf 1826977)) (node (lf 3440913) (lf 137452242026566) (lf 3440913) (lf 3440913)))) (node (node (node (lf 109961364504713) (lf 3424585) (lf 109961364504713) (lf 109961364504713)) (node (lf 61026049777679) (lf 6346391615862070296604) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 1318932) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991998988336) (lf 9224263827654508593166) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072140) (lf 3277175) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802505322647) (lf 6862999530218191224862) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 141300398391364) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 91269531746326) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10404224882845128286218) (lf 981871586225709086) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091061) (lf 9150512897748741242926) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 630578717978099720) (lf 8389369941) (lf 8389369941)) (node (lf 140204578824383) (lf 1107976775717765158) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12081004712) (lf 1135023662652096579) (lf 12081004712) (lf 12081004712)) (node (lf 116561924366530) (lf 9298276025712291807322) (lf 116561924366530) (lf 116561924366530)) (node (lf 16242262210) (lf 7231799293808627335180) (lf 16242262210) (lf 16242262210)) (node (lf 3473689) (lf 884818) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42333143965709) (lf 3424597) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719401) (lf 8043537106642709839900) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 1044923634303172630) (lf 5436465225) (lf 5436465225)) (node (lf 66528305913909) (lf 882787994900283412) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801187861) (lf 3473789) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639513) (lf 7600959365160463040542) (lf 8120639513) (lf 8120639513)) (node (lf 122609976533143) (lf 1107994370789785670) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827243499579) (lf 134150485868566) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 15944730714125) (lf 1135001672419401772) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 9371846809433940754486) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 82472499068936) (lf 6376087631) (lf 6376087631)) (node (lf 3162371) (lf 16509747250) (lf 3162371) (lf 3162371))) (node (node (lf 1384489) (lf 5829873768000938803216) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 891801246032773128) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033337000) (lf 7305793435686459179020) (lf 131957033337000) (lf 131957033337000)) (node (lf 3227943) (lf 137454926381166) (lf 3227943) (lf 3227943)))) (node (node (node (lf 774704907479523466) (lf 3514795) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16174686353) (lf 7822257242551085383708) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 1098966830100152346) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982617780) (lf 13153894420) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782161559) (lf 963877532305375248) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341811) (lf 9371783751342576058408) (lf 4228341811) (lf 4228341811)) (node (lf 5973286937) (lf 17248977012) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084797) (lf 10335436826) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 34636696870927) (lf 1135006070465912884) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564861) (lf 9150566947541339553850) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 8781541966586139164680) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 130855037943876) (lf 3547567) (lf 3547567))) (node (node (lf 12416524425) (lf 8043618164838932889616) (lf 12416524425) (lf 12416524425)) (node (lf 128106595147913) (lf 10805673996) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 1071933684510769164) (lf 68726792233005) (lf 68726792233005)) (lf 3457325)))) (node (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532865974057410572) (lf 7600842268271616311320) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912724033677) (lf 1157555955648282638) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411798191) (lf 9529868302) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 113811198697611) (lf 3408241) (lf 113811198697611) (lf 113811198697611)) (node (lf 34638307680279) (lf 9372080982320913285148) (lf 34638307680279) (lf 34638307680279)) (node (lf 64327135043605) (lf 141302814277682) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393833) (lf 135247849734164) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7969822190145161576584) (lf 837755297094647836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124061) (lf 9372026947921477763116) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287955625000986) (lf 1126027458849489000) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 69827243663423) (lf 9002902911963730853926) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 8191210140627843104910) (lf 1117004865827602499) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1614019) (lf 9372081008709192351820) (lf 1614019) (lf 1614019)) (node (lf 1810593) (lf 639588114242846732) (lf 1810593) (lf 1810593)) (node (lf 3178773) (lf 1107994367903809606) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138699) (lf 3391821) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 6862900449926877265948) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 127554154201108) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507191877809) (lf 130851414065166) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114908697059469) (lf 3424633) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974287310998) (lf 8043600158137004769310) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 52232641470535) (lf 13288128545) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812360920) (lf 10066739222) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102815008792731) (lf 774711499381112872) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 9372026949020989390894) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 639585915219591176) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 13153894450) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1474732) (lf 1117024657037197379) (lf 1474732) (lf 1474732)) (node (lf 1468216364308684866) (lf 9372081028500401651824) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 62129453998121) (lf 693631311784656908) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277083) (lf 16778215506) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9887797112474236461066) (lf 3539287) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3288670225) (lf 9297933718055750565916) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 1071945232067444758) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955171892) (lf 747682203089190932) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 8043708244528061857822) (lf 16711622839) (lf 16711622839)) (node (lf 999917878962077846) (lf 1318994) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140204713140459) (lf 9076843001849941131286) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 51129237069837) (lf 900827139535339566) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325175) (lf 9371900852629469298742) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 693629114908885000) (lf 8523604055) (lf 8523604055)) (node (lf 3227907) (lf 130849266565170) (lf 3227907) (lf 3227907))) (node (node (lf 57727649128457) (lf 8043483056850111528976) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745221) (lf 17248092168) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 108861046964236) (lf 7449976939) (lf 7449976939)) (node (lf 3424553) (lf 127550597431378) (lf 3424553) (lf 3424553)))) (node (node (node (lf 918828892453732493) (lf 3228003) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 168229171806259) (lf 9150422815860589019164) (lf 168229171806259) (lf 168229171806259)) (node (lf 12470404365078758056002) (lf 1157532867514368038) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 66528440148023) (lf 13288128532) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782210711) (lf 1143993478645571600) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624193450011) (lf 9371864816135868874792) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885015) (lf 17249026170) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366077) (lf 134150754304026) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 52228882882575) (lf 1144014369366499382) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105535) (lf 9298239979323086733370) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 9127477256) (lf 778329) (lf 778329)) (node (lf 3227913) (lf 1044942872669470788) (lf 3227913) (lf 3227913))) (node (node (lf 3959808045) (lf 9371864802941729341456) (lf 3959808045) (lf 3959808045)) (node (lf 119310502109321) (lf 1098966829160628236) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429788191944845393964) (lf 9003056020057410568204) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3195187)))) (node (node (node (node (lf 1188989885655154697) (lf 3293509) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1433647) (lf 7896017195049270280216) (lf 1433647) (lf 1433647)) (node (lf 120960239378572) (lf 1125988427059118094) (lf 120960239378572) (lf 120960239378572)) (node (lf 1080995317913600174) (lf 882783597793673230) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 927837190414786698) (lf 3506545) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 65424633159703) (lf 7527046288075924013086) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 141304022384690) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440295481) (lf 1126027458379579412) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 50029859676187) (lf 981891931620196380) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094009373) (lf 8855256906177794457646) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051418) (lf 137449758998636) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 115457138711704186634747966) (lf 127554489745446) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 270365) (lf 981897981551394894) (lf 270365) (lf 270365)) (node (lf 11953868503918762827842) (lf 9372026969911710318676) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 2105553) (lf 639588118403596300) (lf 2105553) (lf 2105553)) (node (lf 3326229) (lf 1071965570348187718) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1812062219) (lf 3539279) (lf 1812062219) (lf 1812062219)) (node (lf 131404458745999) (lf 7822131141761518780444) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978771065200838) (lf 134151224066068) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 9445818464106941382832) (lf 1107963581578231822) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7674638256168252850316) (lf 3539321) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515577) (lf 7600896314765679738910) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 108862456348742) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854496202495295672) (lf 9002893895968383074326) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102814874558603) (lf 954870334661230632) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309039) (lf 7822257255745224917044) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 8559928836122088685576) (lf 14832853149) (lf 14832853149)) (node (lf 1056895) (lf 108857154650162) (lf 1056895) (lf 1056895))) (node (node (lf 161631296618535) (lf 1135043453861691459) (lf 161631296618535) (lf 161631296618535)) (node (lf 963883583378350274) (lf 2105377) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1621357445551554600) (lf 91268860657676) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473693) (lf 135255500439656) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112709673787531) (lf 3490139) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702697) (lf 8043591149838238384156) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 1125988427595989014) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 91264968343572) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832447049751) (lf 3506559) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416524441) (lf 9150566932148176764958) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568553853078) (lf 17248878696) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372081034555501134042) (lf 9002758790178584969242) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 103914386186381) (lf 963877534318641198) (lf 103914386186381) (lf 103914386186381)) (node (lf 9371806279240076607646) (lf 9372080996614564446262) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 74774038855688) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 891820485607211076) (lf 3293443) (lf 3293443))) (node (node (lf 11879653543) (lf 7526983229984559317008) (lf 11879653543) (lf 11879653543)) (node (lf 57730333745161) (lf 1157552656710696968) (lf 57730333745161) (lf 57730333745161)) (node (lf 909419) (lf 127552744914956) (lf 909419) (lf 909419)) (node (lf 3162411) (lf 1099009158747635794) (lf 3162411) (lf 3162411)))) (node (node (node (lf 43432789811215) (lf 3178857) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412501) (lf 7600977378459460927516) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 91270270304294) (lf 1744981) (lf 1744981)) (node (lf 1684415537855774774) (lf 1126008766681628692) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 963870386419859607) (lf 878300893584719896) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8254873627) (lf 9371927866530652176424) (lf 8254873627) (lf 8254873627)) (node (lf 14564368537) (lf 130852689133650) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792886373586534460) (lf 1107970178648211482) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572614550798350) (lf 981886979388497978) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 9372080998813587701818) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 134149546344456) (lf 729169) (lf 729169)) (node (lf 3195149) (lf 9224444001326417690692) (lf 3195149) (lf 3195149))) (node (node (lf 7181131823) (lf 6346382606463792283672) (lf 7181131823) (lf 7181131823)) (node (lf 7969930299079227113608) (lf 747686058359308302) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826572574767) (lf 9224479999337111142412) (lf 69826572574767) (lf 69826572574767)) (lf 3326259))))) (node (node (node (node (node (lf 17314627594) (lf 3350935) (lf 17314627594) (lf 17314627594)) (node (lf 1342130966160048138) (lf 6641539518842936737816) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 44535388872717) (lf 17248141326) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 78072573493262) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961448981879765196810) (lf 3342697) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16443187381) (lf 8043744272225569259548) (lf 16443187381) (lf 16443187381)) (node (lf 46734814781461) (lf 1125991177113255974) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310192311) (lf 16375513108) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84628054252200188107210772) (lf 981891931351760920) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004373065261210) (lf 8855256905078282829868) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978131) (lf 141302814310504) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153060609606975676) (lf 107763280150566) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 122606218076303) (lf 963880284506996808) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105521) (lf 9372026963314640552008) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 1071931485487513608) (lf 1827033) (lf 1827033)) (node (lf 3244303) (lf 130855172161606) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261177481) (lf 3260743) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154436111) (lf 9372026936926361485336) (lf 3154436111) (lf 3154436111)) (node (lf 61028197523471) (lf 141300398063636) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722695761) (lf 891790797048430606) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398537) (lf 3342709) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669463) (lf 8043564129339985739806) (lf 135802102669463) (lf 135802102669463)) (node (lf 134154915848388) (lf 17248583748) (lf 134154915848388) (lf 134154915848388)) (node (lf 113643749955258445145505848) (lf 1126034055449444372) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50029859659787) (lf 878304192522305566) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091067) (lf 7600959373956556062766) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 1126035157578367094) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889951) (lf 137450094542886) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1319065) (lf 1080980466318344259) (lf 1319065) (lf 1319065)) (node (lf 954875284611965122) (lf 9150666044325327929434) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1990891) (lf 1107962482066096140) (lf 1990891) (lf 1990891)) (node (lf 3326231) (lf 9224471024023693590598) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10403045515) (lf 3293523) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 9297870667660967264284) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978770998018190) (lf 10805755926) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 9003083042754686468110) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 9150422816960100646942) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215052822) (lf 1071965573770756166) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732002907) (lf 127553416003606) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 8043618171440365453450) (lf 954870334929666092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523341855) (lf 9372080995515052818484) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 74774038609928) (lf 14832738461) (lf 14832738461)) (node (lf 2105597) (lf 884786) (lf 2105597) (lf 2105597))) (node (node (lf 11678318759) (lf 5829855753602429288464) (lf 11678318759) (lf 11678318759)) (node (lf 44535120453701) (lf 725157614459142152) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835670185) (lf 1044912086343630860) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522847) (lf 16778215532) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112710479126669) (lf 3440993) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686381) (lf 7379535384781250838556) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 88521021472794) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982863540) (lf 5503336468) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 87421443301523) (lf 954842291477438480) (lf 87421443301523) (lf 87421443301523)) (node (lf 33539064487963) (lf 9371765736944066543656) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901717) (lf 15973228654) (lf 8120901717) (lf 8120901717)) (node (lf 9372076526007534436538) (lf 107762474844186) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 17044242358287) (lf 954870335466537012) (lf 17044242358287) (lf 17044242358287)) (node (lf 499761) (lf 8043735281518988918842) (lf 499761) (lf 499761)) (node (lf 14967038159) (lf 108860778528776) (lf 14967038159) (lf 14967038159)) (node (lf 3449251) (lf 13154009156) (lf 3449251) (lf 3449251))) (node (node (lf 128104447402121) (lf 8855220860888101011472) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 1125988426656464904) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 137448349712396) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326251) (lf 9224471042715391262824) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 13020315786) (lf 3473729) (lf 13020315786) (lf 13020315786)) (node (lf 7315267629) (lf 8043492068447412797464) (lf 7315267629) (lf 7315267629)) (node (lf 12249052440094493409292) (lf 88520216379406) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507191861423) (lf 91268994875406) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 96217938927759) (lf 3244399) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772796967) (lf 9371927859933582409756) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045637) (lf 1056818) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144050661371592886) (lf 7248429076) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 828750302635278472) (lf 1143997876692082712) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548349) (lf 9371864818334892130348) (lf 1548349) (lf 1548349)) (node (lf 67626341195803) (lf 1157560359734657128) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243729007) (lf 891803991187963942) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 7010483411371519295630) (lf 963882483530252364) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 565315) (lf 9371927886321861476428) (lf 565315) (lf 565315)) (node (lf 1810649) (lf 9076842994153359736840) (lf 1810649) (lf 1810649)) (node (lf 3457297) (lf 1044943972181098566) (lf 3457297) (lf 3457297)))) (node (node (node (lf 109962438246537) (lf 3457353) (lf 109962438246537) (lf 109962438246537)) (node (lf 91277957943850287122137102) (lf 6420178592157042720796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967751) (lf 2105364) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991730552880) (lf 9530130446) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 3309943) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135801968320663) (lf 7896017198347805163550) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 1157555959272161348) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 747680007018823702) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10404369013426366930954) (lf 981891931754414110) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12684992669) (lf 9298086850338686091310) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 76974940848136) (lf 6241820701) (lf 6241820701)) (node (lf 140204310388927) (lf 1125991174495682598) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12081004712) (lf 981902379597906006) (lf 12081004712) (lf 12081004712)) (node (lf 1630279) (lf 9372063002007264231514) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 82472767504396) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 15972810834) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217707533) (lf 3539285) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 6862963500321660567580) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 1157552657650221078) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 10066509844) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243039678521868309) (lf 3506557) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416639157) (lf 8043681222930297585694) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 1126008769299300422) (lf 135804653068439) (lf 135804653068439)) (node (lf 13946306041455445884986) (lf 135249997512726) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 33537051025429) (lf 819750794189783086) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325179) (lf 9371864823832450269238) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 6125012661583527231496) (lf 8523604059) (lf 8523604059)) (node (lf 3187075) (lf 16778215474) (lf 3187075) (lf 3187075))) (node (node (lf 26940786663433) (lf 6862891436130552741904) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874311) (lf 1157533965012746248) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355079848104) (lf 107761535320076) (lf 136355079848104) (lf 136355079848104)) (node (lf 3260711) (lf 135256305746036) (lf 3260711) (lf 3260711)))) (node (node (node (lf 918820095555379338) (lf 3539297) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 32439284441139) (lf 7896044218846057807900) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027399313) (lf 1157559254988521498) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 107757643005972) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 981863889644314640) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576115739) (lf 8043681228427855724584) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901657) (lf 16510099574) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019293) (lf 127553684439066) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52228882915343) (lf 954870335600754742) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564857) (lf 9298140900131284402234) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 9002902895471056437256) (lf 14966972575) (lf 14966972575)) (node (lf 3383707) (lf 134153572876356) (lf 3383707) (lf 3383707))) (node (node (lf 15637881001) (lf 7600959357463881646096) (lf 15637881001) (lf 15637881001)) (node (lf 128107132035269) (lf 17248124940) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429788193594314408012) (lf 1098955282677645324) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3359023)))) (node (node (node (node (lf 40134926016521) (lf 3178821) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686285) (lf 6715425574329711493144) (lf 11879686285) (lf 11879686285)) (node (lf 121509793800333) (lf 1098966829294845966) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773255855) (lf 78070828908558) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113811198828687) (lf 3441009) (lf 113811198828687) (lf 113811198828687)) (node (lf 30239992635415) (lf 6862945487022662680606) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632900) (lf 17247862834) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528440393817) (lf 137447141425172) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 972878685320454280) (lf 878304192388087836) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107771) (lf 9372062976718496792620) (lf 8389107771) (lf 8389107771)) (node (lf 12765696389844770185242) (lf 1157562558757945448) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 69826975227999) (lf 9076689888258703278118) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8191210140627843072142) (lf 1135019264605519939) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630403) (lf 9150666037728258162766) (lf 1630403) (lf 1630403)) (node (lf 1777873) (lf 5682236762817187397644) (lf 1777873) (lf 1777873)) (node (lf 3195157) (lf 1126008766681727046) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006739467) (lf 3457357) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 7379409283991684235292) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 141302814277652) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731804368) (lf 134149948997646) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 97316510998665) (lf 3449251) (lf 97316510998665) (lf 97316510998665)) (node (lf 1107986675685179542) (lf 9371765731446508404766) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65427317907539) (lf 13288874054) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854497302812360888) (lf 7305793441184017317910) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120407194837147) (lf 783718698635870248) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 9372080992216517935150) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 7231763262812585050120) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099197104318) (lf 107757643006002) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1368103) (lf 1135039055815114819) (lf 1368103) (lf 1368103)) (node (lf 1468220762355195970) (lf 9372081032898448162936) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 66527500509225) (lf 84671790792716) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375389) (lf 15570141288) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9887797121270329483274) (lf 3359067) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7583703081) (lf 6862972507520915324956) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 1098966829831716886) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 10334978068) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238650343447) (lf 3408255) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 8043735266125826129950) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101206) (lf 1056850) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139105067163867) (lf 9076870023447705403414) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 85837127663781805736280084) (lf 918829986596020270) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819226783) (lf 9371909859828724056118) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 91268592222216) (lf 6376054815) (lf 6376054815)) (node (lf 3252619) (lf 137447141638194) (lf 3252619) (lf 3252619))) (node (node (lf 10920724719606218145800) (lf 6346391609265000529936) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 48933166948361) (lf 88519813513224) (lf 48933166948361) (lf 48933166948361)) (node (lf 8255283307) (lf 891789697536802828) (lf 8255283307) (lf 8255283307)) (node (lf 3457321) (lf 1099005860212703314) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1171471) (lf 3260771) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9297996768450533867548) (lf 1482805) (lf 1482805)) (node (lf 1522263958689046594) (lf 1157533967026012198) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1684415537923154006) (lf 108857154650132) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 819742003801809042) (lf 774702703288090648) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3959840795) (lf 8855419032465845207080) (lf 3959840795) (lf 3959840795)) (node (lf 14564384921) (lf 127554154201170) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658419772) (lf 135250265948186) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52231030431767) (lf 1144021519950659638) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548473) (lf 9372026955618059157562) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 127552476479496) (lf 778321) (lf 778321)) (node (lf 3260681) (lf 1098986069003223108) (lf 3260681) (lf 3260681))) (node (node (lf 3154485259) (lf 9372026932528314974224) (lf 3154485259) (lf 3154485259)) (node (lf 128106595131529) (lf 1157559254048997388) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 9224416948942327840780) (lf 1957999) (lf 1957999)) (lf 3227955)))) (node (node (node (node (lf 1188989886728896521) (lf 3342661) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288719399) (lf 7896026202248525037592) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989720716) (lf 1157562552718147598) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1144046262788145326) (lf 8560172033800502018062) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 927837191354318991) (lf 3539313) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 93696104730989123407855638) (lf 8043555122140730982430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 1157533969039278148) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077785) (lf 134148204101652) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 32437539397643) (lf 1080949679992627228) (lf 32437539397643) (lf 32437539397643)) (node (lf 8389107757) (lf 9371765740242601426990) (lf 8389107757) (lf 8389107757)) (node (lf 137453719216282) (lf 141304022384748) (lf 137453719216282) (lf 137453719216282)) (node (lf 115457138711704186634616894) (lf 11140956198) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270361) (lf 1080977167783411779) (lf 270361) (lf 270361)) (node (lf 1459208065542299714) (lf 9372081013107238862932) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1712289) (lf 9224011624975863758860) (lf 1712289) (lf 1712289)) (node (lf 3162391) (lf 1098987168515063878) (lf 3162391) (lf 3162391)))) (node (node (node (lf 122891) (lf 3162451) (lf 122891) (lf 122891)) (node (lf 855780697969049742) (lf 7895918118056491204636) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378695822) (lf 141303619682324) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1153054011328954544) (lf 1125977980356149262) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7674638256168252850312) (lf 3187075) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 7822257243650597011486) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 1044943976006484038) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 9076680872263355498518) (lf 2056315) (lf 2056315))) (node (node (lf 6862900449933387776138) (lf 981877083783847976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228309023) (lf 8043618184630142189620) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 74770146295816) (lf 14832804045) (lf 14832804045)) (node (lf 1056893) (lf 108858899480626) (lf 1056893) (lf 1056893))) (node (node (lf 161631833489447) (lf 1144050653250650179) (lf 161631833489447) (lf 161631833489447)) (node (lf 113263121064130) (lf 141302814277665) (lf 113263121064130) (lf 113263121064130)) (node (lf 1621361843598065704) (lf 882782497342373900) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490077) (lf 137454523727976) (lf 3490077) (lf 3490077)))) (node (node (node (lf 95118293049483) (lf 3539291) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702673) (lf 9371756723147742019612) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 10335035418) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 1098969576328445972) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1252030385236410391) (lf 3539327) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16711622825) (lf 9298140884738121613342) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 884769) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134010) (lf 9076545766473557393434) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 121506572230797) (lf 981891932828155950) (lf 121506572230797) (lf 121506572230797)) (node (lf 516157) (lf 8043681238323460374586) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 107761266884616) (lf 14967070935) (lf 14967070935)) (node (lf 3318163) (lf 8781541999571487998020) (lf 3318163) (lf 3318163))) (node (node (lf 12416524455) (lf 8043492064049366286352) (lf 12416524455) (lf 12416524455)) (node (lf 99135754527527676485877768) (lf 141296371859464) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1007723) (lf 9396125708) (lf 1007723) (lf 1007723)) (node (lf 3195179) (lf 1108019656671526994) (lf 3195179) (lf 3195179)))) (node (node (node (lf 43433863553039) (lf 3211625) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325255864341) (lf 8043699236229295472668) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972369477) (lf 1157552658723962918) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204444672215) (lf 671764) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 963870386419851410) (lf 819738699561877528) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 138001394393243) (lf 9372026945722454507560) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885001) (lf 134151224066130) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245789) (lf 1125984577426128922) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614550765582) (lf 981891933633462330) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 9371864833728054919240) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 135249057988616) (lf 1056857) (lf 1056857)) (node (lf 3244301) (lf 9076897070334237114436) (lf 3244301) (lf 3244301))) (node (node (lf 7181033483) (lf 6862891440528599253016) (lf 7181033483) (lf 7181033483)) (node (lf 8560262142083443769480) (lf 1157516373229092878) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856700463) (lf 693632409685622798) (lf 62129856700463) (lf 62129856700463)) (lf 3391797))))) (node (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 1342130966965354506) (lf 6862900447727854010392) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 59929625468997) (lf 88520216166414) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507192090799) (lf 7231799294908138962958) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961593097067841052682) (lf 3178861) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16443220149) (lf 8855419025868775440412) (lf 16443220149) (lf 16443220149)) (node (lf 64327135158293) (lf 108862456250418) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144050661371822294) (lf 16509747220) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 84628054252200188107210760) (lf 1080947480969371672) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004373065261210) (lf 9371765739143089799212) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978075) (lf 1071984265468428392) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153060609606779068) (lf 882796791933206566) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 122608365592731) (lf 1080973874818842696) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105505) (lf 9372081006510169096264) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 1098953083654389768) (lf 1827025) (lf 1827025)) (node (lf 3375377) (lf 134153707094086) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261243017) (lf 3293511) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449468967) (lf 9372080980121890029592) (lf 7449468967) (lf 7449468967)) (node (lf 12322920488879407095878) (lf 108862456250388) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 62129722695729) (lf 8781541969884674048014) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 82208726765350394861289480) (lf 3211639) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 105015642742935) (lf 8855220868584682405918) (lf 105015642742935) (lf 105015642742935)) (node (lf 134155184283844) (lf 107762944720964) (lf 134155184283844) (lf 134155184283844)) (node (lf 113643749955257345633878072) (lf 84672461881366) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50031738740763) (lf 900827138461597726) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 8855355985369596788782) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 1157562559697469558) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889919) (lf 1071947978161930278) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1319057) (lf 1080980471888609364) (lf 1319057) (lf 1319057)) (node (lf 112163609419970) (lf 9298239996915272777818) (lf 112163609419970) (lf 112163609419970)) (node (lf 1925315) (lf 1125976880844013580) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 9224480031222948347974) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155085) (lf 3342675) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 9371657643955939688476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 10067386390) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 9076870019049658892302) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 9297996769550045495326) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 1157555959406379078) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732002875) (lf 10067214358) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 8043618172539877081226) (lf 1080958476085649452) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325111) (lf 8043618185729653817398) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 6124994647185017716744) (lf 1826911) (lf 1826911)) (node (lf 2105593) (lf 15972810802) (lf 2105593) (lf 2105593))) (node (node (lf 12215189671) (lf 6346364587667236257808) (lf 12215189671) (lf 12215189671)) (node (lf 48933166964805) (lf 141296371138568) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355549880520) (lf 1107962482066341900) (lf 136355549880520) (lf 136355549880520)) (node (lf 3162407) (lf 134156391448686) (lf 3162407) (lf 3162407)))) (node (node (node (lf 112711552868493) (lf 3473761) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653521) (lf 7527109337371195686940) (lf 11879653521) (lf 11879653521)) (node (lf 16174948557) (lf 1157552657918656538) (lf 16174948557) (lf 16174948557)) (node (lf 1117027414004367540) (lf 134148203626516) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 100615582834835) (lf 954870333050617872) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124059) (lf 8043618178033072422952) (lf 4094124059) (lf 4094124059)) (node (lf 5973385241) (lf 17248927854) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 108861986488346) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870935) (lf 963877534721294388) (lf 34636696870935) (lf 34636696870935)) (node (lf 466993) (lf 8043744288718243676218) (lf 466993) (lf 466993)) (node (lf 17114587351) (lf 891787498513547272) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 127556503011396) (lf 3482023) (lf 3482023))) (node (node (lf 11879653513) (lf 7822230214356251344912) (lf 11879653513) (lf 11879653513)) (node (lf 110514274869385) (lf 725157614727577612) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930605) (lf 1044912086343893004) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375405) (lf 1108016358136594540) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (node (lf 7315365933) (lf 8855148807692109463576) (lf 7315365933) (lf 7315365933)) (node (lf 12249124504285802504204) (lf 141296774512654) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 140203773485263) (lf 747675608972312590) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424767508531) (lf 9372026939125384740892) (lf 65424767508531) (lf 65424767508531)) (node (lf 51132995510293) (lf 2105394) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144050111280234678) (lf 130849266352148) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 972865490711134344) (lf 711654507528044572) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124085) (lf 8855419034664868462636) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 1126027458379579425) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243728991) (lf 891803992932794406) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 8191075032088930599054) (lf 981896882039767116) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 581699) (lf 9372026965513663807564) (lf 581699) (lf 581699)) (node (lf 1810641) (lf 1107960283043561480) (lf 1810641) (lf 1810641)) (node (lf 3490065) (lf 1071965570347974726) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109962438312073) (lf 3490121) (lf 109962438312073) (lf 109962438312073)) (node (lf 97318524477583) (lf 6641539521041959993372) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 10805198868) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279994892218925104) (lf 127552879132686) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849055752) (lf 3375481) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 855785096552431766) (lf 8043591150937750011934) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426915254355) (lf 1157559257807093828) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775456473) (lf 9002758787979561713686) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404369013426501148682) (lf 1080950779504255006) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091053) (lf 9371873826633658515502) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 630578720125583368) (lf 8389369933) (lf 8389369933)) (node (lf 140204310257855) (lf 8781695105466144456742) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1409192) (lf 1080983764853276739) (lf 1409192) (lf 1409192)) (node (lf 47834058006599) (lf 9372081016405773746266) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 675616915422625804) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522841) (lf 16375513170) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42334217805837) (lf 3359063) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 7600833263271384809500) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 88520753250326) (lf 5436465169) (lf 5436465169)) (node (lf 1675407239156768852) (lf 82468875190292) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1243039680132481045) (lf 3539325) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416639145) (lf 8043699237328807100446) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 1157562556476244038) (lf 135804116066455) (lf 135804116066455)) (node (lf 13946297033705294348346) (lf 137449020801046) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 51129237069845) (lf 878301994572759086) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819292335) (lf 9371873831031705026614) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 7305604282303086018568) (lf 6376087583) (lf 6376087583)) (node (lf 3195139) (lf 127550328815666) (lf 3195139) (lf 3195139))) (node (node (lf 31338833174537) (lf 7600761199080276983824) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 10805641224) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621220008) (lf 8781532961585907662860) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3309863) (lf 137455329034356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 918828891648401546) (lf 3162467) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 168228903354419) (lf 8043618171436002656284) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948497) (lf 1107974029354909722) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 1098986069003108372) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118208171532435) (lf 981891930814890000) (lf 118208171532435) (lf 118208171532435)) (node (lf 67624193450035) (lf 8855337967672552390696) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384981) (lf 17248993398) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019261) (lf 10335649818) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 52231030431771) (lf 963877534855512118) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564849) (lf 9371927876426256826426) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 9076689871766028861448) (lf 17114587295) (lf 17114587295)) (node (lf 3178761) (lf 135253084520516) (lf 3178761) (lf 3178761))) (node (node (lf 15637749897) (lf 7600977371862391160848) (lf 15637749897) (lf 15637749897)) (node (lf 114912455598217) (lf 1157552656979132428) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788193594314407980) (lf 1107962482066604044) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506479)))) (node (node (node (node (lf 40134926082057) (lf 3195205) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992653) (lf 6862999526919656341528) (lf 12684992653) (lf 12684992653)) (node (lf 120960239378628) (lf 1157559254183215118) (lf 120960239378628) (lf 120960239378628)) (node (lf 1144046262788374734) (lf 7305793436785970806798) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 783713206245908618) (lf 3457393) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633258023) (lf 8043537107742221467678) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762089264516544363790356) (lf 141303619682354) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440393785) (lf 127550597431316) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269787) (lf 954870333855924252) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 9372080991117006307372) (lf 4094074909) (lf 4094074909)) (node (lf 137453853442267) (lf 141303619682412) (lf 137453853442267) (lf 137453853442267)) (node (lf 69826975227967) (lf 9224263840848648126502) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1318945) (lf 1144026468625399884) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9372026966613175435342) (lf 1613893) (lf 1613893)) (node (lf 2105561) (lf 7231763265011608305676) (lf 2105561) (lf 2105561)) (node (lf 3277077) (lf 9003056051943247773766) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1812045835) (lf 3359055) (lf 1812045835) (lf 1812045835)) (node (lf 131404458746023) (lf 7526983236581629083676) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532684431) (lf 17247862804) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731804336) (lf 135249460641806) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 114908697043081) (lf 3473785) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651826838) (lf 7379535385880762466334) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641470487) (lf 13288611910) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812229816) (lf 107762206408726) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102814874558611) (lf 918826688061136936) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341791) (lf 7896026217641687826484) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 7305550239107557474312) (lf 14832853197) (lf 14832853197)) (node (lf 9445881518900173848766) (lf 107759387836466) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 30239724216359) (lf 1144046255204073539) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468220762757849154) (lf 88520216551438) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1621361844068098120) (lf 693631313932140556) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391773) (lf 130857453863016) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9887797121271134789642) (lf 3391835) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7583703057) (lf 8043564128240474112028) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 1157559254720086038) (lf 7583965257) (lf 7583965257)) (node (lf 139104664576181) (lf 882796790993436692) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836387863) (lf 3441023) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 8043744273325080887326) (lf 12416622745) (lf 12416622745)) (node (lf 1108004270018969750) (lf 2105426) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139105067032763) (lf 7231871359099246788634) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736280076) (lf 927848737299611694) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 9372026953419035902006) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 9127215112) (lf 8523604047) (lf 8523604047)) (node (lf 3260675) (lf 1108019656671526962) (lf 3260675) (lf 3260675))) (node (node (lf 89464347826477860678582280) (lf 6862900443329807499280) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259970569) (lf 141296371646472) (lf 57729259970569) (lf 57729259970569)) (node (lf 893035) (lf 9076689873965052117004) (lf 893035) (lf 893035)) (node (lf 3506473) (lf 1108013059601662034) (lf 3506473) (lf 3506473)))) (node (node (node (lf 25839664226315) (lf 3309923) (lf 25839664226315) (lf 25839664226315)) (node (lf 31339638579221) (lf 9371783744745506291740) (lf 31339638579221) (lf 31339638579221)) (node (lf 1522266157712302146) (lf 11141390374) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1684415537923153974) (lf 108858899480596) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 963857191877664914) (lf 783709902542848024) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8254873651) (lf 9150566937645734903848) (lf 8254873651) (lf 8254873651)) (node (lf 14564368585) (lf 141302814277714) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 137449289236506) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664234464075638292494) (lf 900827140340645946) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548465) (lf 9298276008120105762874) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 9127690248) (lf 761945) (lf 761945)) (node (lf 3293449) (lf 1107993268392181828) (lf 3293449) (lf 3293449))) (node (node (lf 3959791627) (lf 9372080975723843518480) (lf 3959791627) (lf 3959791627)) (node (lf 128107132035209) (lf 88520215658510) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574827) (lf 1125976880844734476) (lf 69826572574827) (lf 69826572574827)) (lf 3277107)))) (node (node (node (node (lf 1188989886728962057) (lf 3162439) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288719375) (lf 9371765728147973521432) (lf 3288719375) (lf 3288719375)) (node (lf 1695823) (lf 141297310679060) (lf 1695823) (lf 1695823)) (node (lf 1144045712696787118) (lf 882783599538503694) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 927837191354310794) (lf 3178869) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 93696104730989123407757334) (lf 6862972508620426952734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269854716100) (lf 13153894433) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528306077753) (lf 135247849947156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 50029725442059) (lf 878297595452440606) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107741) (lf 8043618181331607306286) (lf 8389107741) (lf 8389107741)) (node (lf 137453853434010) (lf 1157559260625666158) (lf 137453853434010) (lf 137453853434010)) (node (lf 115457138711704186097745982) (lf 130853024677926) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270353) (lf 1135020364117164099) (lf 270353) (lf 270353)) (node (lf 1459212463588810818) (lf 8855419057754612645974) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 9445732885817342951584) (lf 9395404812) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211543) (lf 1126008766681940038) (lf 3211543) (lf 3211543)))) (node (node (node (lf 221195) (lf 3195219) (lf 221195) (lf 221195)) (node (lf 1071961176731410598) (lf 8043492070646436053020) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1071971074416623758) (lf 135250735710228) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577896691) (lf 9076842997451894620174) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 7896044219945569435678) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907479) (lf 1157552660871446598) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979499) (lf 108861718052886) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8043492070650799079562) (lf 1080956277062393896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341879) (lf 9371864822732938641460) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 9126969352) (lf 16980353237) (lf 16980353237)) (node (lf 1056889) (lf 1126008766681628722) (lf 1056889) (lf 1056889))) (node (node (lf 161631833538599) (lf 1144052852273938499) (lf 161631833538599) (lf 161631833538599)) (node (lf 117661167575234) (lf 17247862817) (lf 117661167575234) (lf 117661167575234)) (node (lf 136905372803273) (lf 891789696731332620) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359007) (lf 15972810860) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112710479093899) (lf 3318163) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686383) (lf 6863008536317934354460) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 10805788698) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 107756703334420) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047977422454807) (lf 684626312694005776) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622809) (lf 9371927861033094037534) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 1319020) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501002938) (lf 10335174682) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 990895282853224602) (lf 1080959575597277230) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516153) (lf 8043699252721969889338) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 882780301003620360) (lf 14967070927) (lf 14967070927)) (node (lf 3326211) (lf 9002902928456405270596) (lf 3326211) (lf 3326211))) (node (node (lf 11342766217) (lf 7600833256674315042832) (lf 11342766217) (lf 11342766217)) (node (lf 99135754527527676485861384) (lf 1071945231127920648) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846282987) (lf 130851279847436) (lf 16846282987) (lf 16846282987)) (node (lf 3244331) (lf 1126034055449444434) (lf 3244331) (lf 3244331)))) (node (node (node (lf 25840603750411) (lf 3228009) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325524299797) (lf 9371864809538799108124) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995625029) (lf 141298385125414) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672183) (lf 15570108436) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1253401) (lf 954846689523949592) (lf 1253401) (lf 1253401)) (node (lf 138001528610971) (lf 9372080988917983051816) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564270233) (lf 135250735710290) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245757) (lf 9076870025646728658970) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 87421577519247) (lf 1080966172667043898) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515681) (lf 8855365006862502707272) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 137448081276936) (lf 729121) (lf 729121)) (node (lf 3326221) (lf 13288226886) (lf 3326221) (lf 3326221))) (node (node (lf 7181131787) (lf 7526974227183351070744) (lf 7181131787) (lf 7181131787)) (node (lf 8560262142083443753096) (lf 9529729038) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438094895) (lf 78068681179150) (lf 69826438094895) (lf 69826438094895)) (lf 3424565))))) (node (node (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 1342130966965370890) (lf 7526983234382605828120) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 51132458639373) (lf 1044923633766301710) (lf 51132458639373) (lf 51132458639373)) (node (lf 140203907735759) (lf 82472901722126) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9961593105863934074890) (lf 3244397) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134153036562613) (lf 9150566931048665137180) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327403610181) (lf 409633) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144050661371822262) (lf 16778215444) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 84628054252200188107194376) (lf 1116976278525206552) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 137451571470490) (lf 8043618180232095678508) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626341195859) (lf 1157555961688080488) (lf 67626341195859) (lf 67626341195859)) (node (lf 1153060609204125884) (lf 9002893904764476096550) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 105014031999119) (lf 1135017065582231619) (lf 105014031999119) (lf 105014031999119)) (node (lf 9445588753034933305504) (lf 8855419052257054507084) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 1107960283043348488) (lf 2105567) (lf 2105567)) (node (lf 3408145) (lf 135253218738246) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92369178460297) (lf 3342663) (lf 92369178460297) (lf 92369178460297)) (node (lf 7449468943) (lf 6198817663272125448220) (lf 7449468943) (lf 7449468943)) (node (lf 12322920488879407095822) (lf 141300532297748) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 111225898279995991999184944) (lf 9076689875064563744782) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 82209907356971112272592904) (lf 3252619) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802505322663) (lf 6715425577628246376478) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269854716100) (lf 1157552660737228868) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775554793) (lf 7305658333195195957270) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50031738707979) (lf 963877533244899358) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058205) (lf 8855364992568851546158) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 630578715964833800) (lf 6241869853) (lf 6241869853)) (node (lf 140204578824415) (lf 1098969576328806438) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12148121769) (lf 1117009268907638868) (lf 12148121769) (lf 12148121769)) (node (lf 116561655931074) (lf 9372026973210245202010) (lf 116561655931074) (lf 116561655931074)) (node (lf 1990851) (lf 5682272791614206427148) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 15570108498) (lf 3424537) (lf 3424537)))) (node (node (node (lf 24740957921293) (lf 3391829) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719405) (lf 6862945485923151052828) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 17248206870) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 9076897040647423164430) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639529) (lf 9371783745845017919518) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068487) (lf 1098987171535028294) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727731871803) (lf 130851950936086) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 1116987273641484332) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 9371783759039157452854) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 7305586267904576503816) (lf 6376087639) (lf 6376087639)) (node (lf 2105585) (lf 16375513138) (lf 2105585) (lf 2105585))) (node (node (lf 12215238823) (lf 7526956208386795044880) (lf 12215238823) (lf 12215238823)) (node (lf 57729259987013) (lf 1157532865501102088) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355549880488) (lf 1125976880844259340) (lf 136355549880488) (lf 136355549880488)) (node (lf 3211559) (lf 135255903092846) (lf 3211559) (lf 3211559)))) (node (node (node (lf 112711552966797) (lf 3490145) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686377) (lf 7600896313666168111132) (lf 16174686377) (lf 16174686377)) (node (lf 14027432081) (lf 1157555956453589018) (lf 14027432081) (lf 14027432081)) (node (lf 1135041812513849524) (lf 135247849472020) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118207768879251) (lf 963849490866397200) (lf 118207768879251) (lf 118207768879251)) (node (lf 67624059232283) (lf 9297996775047603634216) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901705) (lf 16375881844) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 9224263834251578359834) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 52228882915351) (lf 1080962874132160564) (lf 52228882915351) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 8855419042361449857082) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 891787500258377736) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 13154222148) (lf 3514795) (lf 3514795))) (node (node (lf 15637815465) (lf 9371765723749927010320) (lf 15637815465) (lf 15637815465)) (node (lf 128107132035271) (lf 141296639574028) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722466349) (lf 76973062373388) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391789) (lf 1126030756914511980) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 22541666230281) (lf 3522881) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315234829) (lf 7527046284777389129752) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114897932) (lf 1071945231530573838) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485231) (lf 882783596854001678) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 113811198713999) (lf 3342703) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638307680295) (lf 9372062967922403770396) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327672045589) (lf 127554154201138) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 134148203888660) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320454294) (lf 878288799225069596) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124077) (lf 9298140892434703007788) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844770185298) (lf 1126027460996972648) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 69827243728959) (lf 8781541983078813581350) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 8191210140627843104918) (lf 1080976068271767619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 680003) (lf 9372062994310682837068) (lf 680003) (lf 680003)) (node (lf 2105565) (lf 9076870015751124008968) (lf 2105565) (lf 2105565)) (node (lf 3522833) (lf 1098987168514850886) (lf 3522833) (lf 3522833)))) (node (node (node (lf 900812294652559497) (lf 3539273) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 131403519221927) (lf 6715326497336932417564) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967695) (lf 17247649812) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074417) (lf 9530343438) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 79724190736521) (lf 3408249) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287311014) (lf 6863008537417445982238) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106587159) (lf 1157562556342026308) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775456441) (lf 9076545764274534137878) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 87421711769747) (lf 1144001175226966046) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564735) (lf 9298239972726016966702) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 8559919828922833928200) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106334) (lf 1107976775717978150) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1474728) (lf 1135026961187029059) (lf 1474728) (lf 1474728)) (node (lf 12027664488512367419458) (lf 9372063014101892137072) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 66528037642281) (lf 9224047653772882788364) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244315) (lf 16509747282) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9887652997286160605194) (lf 3424599) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583703085) (lf 8043555121041219354652) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 141297311383574) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039931916340) (lf 1098960780235292692) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1243039680132513813) (lf 3359103) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416639129) (lf 9371864810638310735902) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568621101254) (lf 671777) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 13946306040904549089338) (lf 1098960780235784214) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 33537051025421) (lf 837765192699297838) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292319) (lf 7896161326730020814902) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 84671522357256) (lf 6376054863) (lf 6376054863)) (node (lf 3219847) (lf 134148203888690) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241161) (lf 7895909104260166680592) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 9127862280) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 9224254819355742208012) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 137455463252086) (lf 3326247) (lf 3326247)))) (node (node (node (lf 918828892453707914) (lf 3195235) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 168229171789875) (lf 8855274910680699322396) (lf 168229171789875) (lf 168229171789875)) (node (lf 50033618231379) (lf 1157560354500165658) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 1107993268392067092) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782145171) (lf 1080943082922860560) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341787) (lf 9371846801737359360040) (lf 4228341787) (lf 4228341787)) (node (lf 14564384969) (lf 16778535034) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366109) (lf 130852219371546) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 34636696838159) (lf 1080963973643788342) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564833) (lf 9150666026733141884986) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 9224263824355973709832) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 137452107808836) (lf 3211529) (lf 3211529))) (node (node (lf 8560118009301034123400) (lf 7896125277042280857616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906181) (lf 141296640294924) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429734148749316948012) (lf 1125976880844521484) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3162419)))) (node (node (node (node (lf 1188972293469110281) (lf 3260741) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 103365905588364) (lf 7822230218754297856024) (lf 103365905588364) (lf 103365905588364)) (node (lf 990906280989720716) (lf 1107974028549603342) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1144046262788374702) (lf 107761669537806) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 927828394321764490) (lf 3482023) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 65424633258007) (lf 6862963501421172195358) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400518164) (lf 141303753916466) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440295513) (lf 1099005860212703252) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 32437673631771) (lf 981870486714081308) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107765) (lf 7600878309163263246382) (lf 8389107765) (lf 8389107765)) (node (lf 122060556427418) (lf 141303753916524) (lf 122060556427418) (lf 122060556427418)) (node (lf 115457138711704186634747998) (lf 11140743206) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 270367) (lf 963883583041880142) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 9372081009808703979598) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777825) (lf 78074720927756) (lf 1777825) (lf 1777825)) (node (lf 3293461) (lf 9224416980828165046342) (lf 3293461) (lf 3293461)))) (node (node (node (lf 106507) (lf 3408207) (lf 106507) (lf 106507)) (node (lf 131403384938639) (lf 7600770212876601507868) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491791) (lf 141303216979988) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153054011731607728) (lf 137448483930126) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7674566190327676371080) (lf 3506553) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974220062870) (lf 7527109338470707314718) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426781003847) (lf 17248600134) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302006923448) (lf 882787995840184342) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407060603027) (lf 927833887450095656) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341883) (lf 9371765743541136310324) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 78074452492296) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 13288128562) (lf 2105473) (lf 2105473))) (node (node (lf 1324087980348211239) (lf 1144046259834699888) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118211393167559) (lf 10805583892) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361844068098088) (lf 9224065668171392303116) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3440925) (lf 134155988795496) (lf 3440925) (lf 3440925)))) (node (node (node (lf 95117487743115) (lf 3440987) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702701) (lf 6862999529118679597084) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 1157560354231730198) (lf 5436416017) (lf 5436416017)) (node (lf 134706483601589) (lf 11140382740) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832447000599) (lf 3473791) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 8855419026968287068190) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 15570575464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578791611) (lf 91269800181786) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 85837127663781805736230924) (lf 954870335063883822) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325151) (lf 9372062982216054931510) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 74772294025224) (lf 6375989279) (lf 6375989279)) (node (lf 3285391) (lf 108864805060676) (lf 3285391) (lf 3285391))) (node (node (lf 10920940896786848227336) (lf 7379409277394614468624) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 57729796874249) (lf 1044923633363648520) (lf 57729796874249) (lf 57729796874249)) (node (lf 8255299691) (lf 9395912716) (lf 8255299691) (lf 8255299691)) (node (lf 3522857) (lf 135247849947218) (lf 3522857) (lf 3522857)))) (node (node (node (lf 25840603766799) (lf 3342691) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538661834773) (lf 8043681221830785957916) (lf 33538661834773) (lf 33538661834773)) (node (lf 1522266157846519874) (lf 17248337958) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1684412239320891446) (lf 1107994367903711252) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 963870386017198226) (lf 878297595049787416) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 67623924949019) (lf 9298140890235679752232) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 17247862866) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672121417788) (lf 9076843004048964386842) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614550798358) (lf 954870335869190202) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548449) (lf 9372062984415078187066) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 130851011411976) (lf 761937) (lf 761937)) (node (lf 3326217) (lf 1071964470836559940) (lf 3326217) (lf 3326217))) (node (node (lf 3959808011) (lf 5829873772398985314328) (lf 3959808011) (lf 3959808011)) (node (lf 8560262142083443769540) (lf 141296773791758) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826572574799) (lf 9224443970540092112908) (lf 69826572574799) (lf 69826572574799)) (lf 3309875)))) (node (node (node (node (lf 92919001391241) (lf 3211591) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026184060967) (lf 8043618169236979400728) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806791) (lf 91268122460180) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974385) (lf 8781532962685419290638) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3277173) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 7379481342685233922078) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960776315076) (lf 13154656324) (lf 120960776315076) (lf 120960776315076)) (node (lf 113643749955258445950943288) (lf 1108016358136594452) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 50031738724379) (lf 878300893987373086) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 9297996778346138517550) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 1126030759531855982) (lf 1810525) (lf 1810525)) (node (lf 115457138711701987074490430) (lf 134151559610406) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319071) (lf 963886881576763476) (lf 1319071) (lf 1319071)) (node (lf 1459212463857246274) (lf 9372026971011221946454) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 876611) (lf 1044912086343385100) (lf 876611) (lf 876611)) (node (lf 3277079) (lf 9003083073541012045894) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597722763) (lf 3227987) (lf 9597722763) (lf 9597722763)) (node (lf 1071953480082833550) (lf 8855148809891132719132) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1071978771065200782) (lf 141304022384660) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16846332147) (lf 1107963581578444814) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403111059) (lf 3244411) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 8043618172535514284062) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 108862456561734) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979483) (lf 9224263832052555104278) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8043618172539944263826) (lf 1134999473396146216) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4228243487) (lf 8855419039062914973748) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 74772293779464) (lf 14832803997) (lf 14832803997)) (node (lf 1056881) (lf 671794) (lf 1056881) (lf 1056881))) (node (node (lf 100617059377319) (lf 1144052856904466556) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661570228418) (lf 137449759055994) (lf 117661570228418) (lf 117661570228418)) (node (lf 136905372803241) (lf 9395650572) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473695) (lf 16375513196) (lf 3473695) (lf 3473695)))) (node (node (node (lf 112711552835723) (lf 3375457) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686313) (lf 8043600157037493141532) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 10335821850) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 108856349179924) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1252047979033067543) (lf 756683906732064784) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1531963) (lf 9372026940224896368670) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 1056876) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034554964132026) (lf 84669643505690) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990895282853224588) (lf 1116988373153112110) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 516145) (lf 9371864826031473524794) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 9002893888271801679880) (lf 17114587355) (lf 17114587355)) (node (lf 3350935) (lf 9076689904751377694788) (lf 3350935) (lf 3350935))) (node (node (lf 15637749927) (lf 7895981161854204739600) (lf 15637749927) (lf 15637749927)) (node (lf 114912455614661) (lf 1098966828892192776) (lf 114912455614661) (lf 114912455614661)) (node (lf 16779165931) (lf 134149814779916) (lf 16779165931) (lf 16779165931)) (node (lf 3260715) (lf 1099005860212736104) (lf 3260715) (lf 3260715)))) (node (node (node (lf 43432789794827) (lf 3260777) (lf 43432789794827) (lf 43432789794827)) (node (lf 11363716799950966136882) (lf 8043708243428550230044) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51132995624981) (lf 1157559255793827878) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775308983) (lf 884756) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 13745439023113) (lf 954870333587488792) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466222637210) (lf 8855220876281263800364) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711884953) (lf 141303753916498) (lf 16711884953) (lf 16711884953)) (node (lf 139104664395965) (lf 891803990382493734) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 105014032031895) (lf 927851487487967304) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105529) (lf 9371873840927309676616) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 1044909887320637448) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162383) (lf 127556637229126) (lf 3162383) (lf 3162383))) (node (node (lf 1342104577880981514) (lf 8043483061248158040088) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1679437) (lf 10805690382) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541573166) (lf 882783596853755918) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p31903 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d043a28b570b2a0e141bf82c921f6439a878c7410e8a2d5c5a8874316b219143a38b550c4e179458290f117b22f8433490f9834e171a878c7410e8a2d5c5a884e30e862d6432287370d4a22d43b287d311621d8c3c4874716aa189c2f18b4b0bca2c142cc858f21ee43c420d83f31a12075c33481a715c543c6022806513ce067487846278e821d145ab874716aa1d0c5ac873717b6340c1f483f321ee189c4498763116243ec87c8b510c8a138c35250f98e821d145ab8bdb21f6340c1f483f3195233041e0897108f243e426f83b3073a207680c881ca1f70b1c1648ae3004a287287ccbdb1a060fa41f987410e8e2d5487b862711261d8c458874516ae1cdc2ca858f0d4a2d3632184a68c4f1d043a38b550e6e16642c785870c5a189c228844b08b217cc5a58b4d13ce106c0578440a1ef094c12a8ae30046279a87ac7410e8e2d543a18b5907422d2c2f18bdb07e6340a879c25521e3116405650ef84aa116431650ed94c2019c0af504d8e821d145ab874316b216542c786430c8a4132875c8c7118943a687289e7001e439e0898a1ca1cb16641c2838300ca02f240cc85d1031438e0d38b36a1c318a403985f30481437e3a1874116b21d145ab8b510c8a33a286ec7690f59436e5a685571565436683a88aea1af168440988bb10d943562c7838506f2057a869c7410b2a0e141bf8379017e0a1c0878c3b166e030c50e50d1982a1d042cc838507062f8405d80a113cd0c0e1bc83710ea60c0a5c4c7470e8a2e242f18ba2a19f010c0a2484188ee1d560018841111a1d52866cff7107d1d26001801d0e921db645d876c903f1f1c0de47cf8f9e207c1d950cb85262bfa528c7410ad21672525ca4b06260c3c5284a4b94960c6c53950c989be1cf415e83390ce20d9c35190c7a12e20221dfc393077d42d623190b4a18b42540ab50c38b0e10ea860c3710b0e064209cc139026a002a85fc04100d942f60d0815ca17715fc38d908d10bd233e46788d1118542e631f85a8a16f095c10b50b587420fe20a0c4f5094104fe0a08005027d42ce1c8855d215a2b2231dc74708d218ea858c5870b120e1a857c7470c7542b62998535075142ae3208686a153201c1b34ffd8b423ff410150a18c421802564c45d2142167254fcac900f601e454f4ac9959201dc59150a787220e9a847d08f06cd429614b8a1aa14718f434350a187c210ea84fc393001542760208068a137190434250998ed221aa81ac1bf05591e7681a879ca12f1d8c45850958afe1ed44638860a127231c42348678ece219c2bf50918b0610ea847c805211b2344467508b917a1e72844c28106ce1fec4638806a10f13ec35b47af914e1eba842c5c30d711ff60ab82810f6e22cc3fe50838c8216a2085c1a30215062e0cf818aa1031ca430b507f868a0bfa82ad0550f3941f644687de8223068c27e81108f07229c3c144af896a12bc2bf507b8e421a3283cc5dd0b510ee61c983b88e3f1ce438f50778e7614c41b38157100e41d646387b4a0e71cfc3158367112a225c4055071918e2242837c8a7117d2136468884c906b234441a506d8fb2221645d8884a0d71f1c0dc486f90de16823cfc88d0f3d41a62cc83850706019405c482590ba2092833c03100151f8e01d8223040d1d463a887ae8ebf1d7c3f150658eb21f82831c75f0f9d41663e783b5103f1d7c413474f8e9e0e3440f83b4a0630e3c82c4781917a1e0257fd03103791d4e1b887530bba1d0c3a0837915fd41861c687470e8a17142e383c103920ec40dc905f904a21743e6505d8c7e19823abc7f50eae416e3aa8002a0b30ed423b9057903e415645e883c8ea71d0c3a0837906e21d4c57fcaff05fe1b7a829c39f20a3204c3a5904f8e92000a826c4a116a1412e1c7848110e541262ec8ff888eb0e3c23a5047a03220ea80ac035202941161bf8379050d1e4645d8790825700d40a4812aa0870e3c323864504de40e423a484390ba210a439c5a108ea21cc820c88d108140fe1f185c4a07b0bcc81947c78b421f1c45e886ea0770e3c23b82712073210c42e87f6a06f08a40de5035917a1fc2819c295204316848108270a0631f1c3a787f104e140be0638c3aa05b0524067502b84da1fc43a787c7037540a614a8270a04f21cc2d0502584f2408e2d0826f204321cc80fc88d0fe91d464538750960300fc04c47dd8e8e1d0c58087dca03b1f6c3a787c70371406e3a880028ea71d0c3a085a30ea62bfc36e50199176204a805c2f304e13fbe01f80af0131319e1d0841496031d1c3a185e70bd22cba57fc58f0b0e145a4b0c1bd1297402c3e347dd9602178c57f475383660dc41c1823d0b9e168c3a2874105be319c3438c6119ca33b41128fef0fba1d4c43885a10e8a1d044a589610cde257a80bc5cf0eb7168443a87598eb61d64001501582920152809c03f0015404601e8206a01f0ed4806c81f20171d3c3a6c74d0005319e8008c66a01321bc803c8bd103d319e2e78c669ff316847fe82069fef229c3ee4c6785120b7c7fc8c67007a3fdc1034ff985120b7c7fc8c60a00b1d4c801c8710b4140061128ce49fff16847fec7dd1ff7229c4384ff9844a3fbc7fbc1bd1feb1f6c7f9c8bd0f8d3fc601e82250bb2081a7f7c03d044a081a7f6c38d196d341e1128d0688e30e3c2384feb88aa094c2d8862a9fd316642ca83b707ed) (ReplayFast.packedGroup 6 0x2ec01f817514fa01bc298831d034e2cf4161828101862872140c1990ff905d62cc8383070a02ec0398973008a1d043a18b910e8e2e3439b85950b1e0dfc1bc80611616093c2f2831b177a2f6c10887e50fd21dac3b287bd1192044c61a815d0df2288407f81150ade313c0ba817d159d05be4b9858f070a0de404f816f034e01c4036827f808205720b7c7410b2a0e141bf8b3d143a04ce3a28741171e0b0c3a18b91062e1d1c5c68255033a25cc4ca87370b1e0e141bf837906e213ac0b780c314fa057402082810ec21fec462827f02660d9c404876311621a84335813900162d7c05f826b0562017a099c7410e862e4439b8b05159e04c40998b5f17160bb429286f4960b1d044ca833502722d7a140c7450e822e3c161874317220c5c3a38b8d04aa06744ca8737100e0d9c09c800b16be04bc19a8ace82df1d143a08b8f09d60b0c3a18b91062e1d1c5c6845904aa06744b980450e6e161c1c2837105021fec3b087870f4a201c054810306ce01cc068816f03262b3a4b9c38306f2085c3a08745171e1d1c5c689730b5a2dec2d78af1168e27c43a18b910b1e0e141bc8b0b0bca2fbc0238b04968f16641c28383004602f2582c15f14f92b8e3a287470b8d25ce58287410e8a1d1c2c7838506f2057c53e85c70e822b8c59e8b050e862e443a38b8d0b320e141c181a703da2c2c05e897313e12cde3a3874503be171a571cb050e8a1d045c7874317221d1c1bf837104e6191c5718d150cc6324c31e85c71a2e077c59b8c7c95c71d043a18b910e8e2e341c1837915c52cde157829500bd2c161bc83830e821d1c5c687431722340c571c5e5042e2c2a559d0d7073d21b643685a094c31ed446387a494b71d9444a4a1d822628824f3c38306f2002c0d3802b00ae085a4b9c14704121794023807117dd25c63a387450b8e00942e2474b8e8e1d14684862783da1732207cbcb178e0f1c5ec43638d4a0f7445a8897105505ce06380c514b5017e3a3874500be17143a0874716aa1d145ab805f169204d62d68cd880bf1d043a38b550e862d644b9805f1696178c09a8b51075232a467b8483186904d62cc8135001a16543a583fb0b56189c1ca87410e8e2d5402f8b4b08a21d0c5ac85e30a5a1d145ab873702e60114207883110661d843b28891119218b41b1824f04a61be45828ae30c8e438a3a5c627072a1d043a38b550e862d6402f8b4b0bc62ef4228852d026a00343a28b570e6e0e0c1bf837107c6340c2d78ae303de071c0b98045081e2acc41887610f0e2184448857f0e96279c12a90e101511d2e3a08599070a0e0c05d808f0116436a0b9c74100be2d2c09a800d0b320e141c180bd02e6279a313c5950b1e127a02fc135001a1d1c3a285990b2a017c31383a10b8e0ff2313c7410e8e2d5402f8ae3026a00343a18b590b2a0e141bf86270bca43a458246278e861d045ac874516ae2d44322874716aa017c57185af07fe340c3a58d1480bf04d4006874112e616642ca858f070a0dfc1bc805f0c4e16ac1fe83a116a230d40898a1d018a03fc5308c4f108f057c02e815d102702fc005462780be189c68a83ff1a06211c3a5c3c10e8225c43a287430b2a161c334866104e618f468b8cf7192609b43f7874b10260e6c65483e31982133c25b8b52908f16642c78c668c4f1d043a28b570e862d642ca858f0c8619145a883a1094d017e09a800d0e821d1c5aa874316b216642ca858f0bca43f458290e513ce017c20d83fd008a019c2d58a61108e2d445598b4d0c4d2ace09a800d0e821d145ab8595070a0dfc27590e68c4f1d0c3a08b59063a14c43a38b5508b209540ce874516ae1cdc1c28626908f1d0c3a08b59063a14c43a38b5508b209540ce874516ae1cdc1c2864509c6189e35288af11621d843b187b50f12218c0aa80a90afe04540b5807321822aca02fc7410e8e2d543a18b590bca2c1487e8135001a1d145ab87370b2a163c1c2837f06f20e541d08b510c8a138c294805f0b561a944578761108e125c0898a1d018a43b202fc7430e822d641d08b510a521d145ab84e30c8a1d1c5aa8135001a179458290e513ce11640ce89730e6e0e141c1837f06f207bc0d381c7166e19a418b8d090c42347411b8217182a434402f80670016298486980c918d64304862816b156504d63a0874516ae1d1c5aa874316b216642ca86270b5616bc571813517b60ff42f285e3160a2d2c0d383a1166e19a43238be0826b1d043a38b550e8a2d5c31385af15c61d0c5ac90f7004a008c50e89e70336116409a8b4b0a5a178c0b98045015a1e1c3b08831081905ce3a0874716aa1d0c5ac85e317de012482641358e821d1c5aa874516ae189c2d78ae30046279c0128a1d21f643dc2cc858f026a106c1d08173168e2c14023904da1aa29825a3c7410e8e2d543a28b570b5e2b8c3a190df034e19a20b9c7430e822d643a28b5716a219143a38b5517de2fcc2f28669034e2c1209ac7410e8e2d5422c874516ae13ac0cd874316b225cc39b858f070a0de402280ad0f0e1e243c587610ec61d943da88c50f4e202c432810502e62984033805d02ba2c1400581350bca0c6c8268c93168e0bd4379417381a21d0c3a08b590e6e161c1c283710a620c742bf815506ce05cc08a818f1565189e3a0874716aa1d0c5ac85990b1e189c2f18b4b21fa43c487a8414a1fb)) (q (ReplayFast.packedGroup 6 0x9c0d68061151a14c418e8807018a127c5cc480783362cf22e6c0e3005a17323ffc7410e8e039456f80e3144601142c7838506fe0de414381a70c862c443ff805f01a6202440380f3017e05745e38a8c90131d143a090a2900f1d043a28747175e16542c38c5709a625ca3ffc7430e821d1c5d8831b01ca2b7c02c8745175e038c51182c909d6066c4db873706fe0de41b881bf16620cfc123836710121d8c45886a103e219ac5b982b105fe1f9605f87b58082002a3d2c367020a20243b0c8b30f4d03ae2cc83850706023c05d40e582e61d1c3a089b706fe0dc40728761056203ac005476182e61d043a389b700161d043a383710b0e0e1407280590556063c08a866b0e8a2ebc0718a23059213ac0cd80450e862ec439b812f151a15bc298831d0c86055486c86a081cb1d043a380e314461d1407286870c7a15be3a187410e8e2ec43a28baf0b2a163c1bf8379050e12843f240e580be05cc3a08747136e0394005429d951a14c40618b5114c2040a076c80906cd03963a087450e8e2ebc2ca858701ca19c45cf80ed09a505ce1c2803f143903963a0874701c6288c2ca858701ca02fc62b84d3183503962c3838506e203940c7412f8b1e0e141bc812f02b90396068805903661d043a28747175e038c51182c909d61d0c5d887370b1e0e141bc837102e605743218a8d0d4214c418e88ad115e1dac3b087ff118a0a7437a833117b501663a38741136e1d145d780e500b2002c05f856f15be03ac076805f173e1a2c3388c6f1902325c3a983031a4a0bdc5b9456f8e861d043a38bb106f203944db8059001602fc2c7838502ba2a3418e80e3144605cc32180d10e8a2ebc16484eb03361cdc1c1837f06e215bc3b087a5100e22bc08286a50d4200342d5866b03de0abc57d805f03a22d4a2b7c7430e821d1c5d8837901ca26dc02c800b017e163c1c2815d151a0c7429880e3144605cc321819b008a1cdc2c387b5118a055437a8119179501663a38741070a0e0c1b8803f00822fec11d90c116622b7c03b89f300b2015c09987e7171a31f20b9c7430e821d1c5d88745175e16542c7838506fe0de405f8287094205745a08b9902e6191c61d40e58e821d1c0718a2306fe0de4623856f050e1d1c3a085950b0e0dfc1b880e5055a017c06b8b9f1442134a2b7c7470e8a1d0c3a08b410ade0394331456f8e861d043a38bb10e8a2ebc323856e81cb1d1c3a085950b0e0dfc1b8863d056a134c0724c1b81ae2e7a3f2cb990fca2d025fdc7430e821d1c5d8858f0b0e0de41b8803f00822fec3a983050a32306c5b986c7174d313e21a861a971b1d1c3a0838306e201cc5c64bbda18e0d9a5c6c23b04462cc25c5c7470e821664861861a900314b42bf42bd8336041c056827f8f4e22cc3c440e5973e035c02f40e3970609fc06887470e821d0c5d88745175e1cdc0718b8b01ce039405f8adf151a2e7c02f868b09be19c415e833b18de33fc64b8119022e410c5b986a1060622e414e87678ed2200213fcb8301a201143a38741136e0e141bc8371001600fc020827f21822a3456f8b8d178e017c0748b9f0aa62ef43a187410e8e2ec418e853103321cdc1bc837102aa1ecc3dd876b0ece1ef446581770dea0cd45edc6bb060a2dca5e3c7430e821d1c5d8831d0a62066439b858f0b0e0cec5e381550f661eec3b587670f7a232c0bb86f50a9a2f2e35d8519174d2f1e3a0874706f20dc45dec11705fe2dca5c7c8d10ffd2e363a087470e862ec43a28baf06fe0de43218647050e2d025c5c58f070a0de45c180bf02b909fe2c7838506f209fa5c1c38506fe16540874b7b833204642a6909502a92d7e45b8b5790d21eaa2d8c5b116ae0f1c6838c7a96af31cc1128cc48b6332ac1128c70802716c40094b558e8e1d0411b861696a70cec1b34b51863a055a3f4c7470e8211442238b94881f1fa42078c9b079a329a2b7cc9518fe0dfc1b88c55055a15ba176c5af05d92d365a4885e96971e9c45988628ecb1d943c54b4991a21ef259ec10714c2055a585c6790fe2229645e88a4960b07740d74af18e8a1d0c3a0863d0d0a1a1c33184a9051209cc2398acfa07209b24f8c7450e8227c253ecc4f19260dfc1b882b11a2e0a5c02f4a218e8a1d043434a1d808243024f8c4cd0d091fee02b800a8fd3103c1ea87e88fcf1d1c3a187410fce1fec5d849958b461982009c01317b125ce3388b9e8ffb1d143a18741176619c45d047fb8bce2c523f3c7470e821f9a3f4c3c9197917363a387450b9a1d045d78a2315f62e0c2d9801517b11f9e2f185e916211f96323902e8f0f0fcc1d2456f8526017a1d7c7690f1d0bb60078bd885030ebc0b7d0090b4104ce3a28741171e1d1c5c6813315e216bc66c87450e8e171c099c973008a1d044ca8745171e1d0c5c88747171a1cdc0998b7b08aa16b40b78b0b034e2cf41d286470422171468442118e8a1d0c2ca858f093e19a20b7c24f0bca0c6c108862d20e21f9a099c973008a1d043a18b910e8e2e340b7800d004627c40ce825508b202b43c387610fce04cc59e81a71616179418d821082671d040b780251442008c4f88745171e1d0c5c88647026505be3a08745171e1d0c5c8837f06f205bc3218647050e2cf20bac599070a0e0c038806f007e02ea0b7c973008a1d143a08b8f0e862e442cc8595070a0e0c1bf816f13e2) (ReplayFast.packedGroup 6 0x16540898a250b2a161c26887450e8205ce0b981758c7a1a120b9c7430e820dfc1b887fc82a71d1402b81358e8e171202bc7430e821d145d989bf00b20e142ca858f06fe0de402b815d02be010409a8113144a054c5c285ad18662f6407f88131895054e3a187410e8a2ecc1c2837f0b2a04d40898a2509d60b241bc858f00ae057c022815d0082190c4df80590e6e16641fe8395001604bc09b80bf15c22eb4511866b0c7a1a8433088af0742231c5c8883108a2148c205413586f2163c1c2805702be057402081150c861d0c3a08745176626fc02c87370b2a161c1bf800d001604e40978137017e2de45708bad021e288c19a81970a9a2894335863d059213ac3508661115a127c46883950f7a0d8c0bb8b8501aa0f943d340578e821d0c3a28bb300b216642ca8057026a0ff45c285ad02e904d602b87410e86054c5a18a910332190c3a28bb3137e016439b837f06e2003409a82c909d612f42d685af170a2bf4011880913ea011412a8459015a1e143c6878b11a221a444b87eb116e1ea435081050cd6034434f800b02e62b8406a80d317422d647f482b5037e2e5c0d98b3300f20cfc2fd822a8d3f00140d38068897b015c0ba42ed8812106c5c8413580ae1d0c3a08745176601645128135004a2bf42d78174826b1d043a1813485d71f9c20a8b9082eb1d0c3a085950b1e127c5228b9a80af1d043a18057026b2e1402c87430e821d1409a8bb280af1d043a1815316862a440cc86430e8a2ecc4df80590e6e0e142ca858f0b0e0dfc1758113144a202416484eb097a2e440ba84510a5e069c57e85af05da30cc5ec8cf50d4a27d407f88b100ae312c459800b10c602fc2bf8c650a12145c5d644bd8e861d041d08b9b018a30aa175c7430e821d145d982eb095f0b1c1648afd004a2892175c3e5001a190c3a187410e8a2ecc02c87370b2a161c34f8a2509d612bc2d78afd004627d412a84590f6e1a8433584cf174212f45c883a11736031461782eb184d12f60cc852f009202b43c7878b1022225c43587a90afe12f408247b780b2116412a87430e821d145d984eb033222c445b88b310d21e243d580ad020e01240628b9107422e6a257c7430e821d145d9869f144a13ac1f2800d0332190c02c87370b2a161c6198cf50d4a031445888b7173622cc43483a110c61eac5c8810508a214bc06884af0f4f13445d0469f87ca00340cc86430e861d043a28bb300b21cdc010802513ea2bf412a84590b5e33d465e82eb1a161a7c31e88b10cc222cc1d087891722012405642eb8e861d042ca85870cd612dc2678ba082a71d0c3a08a910c861d145d980590e6e0e142ca837f04e60b0c108839502a62894089800d06c60bac5c2436388aa16b4273836285d70e141bf8595022600940d741538e8a1d0c13986630c7a18fc1088669062a1d045d982c3033226f402c873709d6030c6198c21187e16b45c283a1172214bc4db8c3501a218942e981030b421eac3d3887110d222cc453880d0f6e22fc1b3815305d61b2a3fec2b10ff929166198ca7090633d23fec7fd16b1004e0098b8494471d0c3a08745176616542c3837f06e2134c1588ba100be19c406c8c568ec71d8c0994a2180b21d0c3a085e5008e2a424b9c39307ca0e923fec7430e821ff44b98ba0943b066c16484eb02062d7c35247bb90d21eea4f9c63d0b5126de02c87430e8216542c3838506fe0dc42698a7d021e0ac42f1805f0ffa2e84512897381ae315a3f4c7e9151629d40928a448fd31fa4563811916d923161d0841a91870be41798c9890130e0c1bc87c3842e20223b4c7690f8520262cc858f083204cc3f38ce090030f9401547ff80b21d143a08b770b5e2ba23f4c11f022e2b7214ec2f9040901663a387410b1e0e141bc8059053a057c546476b87ca00a23b1c7e717dd0a7602c85990b1e0a7420c81328caf01e4606429d80b20e0c1bc829d0cae2fba14ec0590e8e1d041c18379009a0a7232bc2170fcd15be2cc858f07060de410b84190fce04ca14ec21716210396021881281c70b0c0cc84eb0186040a02cc7430e821d1c5d88745175e01140718a23033613ac1648059168215bc14e856f0e821d1c0728adf01c6288c0cd89b70b1e0e141bc815d022a010409c865700162dcc4618137066a1dac5d387bd0a9a05da32bc7430e821d1c5d88745175e01645a08647062e26dc39b80410272002c5b98137174e149436386f48adf1d0c3a087470e8a01640728adf01c6288c1bf837101a203540698b9f00be0ac434086630add17360cd853101862d4202cc059166e0dfc1bc828700b21d1c3a087ff0b3217342ca865707f6070c0e2880915f6039456f8745175e038c51182c909d6066c3a18bb10e6e0dfc1b886430fd20ac4335863d0d0a1a8433083b711620e845ca87630266155c223886310011fa602c81b30e821d143a38baf01c6288c16484eb033626dc06887e913e6003c128810503a61ea43e9c8970fa51fa62cc8385070602ec075901301de0efa32bc8090ffe038c0139045015e1ffc3a08747136e06b40309069151a04cc1d486570e861d043a38bb1063a14c40728adf00b21d145d780e3144613ac02289b70e6e163c2c3838306e2070c2d482410bba184428a87e916f62e9a404c7ff0b9a1d043a38745175e038c51182c909d601143a18bb10b3216542c783fd001a))) (q (q (ReplayFast.packedGroup 6 0x161c1b8805b05da2b8202dc7430e82016c54880450b320e0c1c28063017627d43a28bb300b216542c3837f0226289402e839508822e14225800f15fa0b1c5fb80790f6d112e03187410e8616641c18385017627d402d8a9100ba165402c8745176601141bf8113144a0e542208b8507f61d1c5e282c70b8d1106275845904aa06742d68011015a0f743c78811105d01763a08743070a0dfc2ca8113144a015c2cc858f07f2129c5c28b9b002203145e2405b8e861d044df805d08822b8402d800a88831d0c3a089bf070a161c1b882ed83261f940c8405d8e861d041768b850b320e0c1c28063017627d402b87430e8226fc1c285950b1e161c1bf83790226057451287e5026e004425084d1175a2f545cd846f1741016e3a087430b320e0c1c28063017627d402c858700b6017421d8b1517222e5c2f3865685db018c2ca859902821d043a18383070a02ec4fa89bf0b1e161c1bf837906e2044c5e28bf7184e0574512800f08821f9457e8c37032630745c58ae101a640d45ac414180ae1d0c3a083850b2a163c1bf8379022628940a0828702e72e6c0638b4280c71d0c3a08745176601641c285950b0e0dc400680630b5a16bc5c28afd04a600940118a2513ea066c16484eb08b205cc056878b112e1ea408280d103262b8406a87a6858f1d0c3a08a91018a030c5cd8b430742069c03841738e821d0c02c87451766018c2d68b850b5e2bf401189f5004a28942cc85950b560fdc129800d070a163c1bc804503ba122c2f9817302be2a4402380c3162a069c5a14173808a016422c87430e821d145d98a2509d60b240cd80570e6e041c3d58869113218a486a8a911442012458a8b91034e0e845a18b9b0c9230ea0b8ca9101862d0a031c7430e821d145d98171095e05c4129817307e6112c3a0874300c627d40ce800d058e21a43c680ab015a0bb444d88110fae075c0f68afc85db011402c87430e821cdc2cc858f0c5618b422082ed19350b1e3a0874300c627d40b8817307e6112c129800d0e8a2ecc02c87370faa226431585f3091606cc0f18afd058e0752031c17102e60fcc129800d0e861d043a28bb3070a16641c180b90046008457e8a25058e066c27580630aee2e6c2bc8b1500c22a4406281070f5621a43ea81d68af31d043a18b9100ae01642f38d15195212f461a457780ae16542c784a680c71d0c3a08745176613ac02280570b2a163c0328063162a2a4418c869f018a14ac403444b801a015c3a187410e8a2ecc02c83850b3216542c783830af215dc22c845113ea2e4405c802300420194031804515fa289458a8a91058e0c6440380c50d3d05ce0b8825300b21d0c3a087370b32161c6048cbd088205cc315844b0f6d05ce0b88253001a1d0c3a087451766225444d889710221f5c0b98a25004a2bf4247c2c703ad05ce3d488b5177632f43a187410e8a2ecc39b85950b0e0b2427586a3020a19ac25f80d102e5094e02c87430e82094c12a8afd004627d20b8c00d00ae1d0c3a087451766016439b8b8508aa139c0b88a25091e34246048cbd186612f41ee882d10d22264220862b1fd6095457e801f13e911063a187410b32161c2f9842308822e5a25ec0570e861d042ca858f072a124434f448b8b32161c1c18371097905c63a287470c4e1d0c3a0874517661cdc1648b8509ce00340b880d10336041402c84550f5a204441783db10d616642c38c09091615fc21087b788762e5a245c0590e861d045c28455001a1d145d984e701a2066c16481050f5a204441783dd072a1cdc3d58869116e1a9402b85950b1e122c34f41718e861d045c2800d00ae0e142c3837103262b845c18a25091e342460481711895123e3a387450c4d05c60b881970e861d043a28bb309ce01642d6845500ae1cdc2ca858f0b0e0b2406a8ba109ae19ac35188b1116a22dc459889710d2218c41587ab0afe0f74083848f072a1a7e2538b9a897b110412187430e822e5c02c8b330bf61d0c3a08b970e8e2ccc30d807b1821102e44c82eb90d21e320a9c25508b202a2071c19302e22b8202bc0570e8a1d1c071815305d6102c25e8b470b8d12f60f680268817015c4b880e285d7015c07187430e820bac4b88a2485d70114071800d00ae16ac32187430e821d145d980590e6e066c16484eb0d4a22c4459878905d643cc4fa42eb8e8a038c02b81530e8e008c2e3417389ae2e8209ac7450269038e02b85ab0c861d0c3a0874517661cdc1c2859506fe044c512817301a22874071880904231d043a18a25137e0e142ca858f06f21f940ae8a91018a127c5cd40e38e861d043a28bb3070a0dfc2ca8113144a13ac164864300ae16ac39b86a5116e21a43d5819b02e603440828153115e231c41885990b1e0e0c1bc839504220e845c882eb02be02f454889f501c6003c0248b4315fa0d8e0d3876285d7016422887430e8226fc1c2858f06f201143f2815d152214bc20542118e861d044df87370c86015c2d5838506fe16540898a250e8a2ecc0b980d1143a163c1bc8b9b075203144238a9082e7054c3a187410e8a2ecc321838506fe16540898a250592015c2d5873709d61a9445888b311260d8c1f18ae302e60edc5cb80590896084402b85ab0e861d0439b85990b1e069c58a824f05d618b20b9c7410e860e141bf8595022628943a2817286c71d0c3a0838506fe) (ReplayFast.packedGroup 6 0x1d0430a4473871e11ca23bc38f08ed22c61c8901282ef065c0bb4179832e05e2055c19d01550ed61c683b482f7065c0bd48a98e8a421a1b1c1a506c5015e0d18056912b0c8485b4153833a054a449c391215902f60d280bc816f069405b40bb834a02ea1d2c391074902e60d280b88327067c0c9418f833e063a31cc7470c7118de3a386368c6b1d1c31a46338e8e18ca1d4c39107510e8e1c883a2877b0e4c1de43bb87260eea089c1a3022504360d1810c821f068c08747078e861c1a35cc7450d711cd63a087348d6f1d1435b46b58e8a1ad2359c7450d651ac63a286b0831b067c0c64191833e0642399c7410e651cc63a087308e5f1d0439747058e861c12381c7430e051c063a187008f0f0e443c340e9834603a23e8c8b30fa1222e13887f50409203e1b3857f2132203a402c80506cd20461b38811101d222613882070feb41f43fa487782fa025a438c435077d211e01f80af00d915e605f817d219d110e0218578887b16847fd888a848b110c2c2843c847f08fc1b6824481c70e3407147eb91a21faa367cced096e33522ebc5d70e161b3a0a0c7430e8205021d8d00d076120c63a287410d0e1a1414484a90add20be3488676905b2c5c3a28741165a19bc594482b8cee2086411881f911a22a2404c88d11811e3e3a2878e900f3ffc3f1478f8f1e2bd42d68aea8ffb108c65b47e7871a0ec23ebc7450e8201645d585af15f11f3e2c785870a291f0e3a3874300b22e943608b668f7b174481347b78f5a20822b7c38d0add1eb6453888a8f573fcc40a46cf8d9e1e9e80288be8f1f1d1c3a28b81174616cc579478d893e19823c5c4b90cad1d8e1c7881e8ea302fc0be80fa8e97107425f86568d3f0a248104657871a403a329c7c7037518ae17a8627852640822bcc17d013915de45e88888adf41640de44bd90ee1682257c6c90d8e004a246c5f713c601e4552448b960e1b04587446f80f201ec551444b8b4240241d8444196462dfc2fc8b7c882f2a7c4f543db833203141628106870b194c2d4415f8b2e162c193815e86c7098405c42ed8aca133a167cff504010b1e23185350b39094e39f862a84231d0c16b865b0d6905ce0d0815e82e3098410b415d863a1bda074c0e9059e015a09bc5810b0a106209ac4ef0ac611742ce412f8afe2d340bd4129833a0124297815680c7000c3a8812880bb0b24275857f1696040a02bc4f3021d004e09a8013007e01cc3a18741137e01641c2858f06f2015c00680af001627d4031819d04aa11640558a910f0a057409c812f026e234408a8b7915c22eb43de83350a9a05e202bc05706fe0de43a087430b2a01742c784a717361d145d982ed0e821d0c1c2837f0b2a044c512805700ba163c2538b9b137e0de45f08c3b018a03fc5488c550fca057209ac58f0b32017420b81348283190436d406380ba015c3a187410b2a163c1bf8379094e2e6c03180c9058d04d63a1874107060de45c88217162a1d8c02690d51521038e3e781ba80bb018c02e80e307e60502071c13500bb004c03980570e861d043a28bb300b216642ca837f06f2038c0b88b9b09c601742d685af170a2bf41fd8023004a003412989f5144a067422c80ab05921e2c44b87a9020e031c163417180ae16542c784a081c71d0c3a080e300ae26fc2ca858f09420e9a071c0130e861d044df838306f20f9407190130f85038e02b87430e820e142ca858f06fe0de407180bf021e018c14384a102e62892071c0570e861d041c285950b1e0dfc1bc811300c6057414381711449017602b8d090e861d041bf837918660a1c64882791685016e3a38745207d004e02d80570e861d043a28bb3137e01641c2859907060dfc1bc801313ea02ec05c805d170a16b43a58363074a019414381b080bb015c3a187410e8a2ecc02c83e507d2008c1b18afd0b5e3422009c05b00ae1d0c3a08745176601641c285950b1e0de4009805d02be2a4407183e507d2129c1b18b9b1a1230ec5f980c90b5e011c5a18afd034e2c52071c7430e82004c02e800d00b2116402d83ab0e8a2ecc39b8b850b5a139c1ed882d10d215bc44c90ee80bb003402c845904aa067402d83ab0e861d043a28bb3008a02b43c7878b1022225c435882f0f5201745c285ad09ce0f6a02ec00d00b6015c3a187410e8a2ecc02c8737070a16542c7858706e20f941f484a71736138c02e8363182a342465685af091a2bf42bf8025144a084416480e302090d8e3a187410e8a2ecc02b85950b1e129c5cd837f06f20bb202ecc3b1846120461740138026017403142ed8c920b1e1438b4280c7015c61d87430e821d145d985950b1e0dfc1bc8287168619242508b9a80bb1d0c3a0804500ba05045c2405d8e821d0c1c2837f0b2a044c51280570e8a2ecc02c801108822f8425e8bc480271d043a1838506fe16540898a2500ae01642c7837902be017454880c501862e6c5a184a700c6011c0248b151722069c1d08afd15c6004a031c3950e861d043a28bb300b22f04220800f170a2bf41d0836280b71d0c3a083850b3216542c7838306fe0de403180bb13ea016c089815f144a2a4402e80c517360b1c85a83fb17222cdc024848b0ec642dc5c542c780b61d043a1859907060e1403180bb13ea1d145d98059170a16b409a8c0917b202845f6405d97ce2f140508bf680b71d0c3a089bf070a)) (q (ReplayFast.packedGroup 6 0x33842e986bf173f2b9c66a902720822e7c85350df8eca1efa86dc1dd035943661cd90190fb130ae6468ce919aa29d461550d5837231ce831888295ef07246394ae7871e33523ffc69119d11f5e57387ff095e1f5a573c7470e8a1d0c57b84af0d7e2dc45ba85af15cd2bde3a187c321aa16bc57b86c115c943563a2874317521b045b450d386f20dc418046cf8d9e32da868c3c7089519ce3488672a19b20943f347df90121f7a863cc1d073943162408470a18727c415650c1a1ae0e7285ac225037142b6875880ca14730742dd5099844a06f2597c5f7165d3fa61c78fe8943b00cc50e50958bea1682847c2f5006e222a843c37f06e20ac2842c86f10d616ea840c94b037541f63bb88269ffb08947fe50778a020b7c36e4d1383ba070a666ccd9196e0f1c6514caf999a32bc1e38d128e2300dc10146f9903a1f9a316c25508b20c7429881991196226437b86f90c5218b434e871106cd41c63098734a0d30b4435b4365833a218442f87650ec202ac1b28106a0b30cac10b504d84ba18da822c3530321410e01282d9022540fe24c903587c2429a817c621178e17ba807c6910b6d40261e085c8a00b027404b825b01792a2e10c8a8a9ff70ff42c284d28d3f08640f8869e9feb077c61d81c5035e0b2c625c34d056131266258c49070d3fae0c0823301393fa625d8b229a3b08948354d0b8dea43ac8544d09897611ca683c1df1876071410c82891111340e14a81ba8d3f1a7c0e34cf7853206ea67ac45f215d2d361048b4c998b0dd41bd828699830a5c1384cbd864a095c1c34cad8dc61b6c29b8bf69957177411a9080995308245f381ac994f12043284c9b852a09b264cc203041206b40e481b8992f30d413383a5192711948574c91899e03d2640c4811cb51fd60d781ad04e6082413687f5040531fe27c810e98fb119463dc2630c6d31ce13981ae98e30a54637c1bb18d707245dd4c6583da06ba5ddcbbb035d315e3788525101d2e6e25d8b9a98ab12dc1d94c3f88be0eea61dc1df038530de847871c986b18ec1338263035930ce0f58c2f850606ba613c46706c52c5625d8b14984707b41f485c8984311cc60ec3c1183712a41de4c1589520ed2608c4a90cf130361f990a69813116c1d14bfb88562e5a5fbc3290e0d2fce16886b497df081415bc7f504dd0ace15b836b05652fb6179902897cf07248354be1878e0e6a5edc29720412f6625483b297ab073c0dd4bcb87c60e925e3c88510d92f1616f813e978341441cd41e183c20a7c0e24bbb84e609b25d9c1c9175d2ec62ee89be975f18842dc4bad827a06840ad859c974f12142394ba1a03e09ba5cfc47908e92e6e14c80e08efb1df440d4b9987ca429a5cbc3df07751b7e1f183ba8dbb1b7c2d186dc972b089c7fe4b91853206f25c6d0cd04052e2e84580e08f831f041b34b85844606f25c1c3e307792e060b783b296ff11e41d44b7da14e0e94276853b0b392dee27886b496f3140423b4b77872216a25b9c3c108f2429a5b6c22304052d7e1e383b296b322ec38e4b53815e00aa5a8c3cd07652d360e481ac96970a240e481c4968f1a443274b4395d22be2453c8a70b412d063f08202967b2c140ee8285038607141a6838696670e941d483c1166311e4596c3b31653415c2394b2381fe037c3cf905a962b0a5c53a4b118eb21fdc1364b0f82fa025257ed003204e3fdc80f89bc95f70b341584ae985f62ba257cc63f0bba1b8c37087290dfa0e1a57ac28303b606ba579c26d018e11ca578c27904d92bae23380ba95d30bf41c348af915e43ac37a4ae3845e2b860ec81c295bf193c43287ee95bb104c1d44acf869e064a563c27304dd2a961e483b29523117c546c267215d2a2e14481c694fb08dc0e14a75890a09e4530cacf08e529161e08a25883a0eea511c63f0df61b82510c2370885225e2418896943b028480d877b00a527d610c81c293d701044f1c391001526fe1c890b8937b0bcc4dbc26f040a09cc10481b092e31a44468c86f114a19da463c5dd072642e2460c321042d22f624084728417189410585ee9177219c46c48b38d22121432748a7908611ca44fc74d113b401c1d9489788e6411c1cf488d8c9609ba3cec26d0f3a037a443c3930fc912362fe848c80bb066c02e487b871e2bc2434c19920ed0f6e27283da82bb1cec0ae485d859a40d242cc74521090e7e1c5839e8d4b1cf435246a38e7a1a8a0aac19902a9055e0cc81568e371ce438d471d8e721c7238bc7390e2d1c6639c8718814b067405240a7833a029a1ccc38b07310e761c5839c87370e2c1cd46a18e7a1a82379c73b0de50ece1c683b2815b067405640a9833a02a2316c73f0c59041e0cd81068207066c08141058336041237ac73b0de91be639d86f88def1cec37b46298e7e18a2401c86910b11f0643487c08007200c00147f990061fe23d1c8030f451e6640187988efb200c3be477790061dda3d0c85d0f411e5e42e87968eeb21743ba4833912e20ca427c8b3109d21264598848905322cc4144855918e2152429c8d110a521e6446889e8f6322343d84795911a1e5243ac8a7110d1dee453877a90d722f443d476f917a1dba432c8bb1139218e45d88788b4321d42d0457f90d615fa430c8650afd217e431857e901b21842bf480b90be15fa1b3c80d06cd1d76405836680071d7400148bf8e8e) (q (ReplayFast.packedGroup 6 0x17c15782ad13e232dc3fe883082833234601803b18ee088c67085d507060dc411d87470e8216642c3837f0c2e339421f805f05120abc44482df0281017e3a2874100be42ac676405f8e8e0a54416805f0bee2c623eec4cd055d1f3e5b5811715111f0e01d8ff88f1f1e04043478d8e8a1d042ca858706fe0dc405f84d3055a1a1a3a1d09710bd1cde240839c8e2b409c80f826c8e1f00ec043401380261d1c3a18b2f16551c361c6875a8dd72af455780d714091a0680c839e8c4f1bc4407444b883a112a2d8caf70b7512be0e481ae879703a41e58ce10baa3fb44379007196e1b3c1d943cb8796107465b8ce10baa3fb407487470e82163c2c3837906e212bc27385a30c8218544378cf106021454672886b17661f5a273c7450e822f6434244af99c217547f6816e879703a41e542818cda0a02207cce519c233c42ef870b0dce16a4676863d19d10f2e67085d5196e3fb4225431b991a04c617a902081d31d1c3a085990b0e0f040988fed079603a42ee86170c2a086421d8b55011e338465b8c770baa0f345e88be7005503a609880e90b32161c21c8ce50bb23fb41e085ab0e8e1d146708ccd196e18848538b9308f2409c1d6904108e63352098c13119e20f0418d87470e82177430b83bd095222fc21a821919c204ce2ea8cd518060e3c01d813286370f040748ce519aa0e3c5128ce102ee1884801886f0f5a21ac85085b7043208940e481c318ed05de2e88ce482eb0e4c83c4139852e2342099c7430e8212f4813875f2082081c83b847681df140436e40eb8e8e1d042ee80eb0c2903a609883c10e8a1d0c3a0837f06e204cc28080ef01d204e468d81750dba05dc8618686827303a407785ad026604c41e085d519e214043a1874102721b720bbc37906e20bfc2ca858702ee134c1de4177872616642c383bb01d6039421f413985be01643a3838306fe0de41b88c770ea62b9c09c8887077a085c5f584cd041e33b4157866f160504e66468c770c4e311a075c7470e820e0c1b884350bba08ec30b40e981de0f041dd8393026216642c3817701d210fc30885a919e2231c32087fe81d304c467880ef07820eec21a80e902ee03ac10c841d072604cc28085ad0e861d042cc858f0dba0b7c6708ce517a2175430083d5111e328c3af83a52022080420c8c61041204e484e417781de0f041dd85990b0e0c6c0bb843e863704c43a38741063505de07781c707820ef41c981330a0204c43a287430e820dfc1bc8cf10dba103c0bb9087095e06c4143866108f2335443d8c8c895f03bc0e3828903860f041de84a90e8a1d0c0d38663185511c601f821682ef0e4c0728176881f0de41b88681210e039417f431b8c2e177467840e9878203bc1de830503ba03a40e240ef826614042d585ad0e8a1d0c3a085950b0e0de41b8831b07961b7432086d90d0e1a142d285dd19c211c433182ff09a216642c782ab01de103c3f28418881f0e0c1b8823d07821d1c1d2840f0b62279c3ee8b2488e316ac1e085950b1e333425090a6879704c4678431b9fda16b402c8131078216ac18d8d1b195e34942ea90a70cda11e4813904108e6340218dcfed026614042d680590e861d0436e82df063618fc0ba85d519da1a44337902119290c6e3a181330a021d0436c8cb70bba33b42e783cb0b5a1a640998fed09ce16ac436888506360f041d28ccc863701642a5873707fe33845dc8ce50bd6082c2f787150a4a0c6c407430583ba00b20bbc7430e82163c2c383790a2e41fc36e4133826633820bac63f0c8234543488d16826704c42ea83c10b5605d41ff83a519e23334651838b204e41040994175878216642c78175173e10520bac13119e216b41e085ab0e8e263c81383a5208233346518133877a12a466a87450e8611c4862847920ba33a2098c3c10e8e16642c785870d7604cc02c8ce10ba612bc35f86e7026205dc0ba84150a2a2e1a0bad0a7060a33a45739027208211e40ba84a908e233520bac0590e8e1d143a08b9d0cda05d423a8cfe860b1aec3e741778e8e1d143e78ba2826312bc09980590d821aec3a387450262434c5b74131895e04cc02c86bf0d76163c2c3837906e204c408a8519060a1f0a098cce1078204cc1ff84af074a0164098870d19da1b9c3a287430b2a163c674863d0f1904c667084af18c22ee4273844f0dd61cdc406813120ea163c35d8587078204cc6708059095e1afc37586ed0a2a0ffc3a38a85074a05542048ca28263338425786eb09ce1cdc227880b1692219c2d985e90dce04cc02c86bf0d760f043a385950b1e161c3c785150f8604c46768ad70e1e19b40bb8b9d01a2134a3c7c8b70d76163c2c3866b0d420b0c28a87470f1e2c340d38b3e895f04cc35d87470e86163c2c3837906e214545d284af151d2c4e3b4857e8fff1ffc6764a8f86022dc22f8cbc70be11156432886c826716b435d87450e8616642c7837906e2115420a81330f9e2ea4257830116e904ce67086bb0bc604cc35f87cf1711115667085d3177216b422a86bb07821d143a087370b32163c2c390e30bca1bac37685e321c22b9c5898133204e429c20c8cd50a2a410423c804500ce2eac547850d0a0e0554239907509ba2032871cce10ba616b435d83c10e8a1d0c2c78587137212f443687f9110a14545d484af074a0ffc2f88209036209cc1378c8ca1c3) (ReplayFast.packedGroup 6 0x43123a7c74f107943160d281a100d51f761be819f06de068c07987dd01e9430e3908614a177175410050b38ba240ba855c4bb2075421e0cf81a3017e0aac079507f89720a4c53a5079878207242e55077834a067c04b507180762ffa830c03d18b9417601b8be88be31b9c2f850478ec203b2821c559068605e2818c31d0de9400635385ca9fdb1d5c13846d78dae1cca5e4c3d5078e2f22623c461188d349616982cb0389346e2488bc69a2f0e2c3ac4bc787aa1a441ce8bc70b7505ce021817d0af202fc09d853902e534561f483ba86c7009c016846b06c5342e63a82991885136612a845904a509fe16484eb020a09fc05544d589b2160c26a43f787220e4c2cd859707ed340603b833f02f533fe1c9845d087533c61668259037e07ba676c2c90d4133a62b6819299cb143423a44f589ea13b41de4ce18d1a1a1c26286b899b316042c6843e8427084c10a830899ab11cc823839c999b0d442b286830e6930fe2168433074e0e1c1f083bc978f206444043a787260edc5e383a50a760e9a45fc3bf0c32186c2ee88be8c7718ec61f90ae997b0eec1df84ef07f91ac627886b0996f1db400d4caf854a071a651c4b908e532563cc881a991b117c3194c77838a0d34165801298c30ff41de4c4f9c223d142118f3683230d5c2b68190988f096c04780b8985713ec27b83a698071b74371863f0e0d2fae30a8be78c3a2f6612e90ae97a3156c1c384ef09da0e9a5e3c1350ac60e9c2768386858f156c1634bbb8c4217ba5dcc6e70ca12ece85686f4975b150c0b94bab8a7e05ca5d4c1e903592e960f481ae97470f541cd4b9f88d218e25cec1dd17112e4e11b81c6971306b419281ae970f133407b4b7d83be07125bac31f03612dc622d843e96df1a1c34684f10d712d762b487328eef1ddc40d477f80361db43bf4b5587920e6a5a1c56920e12cfe07f801c967b1a44566cacd0b752cde27e9042965f0f1c1ce4b2b865a0c22592c7a301bd21fe40f887e858f13bc16340f1869e03c42b3819296430d3c2b58245087e064c22e80f107792c7e12f832106112c66248839c961b077c2e54b03834a068c0ee802695f321142394ae98076000a573c4b920612b3641288809593167c3a64a9b88d218ca0c6c56703191e8e3d188268263176c0984a978e421a12548c6170c3a2a440e1477981fa0a2407b405380a6006c3b787788ce33fcc80383b30ce206ea547c293210129ee01f80af108e2896035832b217923462f288d093e313c435b49e78bba42e22bec5750af615f436083371a15216616d8858929f0b0c32386a091a3093c31448bf8aca22fa461c09b0132159c078834f0086063a45fc3510d061cc2388c5d50e21223e19687049113073c2dd8c73037521ee27784fd01ed21de27f810e906316a4302c6050c6d20b631b87ff8e0a17743fed0b90e0d1f5e26683be8cab195419485a90bba1c12130c06f00d6098405d47b985420712009c01319791e360098b3c8ec7004c5a1475380262be23a3c01316f91d160098bac8e83004c57442c780260b1a09ac01302691b3e00990b28b3b004c564438780261672184c013070d0c1e1838369061116663e78ada8b2b0464539458f80661d622c3cb4d0401139e58f8b210d7e2c72225c843114110f62dc8b4d0bdd103e1c5875a879715641a190ba87070d0c38e437f84f21c521bcc86f10d62eba1b8c289095229d218dca7b159a045c5ae417794522a6c08f8a9682eb05540a987650f7104ce0e781b881d71d7c10240e980621d62009c01301d20f2c0ba40e995ce04cc67280eb19b203a4670817700263234181d02710da407c4318baf039207141448bba82eb2cdc66c41338e8e1d0409986170bba33c45738013038e0a2467085d5063504ce0098237180600ec10c8ce10baa05d4676830319aa3234099838f097612f4623875f040e080c179820f18c2221c5f5430399aa33c467085d5071e12f43af820705ea32320bac013046e300c01d821919c217540a08cd5191a33c41c782f51ff10506320817481d72cdc009405f8d2218844d8401380260e0c1b8823d06f20504009805f01d633c421a88bf0b9e0efc1c9821918ee1d1c3a285950b1e161c66a851509a60e3c83581c90b8e33643eb80e506050de60a0801300be10d445f85a30b9e086463b87450e821a1c66a82890ec50506009821918ee1d1c3a2838306e232dc1e5823d19b2171c2e2906103920f0420e81b9117e1f342d188250766139c3674059808621da009cc7719c21d1c3a28741002601647f68cb7079633642ea82250b8a33941e0844b0c35016e1c584bc80b3017c0098c7720021d1c3a08c4e802731dc02f8ce10e8e1d142ea8379002632dc1e58cd90b8e17140e483c103721f343e488251fee0ecc02c8c47088631843a988c32021016625c8cd4802705046728ce10baa0de4009805f18ee16542c38393077e016c66c862100b2103c3a980430886002c26986410f19016e63b87470e8a016a1bccc77028233943a387450b32161c21c837919b2016e2e3805b0392328c1c5906a86f3107467087470c4242844ae843c8283017c63b87470e82186c21a841d196e0f2c8308cd880bf31dc670838306f20dc4601823b0baa088c02f8cf10602323417a894f100d017e0a08c8d18ee300c111838306e208ec2cc858706fe168c2ee8ce5087e))))) (q (q (q (ReplayFast.packedGroup 6 0x42bc54282550c4230da260c19f034228f42ac873b034a27440ca84c1150a095422c8811101e22e437786a48983067c0d08a3d0ab21cec0d289d1032a166c1c086370be61c7446a88d911b6425c40886a504961bbc52a88670c16113453f42e78e7606840d289d10146067c0ca859b0cd60b9c2d586a3115a22e48468811049a092c12a8a4f14aa2a1463d86090be61c643f442e78cd6028c68c873b034206944e881950b360e048578d0f150a09542d785e51022292452788b9129e069c52c40a786261cec372819f034228f419a81a513a2122c051859706fa06542cd8381014e1b743f48d1905ce42bc35b86b91a1e2a1433586430c42095438c88d311b643ac40886f5058214a452c865d15010b9e05181a1034a27441408be30022003c53b85c314910a060d281a30502170c0134281834a068c0f6802e820b00bc0078be2814f1b942cb858906fa0dbc05387350e621ad42ee863f0dc1029e189873b033e068451e8335034a274424580a3032a166c1c081a30cd619f433d8a5f01f2034c15d8c590e4218dc542825505e620145c7829a814716241b786bb014e1cc4140867d0cf6028c17c819f034603e42c883770d761c140d281950342166c1c08abf13d22dac5368a1f16ca2d1439d8531063a0364270855305760cec62686e718a61a9c8578b6704aa116440740a38d7616241b787310cd61ccc2c883770e0a067c0ca81a30a0a143428582e70b32165439d80a3023216fc3758abd09c2217c42784c081471cec0cf81a301f206940ca81a11462272c52e8a6b01a60aec19d84e109823134428884d0dda4374402880b01460412173c19f03421afa140c0a70b220ddc35d8705033e068414082e70d7f049408f86c714850b9e35d858906de1cc43358733034a068435e82e70d7e16fc08c89cb08b21134537860714cd1afe2cc84eb059216441bb86bb0e0a165439d850b0a0a06940ca81a10b360e041b288670b5622dc85786a10dd2203c336811913960954537466d834a067c4ea825515810b9e2c883770d761c142ca85990b120dbc39985f30e6219ac33682e68d7b067c0d08ac3023229c22cac19f03421652336c1a5034216fc08c833f1396294c22c860914dd16fe0d2819f13aa11642268ac10c0e2ae22ccc19f0342068c4fd811914090b9e1af835d06c2142c282819f032a06842cd838109d60d9443385ab116e226485786a10dce18a4560811914dd0a0635d858906de029c39985f30e6219ac2c883770e0a06940cf81950b360e040d18281215e19b41738abf13d22dac50f8b6916ce1cec18e82c909d6095422c8599075e4374408816902ca0bc60a9814902050b9e0d2819f032a0b9c178848b022e2b6456d89db0b7e2b5a336c1a5032a06840d18a6d15122a1c4e889ff150a0b9c17885bf8e760b24275825508b220442ccc8b911361a84373862885031aec2c4836f014e1cc433587330b220ddc38285ab05f20a02273c1170a622b6a245c19f0342068c505811713fd0d9639e82c909d61d0c35142818be606940cf81950342068c55f89e916d629b450f8b690e7614c416484eb0d4622d445b8a5b09b22d9c3038b610aae113443340a78b220ddc35d8705034a067c0ca81a10b360e040d187e90e72166435f8abf13d22dac5368a1f0ab214c48848281049a0954128824b09162d9c57284e718f642bc2df85c10c162da45ad8b6109d6004422b807910c20d943b28149014d0a060d08a6d0b220ddc35d870516d614c418e819f157e15641a181a3143e06944f48739032a166c1c0910f06ce204446d88b90e3e19ac8888b67215e16ac1408b690b7a2d6c22b84e9101d0a060d08a6d0b220ddc35d870516d614c435e819f157e15640d18a1f034a27a44bc8739032a19b42758b6510ce1a9422b844d0dce2d6c1408b61076e32fa888c1951022226c0d18a1f034a27a42cb837d08b2136440785ab09d61adc5b4510f833e2afc2ac83430346287c0d289e90e72165c1be8195058a0aec16482c115ca2d145b48b3b221a2d9c22c910f0d6e43dc335867f16c61c7c5b284db1175443e2d585c304a62d6c44c84e910cd44362cd83810b7e42ba884c59106ee1aec382819f03421fa42cc86bf14da2dac18e8abf0ab20d0c0d289e90e72166c1c085f30c6e2d9c2fc825508b2139c0d18a1f034a27a40cf8abf032a0e041b7823d048201cc8848b45037e2b9400782c5221702ac3b2875ca213034c15d87c102f516660cf81a10d921b042cc46bf833e068435f85958b2a2b12883c539217933561dd83bf078212a466a4c61a1de31825b6c03b16d944162ad84d0a207066c0cb84b901b92e061c683c7170144060cc819d006e013a87fc2270bb2180287ec73113ce1cd287dc067175943de16b865d0d7143d601c8002a1e7126424d8386858f0efc16383baa1e300f400150ef877a11741df50eda0b61e5480f80cf023e09ba874c3e50779439e2ec85a097a314d4853846317a143962d1866105ae199a871c48308e943862e8886c95670e2c55950d3a0061eb48504873871e21ca573c5010b221624668851720e2417457390d2a05f0f8c2e44ae7872200c40d081a500d201ac0728c4304120ffc0cf8097012a10748178ae7196540be66e85d50b360e041b7843519c618dc11e902f19ae0f8c0ef85c8a05f000481750d3806243162cd8591082a) (ReplayFast.packedGroup 6 0x54c0a4805c81db045c053897b0346287c0d08a6d034a27a40cf8abf0146165c1be819506ee164418d80ed058a0aec1608ae5168a2cec88682ef16ce1fa422c855902361c1c35a88590f9e19ac5ad853109d20f2a08dc1a3143e0684536819f157e0654321865d0cb62d8c3e7852b09ca2eca08bc0a712f6067c55f80a303420ddc2c887390e762efc3f487cf0da21ff2076c0a706ba0c6c08b81a3143e068453681a513d2067c55f80a30b2e0df40ca8367215203b45ab90eb0fa20844572800f07b62d8c08d86b90b56075a108c0a706ba0c6c08b81a513d2028c886821108b22d9a1aec97b033e2afc0d0834306761fa41778b44863706840538a6d033e2afc1bb8591062a0c7459d85550f9d08460d18a1f034229b40d289e9033e2afc2cb819506ce42a45ab90eb04222d6c42c811b16c614ac27280c5101e059c081421196ae0bac27485048237190c32c87cf0a621bd208bc1a513d2094412a8ae5221a2d9a053c0a3034a067c0ca81a10916029c08b83111256276c08d85710af615d427284e109d213ac5698ad515962b64108830f0fd20c6c1ae881104a2095454a850b15ad0d762cb819f058a0b0454a8aad0cba216218dc59706fa067c46d88cd0e3619ac35a86430cb2125a187c5970b120df41b7867b05cf43f435a4211833e24ac0d08331066e2ac417787e88237067c0538117034a276c49583110916028c0ca81a102362a540078251058a08443f4830f15ae1cfc22c82e706622ac41778ad90b5e0c6c05687890fa2123a18dc2c504a2003c0a481070f521f4c24742e7858a0944007836705ce0bac18d430f834a067c4ed81950b360e0431b860705c62b4404d8aa3089a11bc1998bb52215084624582c5034a067c08b89db04a2003c18881950b360e0439c833705ce20441b3814911b60bac056857308b21c7456b85f30c6d046e0cf80a7022e06944ed892b0916028c0ca81a106ee1644187811b06ba0aec16482c115622b64556910d15ae116417787e9042219ac33f8ad50aa21c6c46c886709ce155632d87068423067c0d0811712560bbc3f481a513b61164188859706fa065410886b717e6139c56d86dd0b56190c69186f51192232c52d88670e261362177c5970b120dbc33e90fd17e5046e177811a8aa70df41b782ae8a530e041b7823c85c7166c1c086090c6d046e0538117061e06940cf89db014606540d083770b3616441c0811b049609545518ad70c0a18dc28585f30c1618245658ad10fd2300c22b85550e0a1c7427388ba8237029c08b830f034a067c4ed83110916028c2cb8195102203b41b388cd0ec20bac2828acb05c62ab408d8ad910b2190c32d84e7092f1bd456d411b814e045c0cf82e3155a122c0d289db032a0c3c18880ed0ec20d9c17585051596142c56b87bb1022212c466892902360ddc2c885290e0e190c32f8ad30a5604a2171c195014e045c187831101da1d8424580c305c6041a094c0c502522f0424b4529814e0c4408b80a3033e06842738adb02ba1bd432385e5155a069c0bb450b8b360e042e090ae8a0b004422b84c1820e0c6e0a480ac861f067c39f873d15ae443456c42e3833e029c08b892b06ee166c2c8838105c61cfc39d8ad7105a2b6a171c0a7033e045c24581a513b6004456580c3062206540d0859b0b220d9c3dd812906360b8c6338ad285c7166c2c8852b02ae011420c40a7891606940cf819503420ddc2c88a3d13a20cd40538a890e0e190c171865b0cb22964540830d0582031c2728bb705ce29248868a8504aa4222173c00f04a2411c08342e38b220ddc0d080a715121c1c0cf8a3d02420cd4245859b07022a1c16484eb05ce42bc54284c10a0a0c3c18682e3149e29640d38a490b5e323a282c1a1034a274422c825509d60b2439e86430b1206541b78811100a0d9c45c889b16921fac17586a519da16b42d7866b14ee1cd42f986290a0a06840d289d1033e28f42cb859b0aae154c0b58a7f150602ac1db800d07f514162ea81a1122e12f42ea858906de19ac39a85f3034206944e88255033e28f4831875f0a0a29541018b43041e29fc03c81528a0b340403b8cf7045513060d081a513a20e042cd80a71512122c54382c909d60b9c8578a8504aa1cf42c883770e0e190c0cf8a3d066a028c0ca87e90ab20b9440888db11721c74352862119b90b9e0d08a870e7a16441bb87050e0e190c0cf8a3d066a06944e88919032a166c1c085ab13ce1a9431b88b9150a0954408830f061a293c87c8a58849b16241b786d113e643f2053c19f034228f419a81a513a2122c2cd86e50626029c54382c909d60b9c36e84c10b561414126824b04aa293c52a8a850c1231ea282c4eb05921cec0d0837d032a0ddc40888b90d4a190c323828714b1130637282c909d60b9c36e873b034206944e88589032a166c1c0836f215e2a1412a845910220d9c45c82eb16ae130435190730cd617cc39a44c1919a06841c0859b215e2a14051819f0b2216b453b84c10de61bdc322852d1502319c18d44c183420e042cd90af150a16b453b88cd034a274422c84eb05921cec48b819f147a028c0ca85e30bc20c6c26086f50afe1914323816b02ce12f40a981030f3240b2260c1a10b3616442948c6715010b9e39d81a1034a27440cf8a3d014616240ca859b07020dbc68c82e70e621fa42ac84c10b56)) (q (ReplayFast.packedGroup 6 0xa241388c8882a343741d784c0829701742848cd0825316ac053866d033e2b0402e859901da1af427582c9034228c429381a513aa248c05185f3023613642ca889911220c7417590eb0296057432286470bc6179455d8aa9156e04a40bb412f8b360e04303863681db05940cf80a7124601740d0812f02a203b42a3854b157a0c3c3f44165833e029c49180a303420ddc2c887390e762efc3f48ac5049a1c1a0a8c19f014e0684518892300ba16642cb837d09ca13842748abb157a2ad418787e9020a19b40a681510d6e1ae487b867f0cb22aa45578595062e030c160833d10d10546082866d033e2b0409781a513aa0e041b785ab0b862a4c00782c5015a1e2417587d11132075412981b30be617e411e8a9c829b067c0d289d5034228c42cd8591008a01244628ab6820b166c1c08104825f067c0d289d50b360e0422c845715822ad4082c5bd215d03b602e819f0342029c5188527034a27542cc81950b360e04433880d0afe232c3ea907521260ebc86e80ed158242bc88685bd15262ad412882c50a0903b602e819f0342029c518811d0a4e06944ea85990146165c1be83770b36164430f825501da190c38386b90b2a16ac0ae85e30bca2adc0bb8105157604a455482c10b9a141402288c5156904a60cf81a513aa04a402280ad001e069c54941298b36164420d81a707421722082c19f034a27543258aa9034e2a4c00782c503ad03b60cf81a513aa0684518892106ee16448188ac50e0e196432d8abb15520b0418a85050251029e02e859903420ddc2c88119014e1c1c07686bd0cb2196c5348a57018e30a2076c59106ee029c07687070c86068402e8119020a29bc0cf87e90e7215342cc859b059213ac0a88cd70b5a298c09781a100ba04640828a6f0a9a067c07687e90e7206944e584590b220ddc05387051806166427585cf1222048c051819510ce236425e814d0ebe17e410341518d1e06940d089cb14de11640ca859b0b2216ac2e286a5116e219c097c5230a4229946338a68814f04bc0d281a100ba04644e5810514de116412a819f01da1fa439c80a70a9a166405181950b2a1b742928d191a3e188468781510d7a0b24275880f10ce1bc445b86a482a306940d089cb05022f8c008800f14c6170c523412f834a068402e811913960414537845904aa067c07687e90e72029c2a685990146165c1be819506ee16442f9871d11ae236452d82530b56053c38285950a4a219c27586bd025e1ae20a7c3770b221774601412f8c86234c87588d9032a068429286f510ce0c5c2728a570cba29a2082c19f034203b43f48739014e069402e81191396244c2a685990146166c1c081a30c6e42bc2f985ab02361c742ca86dd11aa236446d85251a32425c09786bd221a16f40828a46825f06940d089cb032a0b2427586a510ce1bc4226881114ce092c3058a5281db029c0d281a100ba04644e589130a9a028c2cb837d033e06542cd838101da29bc31b82e30c0e180c08d8a5314ce026c0a78595049601dc2268c0b18321cec39089e7182e1ad460986bd0d261a5431340ed814e068402e81191226166405185970b120df40cf836f034603b409781510d7a0bbc1878a5d01f2034c62c872105cd05462f981a5034204644e58a5300ee116412a873f1222048c2a68599032a13ac0a8886710161fb444c8b490456094c68085af01a642020a8c1a106ee16442928a7302ca1c12097c05d02320684053858906de04ba076c0a700ba04642c481a106de03b4097c7350e6619ac09786bd02a2149453981658da2053a0a8c05d0b3213ac16481a5034204644e5845904aa1cfc053854d032a0ddc2c88365101e219c2d788b7148e1a8432187070b2a292c18b81a714ad04be2c4836f0e6a06940d081191396116412a873f122615342cc837d033e06541bb85910702068c177830f14ba03e453580d3057631342708c510c423124353870718a6315c2ca40ed834a068408c89cb08b21cfc489854d0b3206542f9860f0c26299c03c814f01da1af4177830f14ba29ac06984e1025d03b627580ec829f068448983770b2214942908a7314d2045e1c2870681db06940d089cb08b2095439f8597032a166c433880b0afe226441a83af04a610a405585ab0b5a0eac00683fb14c5029e0d281a100ba04644e589131222048c2cc80a3033e0d7c1a1816902ca0cfc19d87e914a6297417182ef14de1af422c827f001e1d6452387cd037e06dc2948c830e42154a02ec19f0342029c55f805d16ce03b41a1833f0fd20b8c58e40ed8342029c536819f157e25ec2cd838100ba2d9c31b811b0f9e0c7429885f30346287c0768b6909d60b2408b81a513d2028c0ca814f0fd2156438e88d911b6219c408844d04962d843058b1c829f166c1c08637034a27a40cf8abf032a0b8c3038b1d16c2092c2ab844d101d05362ac8382829722bc352411b86ee16443ff405d8346029c50f80ed16d213ac1648117034229b40d289e9033e2afc0ca83770b22095422c805d0f9e1c14383814d02360c5418c814b029e2cec58382bd001e069c572414d92f6067c55f81a1068609343f4411b8236116412a880f06ce05340a882eb16ae054c0b181028237095408d405d84aa13ac164831d00ba046e0b6816b02ce0d9c1758b5705e1017618e853108b2095427582c9101e15fc0b48165075e) (ReplayFast.packedGroup 6 0x41629286c70a2503b60f681ac815b1a9c2e240a78d4e171a051c5770bfd01ee2e985f0801f067c0d0813f001e317202ec2190129003e2cb837d034a067c0ca81a106ee16440d180a300ba01ec092811f13ee27240538a3f0e7e095422c814b001e17cc05687e9029e0cdc382871d1486234c46b908d0a4a0c4c8758a5b10161bd412984eb0c8616ac35c8a40815b003c2f9814b0342017403d8125034a067c08f89c9014e28fc22c873f121e06541bb8591023602b426c889910ce14942908a4314721c1438386d1070902b602e807b024a047c08d800f029606840d2819f1392029c51f84590e7e049c051859706fa06541bb85910b5602b433587210e0a3464521852506261794406885f02ee43ac84b86f50c861ae452085af129e289c0d38a2c815b16ac08d81a1033e243c0d189f70b2e16241be83770b220dbc39886b70bba290416485ad146603b405685250a42290c08b8a38815b046c2f981a1034a067c4e4845904aa1cfc48781a313ee24340ca83770b22217c43087610eca296c08380ad0c52406c3bd810514861c1c32a8385145a031c51c410591a2178c02a40ed834206940cf89c908b21cfc4868597032a0ddc2cd8591001a0ff43ac89bf0e0e290c29283130b4220342f090eb0ded003e0a581a100ba01ec09281a5033e047c4e480a7147e116412a873f034627dc05183770b361644076870714861494189800f0fd21b7419b8d190bc628d408284e509d228e46338a32820b067c0d181a113ee165c0ca880b101e423415d82c90e3628bc520866b17e5003e0d0805d00f604940cf811f020a28b42c883770e0e290c1898525029606944e480a7147e116412a873f034627dc05181950b36046c406886121d61d9437b85e30bca28d40bb8419008a069c056800f144d041603d819f00ba049408f81a10b220ddc3838a43062614940a581a51392029c51f845904aa1cfc48781a313ee16240ca836f0582041439a866b0236217c40790970662253c51782ef1481046e0d0819f121e068c4fb84e109d628ec1878a40820b017403d8125033e068c0d0811f13ee0b042c883770e0e290c1898525029606944e480a7147e116412a873f121a028c0ca87e90dba0cdc68c8d2106ce203c2f0864b10061384453850e81db052c0d0805d00f604940d2819f023e27240538a3f08b2095439f890f034627dc05181950c8603b4521852506261bd4465886709ca13842758a391476290432e830f145a1fa4160857c81db052c0d0805d00f604940d2819f023e27240538a3f08b2095439f890f034627dc0ca83770b221c1431f80ed0cb6197c5208a390b520b2427585210da2219c3f4833705ca0d9a076c59106ee052c0d0805d00f604940d2819f023e27240538a3f04aa1cfc0d189f7014606542cd838106de28b418682c101da1fa419b836710220bac46d871d0bf228ac120807302a6011420c8217146a012c0bb40ed8342067c2c883770e0a18fc48786d10b51029e02e807b023e04940cf81a10b360e0431b80a70a9615243f48607146d029e02e807b024a047c07680a7033e0684487859b070218dc857811b14860c4c292873b0b5606944e481a313ee028c2cb837d032a219c42f88cb0faa20a437a8643020a28cc00883dd072a0474520910d0d6a00bc5f187210db90476321819f0342165c2c88645094e28e2082c19f0342166c1c090af0b5606944e481a313ee04142858a41144e003c128848e81db067c0d181a113ee13a42758a33020a2902053c07b033e0174092811f0342243c2cd83810c6e046c52183130e7617cc0d289c9034627dc05181950ae6113422b8a37146604bc30581050fd228ac520833704960b2461b407b80ba028c0d2819f032a06841bb859b0b220e042cc80a7124628c44ea816501da1af4164807b0ae611642268ac1157218dc097860b105a17cc3f48a9d0b2a0d04125831d186d01ee02e859901da1af427582c902ca067c0d080a71462149c0d289d5014606542cd838100f61fa42a588670afe23641d790dd023a18dc2f9871d06be14140a88ab5001e142c549411d80ba166407686bd09d606540cf81a1014e28c4293816500f61fa42a588671132232c46c811d034a275449080a306ee16445608759029a04a42f9814f0e3a1c5c382835b0d221bd42ca414da12a1362094c19f034a029c4ea805d0b32068451880ed0d7a13ac0b28527032a01ec3f4854b1582219c08e892101460ddc2c881290e0a405c6014129833e06843f485950dba18b43108d1e80f701742cc80ed0d7a13ac1648165033e06840538a31023a149c49080a30b1206541bb859b0b220e041b7814b10ce22dc465807b0c6e1cd4560866b0d42190c383859502ba17843ad407b82ca01742cc80ed0d7a13ac0cf81a1014e28c42938195029615fc86e83af10ce22dc16481a513aa248c2cd838102ce2ae409490af05c616ac08d8a9d0d4a1654125807b0c8a14140548abb029a2ad2094c19f014e059c55c85f302ca01742cc80ed0d7a13ac0d08a310a4e06540a5857f21ba0ebc4058835059206944ea85970b3619b4094850502a22ad400683fb075610920b3c5f302ca01742cc80ed0d7a13ac0cf81a1014e28c42938195029615fc4338899059204740d289d512420df41c0812f0c262b04336812904a616bc5498151001a07bc3ac81c70fee))) (q (q (ReplayFast.packedGroup 6 0x6bc0d68b89038a070c6928257042e0d34862821294bf0e2c25e90631e7e296c45d4a5d83921a3c2db4a5b85261c5457b81ba948f199c33082d713e128e651c8153148e1f5c2b5904494b30e2c5274a559fee1fe41af4a538ba2293e25e87f90ebe0d7a4b0c29312c11e3686d8d1304ae1e32525c0bf1dc929263f78865168d291e3eb8a390126054a521c4cd10e104be39e812e94830e2c873452784f20e2c2934a3f883a1802323c38b0c8d28f62ea842894730aac2668a39083528ee16f82709473071459b80f8946f120c48b4a3385262c42518c03d05e628be1498fec945b17547c04a2b877a09fc344434387aa0d0a512c5d51449289e2ec8fbc944b0e2c4864a1fa0da17ba50cc5d12141284e2ec8faa941703fc0664a0587aa2cfa216c433085a0e1a244c4c708660efa1e8c3d109120e72501c38b137906de0db802a93ff1f1c5c249fb828e033a4f4c4c708620efa4edc5d91219275601b8db293a300dc6df4055806a10240a48055073d272e1c58ae8937b000c48b497b8716414a461c2f504e1225e4388435046e2e4c53e88c300460eea096c12d01b209c23d8c7b10259155e44b839f10361e643fc855692f3144c42a8c5b18be20324a7c2f31fe124a634884bb0271248e1ea833c924309cc38a4917908a206c30349138ba210a6241838b08521faa488c4bb06b510a61e08428921f088c57f490d9ffe0bcc3d4869f2021236e0c9813e91b313141de48d787161fb246ac48508e91ae675880bf1db90b4616886b891a71cfc39e85b691a31f4413848cd822a034406048cb878e1fae24190c084571fac11548c989060d6a462c48106b522ee77480bf1d811ea601e87a891730f1c32548b7871a403432548b59ca602fc72548af8ba63a1a456c037007a36c2415c20f04091df6415815c80ab1df402a48a78ad6063a44dc41d1829226639086e28ce30e343384891806e1c3243bc64b20ae328a3d3c7910fdd17c628682f70ba61e9c2f8471780721c5a434c48309023a6a3ddc4830f75200e40188ca90cf098c857485d890612046d04859890a328a428c3c70e21213e2048be09097120459748359b22102470147818f020212418c7f704dd15c613c8570905b088c86548298baa081240ec621100b073c86a85b88fff17443ad47fd878e0d0a3f6c03b0eb51fa634785ba8fab17542ec8f768fa32e2c3f847cf815e01a23ddc4811d2d1ece3738ca68f530bcc10247a58392340a3c4c50120751dde5748826820f037407082bb020d1d4e2ea85d91ea11d3e2ea886e824320f481d908b024203823a2c29716151c7e15581c48e3b0bdc2e990228e3309e40664717800643b442284748e270f2458c471189060e72383c3c90902195237cc4830ca91bce279810c8de30f243f346ef8902120c7414195832a00aa376c5810b1a10e2375c4fd004d1ba62ea875a8d47175435146e181fe0f540ea877700391afe3908be705cd1af625c83b487bb00f41ee46b58baa3a52351c5d91f311a5625c874f19451a4e82881d48ce31d54651466d890a0d6a32fc4830cb30f1c32ac39d103a192e25c83b28c8f175487884bc89fb042c08784fd00551916276849e8c5b16042c584d08c5301a403685432179189e18490b10b2e1342304c4a9077d181e610839c8c0b01a4575806e8c070fa401645ff8342069403444eb878e13aa2bdc327064a15ec1ba8327064a02ec03445f18dce1b322f0c5db10d917361c590c08b7f40e423945bd8bb212f22d7c3c9068516661538235038d165687888268afb0d54343457b80de119c0344577868a0c222bac1c715f6070a2b7c3450add15ce2c68cd9197915c6179826e8adf0d1c0e3455784da155606b80cc8aa71c8436c453190360e72294cb35154e035450945278eae09ba290c5211556034c50c452181b2035c501451d86a6064a28dc5d10b41142e12d80ba8a1315a421f4505a0861da445c44eb879234e2274c4cd070a1f5a273c2db0d71136617c8ff08983289403644a78d461932214c429077912961c584a38b420d6c40c90c6892f12dc1ad448f871643c2245c3c7073a207462a446f8df20e72226c5d51c5d112e1ce881d07650b7634782dc885312a41ad442587d20ef220dc4cd0779102e252858b09450ff63d5839c87bb0bc425e43db8d1e1a221e5c879194d0ebe14482e2870b184c346438385ee143481d43798896193a1b3c5db0baa39021b2c4b921e22be21afc03d13790d762e890d286b70e3c453434387162f02097c19b025d097612e8830868319545fb433d8ba20de219dc0410e890cc60cd836486370e445e843178716406a187c00f0ea505ae22d816a8237095408d42f1871a000a177c03315910bae2ee90828417175410542e78bba430a172c20f0e210b8e320907a85bb190454b42c5869a2172160c32b21f50af627b90f685030d5c674427f89f62162129c3911855094616e8876849b150444742118ce216ea0ebc48118aa12dc59441d587aa0e720dbc00b005202fc0cac2d9021d05de196853d0e0905b61c985a882d711741d24169884608a42b7411b88b202a4205811a82cf14742c0851a82cb1214439415d897e0eca0a9c2ab038d054612b823a829f0b54143414d83360b04854414b84b20d340df823a825f13ac16487a4825317647fe411da0063fdc5b6411b84aa18a208bc8530f65) (ReplayFast.packedGroup 6 0x155c4894b5b835e06c40ed821296930a9c11981c69227244c784462b8c56358a489c8af000a0e546b18a5b0c57175c7bf45578662173c1c5862a832f065c0cd80da86630cc42bf85db090612d425c835a896b1f0479b43318afe120c19884b90bb60d6a198c57f09061f0417a833112263e1a198c2f50bb6120c3e0800907162d245ad89f3066240942ab4331801227cc33587c1096a0cc414481c503be3dfa5adcb4916af1f047844b4987160a4c09845579e22175c4578d6a896b3e547888cc714d50cc6241827914ea155c57884b50fee1fbc3cb881910ca033c066839d0c9e14bc22783308aff0f7445a8e61167612e42ed83dd07160bd409885a1200612f41ad8291104a1e84421906f15d211f423d864b220611dc1e483c30a0e2d142bf90dd0ed205e40834b458e721cec3654b438782192a59dc7c11ce12bfe2e582670c6d2b5625b8ad487bb2bfc1c583dd156f175455b4b35896e11ca57fcaff0f823cf41c58afb149d2ca631e86a70cc12c7614b90aa853b00f414e453185e214c2585c5cf0b512c1e1c5836495ff00f42ed840e95f7176c7c446458c5a1912575c6fb0db92b962ec85db1f912b6e623802a958b099405d472f8aca1cba3e0c303107e3d0a0fec7c103f707f40fd8afe907f20fc5624ad98392402252ac273039240aa3e0c38b14aa416a080cecb017e3bca03ec293097611cc41e884521163fcc45287f900062e6c06f8b91037619e464d8cc1032e0cd4080807d04921ce482182770f812b5e1c58a3095ab16fc5f64ad389760a5c82d88410f3e407c070812519810e0e14b84bb07052b461c58fec95870a5c25d8a608c3f00244f346018c3e1802558c03720a5243e179890e94b3176452c4a638b12165c2698c60921f0a5448748bb8bb23f1a41fc83f15622b0c1818a630b9e002455b8fc1217221a445d4a6381a20c0c2e783950012001478d8ab71f8222bc7fa8a63217235d47d981c91f7e12045e34a958bb23a02541c5d91e3920fe5588ac315062a5441f8a370ff20c0c1c58acb21ea17645f68a9695973b1405f8eec952b2a0c5588ac31d0a22d42e780090b52176c5f68a950ff22ad2541cab115862a0c18185cf072a00240028f1b156e298c5578fc1115e42e40e48fb31aea346c7df4a83916a173c00485a90716176c5418a9494ab407c6358a8e917712ec239829314a9180e07f80de884b3b5c05f8ea881cf22ec21281ed01ce180a564c517001d2b0e5618ac586063ea2551c63d15452b0e0048ab10b9e16a43208303156d2b0601b8d96957b00dc6ec4ab188522ac255dc0391c552ae62ed8fb08d3f1d7c34f4ab78bb63f0a541c48115050c5e17b850d007a04b61c5831720b621043d7901f02592ad6240891695630c0c73f46078902181a557c395000a296a426c4911f59130e42684c2900f176c40341298bb204a2403c2f5100d14fe29f849e947302fc51c4aad8ff22aae17a826e955320640ea469f8d3e081a399c5650e652a9e14982971e512a8e353871d0cc614f424f4a959d0618fc7434a7388f229ca544c28901f129de28682f70f6300e40b187b120b5228e4518ca694e71a3c3324a55907a21147f987f903762bdc64d4a538716248a21ec5d108791b367908ef30f8e02fc76546478fc229da2ebca55192a0752181c5d70c8e0c0c366838b15123984491c5d5149d1fb676380bf1ddd1b8676180bf1dd50c0e3708005072a0c0c72b8a5b072a001453181d90c760e2c7408a650baa1fb47004913897616fc66043038dc2395c1ca800514c6077c0e488af122634f41818e7c92270e2c6aa89231e810c0e2e8838b07aa0c0a457cb0314e5155e24185568dc3244c0028395107e294c53181c903be07741c586e11f6a28dc21a8ae91c591b86241838b152a1b8421a88af1a6d2a562418ce314e628dc6bb879914ab03fc3708af70199294e489883f07163c7421a88af1c1510f6310843c947b18f438e48af95d228da41fc48319a91c76353866484c3056c13045d7952a175c32386cd916a120c1c58913146e335436680bf1dde10d45748e088d9b0e2c763843515d2381a2ebca950c8e28f452988af071628f452985d7022a059c73080090d9a3a1c740850d05ee40cc74287d7086a380443984811d0618f42d48611060e088c58e46cd947a392a2f8c83f14aa21122ebce610ba2400c2d0906f10863a1c2868ce505ee1c742f884790bae1b341398e831d0a1b9431e866694a728f41c58a530baa39840048e8105d640f47424a5394a6398254ec0091e920bac7a24a979f8e10d471a4a958c8e17541c584290f8e3982549c3c1167d2a261c58483150743c448b4a81844a3262538c6a70d09155e13c8556917707b41f48a810c05191e32388bb0baa296479f46478c8e2a0c2ea8a711e7d2a1e35381b1150b19940bb866295073e9c6688a6b1e2d2a0612885ca94ff077c53581c5035e06b45c4836f0b360df41438c7b014e0ac253bc7f706bd29ce5ce8d1303ba436c0e281af04ae0d34692830894e30e2c3e34a6f97120a1a536cff3213129ae61d81df035e31dc0d64a6984f22ee2533c4af0375004e692801294b7077c53146478c8e39ea3e3c7c714b504a601e8225195204a2323c5d50c8d299621a8237117e2e4a52fc2850361191e3238005072a0e2c436876d14be3c5c53181c903ba22ec5028d7094c7)) (q (ReplayFast.packedGroup 6 0x289408a830702ce0e2c7e1803d0a1a0bdc0968abf01b23fb2245ca7715a63f3a1c1ce35070638da03ed0f514ee01f21eec38b15ae00f43ad83958baa3c6a093c7f900f900e601c838b1f0e0bcc5168bda80730e541c581270072416c80f8a7721ea04540688f890c820bcc2de87b104e23e0c28082890bba1c8437186d90d1a1a1c19184f105fe134411a85630c39049e1ca838b1c4200f417983dd1f0617642de869f024d0f765c9828915a10e561c58a311e110c5e5ea87ab03a9078e2408a02824f17642de875f0f5104862348c7a820f041c1c5855702420d942418e84824300f408381210c7a0e2c0934121820e048401e867109020c5c6bc41218242078c144803d07161d643fb900a825b14344204121825a041c090838b0aae00f43748f2e82430e2c090412d820e0e2c096863d007a049e1b282f30eb211e43fb8ac70e39048e2418e56824312e414983950242049c09188d0872b0a4c25c905b108216fc5174317879222da096c107025a0e2c2408364825b0e2c58384831462396a083c10707160f72083c31709160e4c08385d7025a0e5485c45d78916041c247c38b21e22ad47e5412d807a0bcc096850d1f9d122e1c583dd020e3e1a0f1c1e303890c5e083838b07ba2b5c79041e189063a8a083c10703c20c5c320816d072b173c01e82f31a0d0c5e1c5848f146e28c472b41e199662b5c5358f08820f0c5c1c58f89007a000c03eca371d0d016e0f0807d0d72041c241839500b6175c0f0807d0dc2122c0804395820e0e5403e81e10bae016c2418005020207f452d8424820f078403e88b480b7016c03e81e10bae041c45a800905d60e2c3f686e1078e17643f541078012016c1759083155e01f40f085d7116a120c2e7838b06b6400c43787eb0f5a0eb43f68425044a180408345d78f82078403e84b48aff0a545c24527a1421edc3f341e183c2149c2418e608a4f149c01e81e100b6103c2ec8a9d05e212dc57c45278f823cdc0f0c38b1246016c0f085dd14b23ef20f0c5d7022a15fc060848300b61f04004908303c200f417985270be218ac2458fc08c5742e47db45f1a1723e122ebca53071600f42eb85cf15f9175e2eb800900b6420c35282f3007a15fc241862b0a4e12dc78f847313ce2a0c2f846a58afe120c56a8fc08baf0e2c49185d683c329ac0ef81e106ee06bc34ad0b9050d18ae8418f208b0f03f407c457f8716248c73f4505807a1d5c5f6447b9046209c80f8361a0c631c20fec4b703f9041e8038ff30fce2b640dc407f89022cb203ec3610906041c03e84b900fe002402d85cf194620f480388b91e82420c7a487c101a213541ca85870c86102c7fa8f0105660a645a743619cc201fe03e84b9119a0344282847b0906197c37c8695194619c41e2883d108a2d8c84588a50ff20d8414b8a7500fd11ee083805b0c5614142bf8e5701a23fd423d457f80fa041c02d857f0c5712040048e8313ce2a522bfc29303f619c2282c00900b6041c23ec5cf210511ee03e86591cf9041e03e84b91192041a03fc2970cf219dc13680e1058601fc28286a486c33c847fa8fb8820f01f425c88cd00b61aec1c5835b204e16843ad847d08f61e7c8208825220611dc35e864b0a9211241e4851310b6214c86e87691016041c1b0807f02f101f63e08f370f8215fc59d848300fa2d5c7c384bb052e11cc42287f904da09cc6598a6b160a18aa03ecb3b090615fc46687c1071601f47c3457f8d9a173c2bf46cd96760e2c3e384830f82244a2ebc7c11f0116fe3cf812501c1161e00490b91e8d15fe02d80092105155e25c829715a6048409381230fa23302090c4b9024211da1eec03d15a507f62c38473107a21147f987f904d6326a02dc3dd00b607f4198cecd017e3bd20fec05b1e9607f4198848310ee0f1c5b1805b1e463eec6778a6a8aab0f0434785ca8663016c74341fd8f82016c73c8483071607f42e783310f8e3c520fec05b0f8239e42418009071615540fe83311e2907f614981fc8aab0d6c2aa84bb04f23e944f98fa28aab21b41ad87150f221552198cccb115e29ac6b785d71f2d016e1ee833100b61ae213ac225059d016e17a8a4b0aae173c198857f09060f741c5805b0f321d7c3fc826f04e209cc13a82770512066c0d882090402086419c81c7084a086c3f5900306b621cc1e283c320de12c42818b45101d066e0cc819a84d709cc1358a668337066c06545578aae02fc52582f50bb615fc24183dd0716016c3af87f904de09c4139827905123bc40d781b103920824102803b1c123bb43668ed70b7e2e4c7758eef078e0cf2366c009036640cc4f986cc8aaf292c17a85db066215fc241838b00b61fe413782790fe6155c4658ec28fe70bd43fc826f04f2176c004838b20663b244f98eca8b7f00242df89f30fe612dc239883d108a401c3fc8aa504de09cc0d781ed03be352a3f9cc6d14d63b6a2dfced918d229aa2abc0090b7e27cc7fa8eaf096e11cc41e8845200e1fe4552826f0aae35122dfcc5314d63ab22c3c4b70b7e40a2167c2cf04e609bc3f887f31fe63fdc2c381b8859f06bc0d881c904120b3c0dc4a4b86620f743e084b48aaf09cc63244b594963af2198c57f090612d425c8b65066112d625a83310afe155c24184b916cb173c1ad4b638906328c42287f9107a3fcc5b0c29318dd155e2bf84830f82) (q (ReplayFast.packedGroup 6 0xe040d1896105d60e4400481b1035a127c465813d02760a1c36a8b2903de0fdc01442c5867601742c4837d06ee166c1c0836f12c20bac2ee8721072623240d6880f0c4e10ec17182c50c390cee00382eb12c10c060d281a113ba01344e642b58c1a1a3202ec05d09a60c0419d83fb101e234415a43fb87f60c042c4859b08760cec26989610b36177435f43fb8676017426988d1056a2584175839114b50cee1c0836f0b12166c18084390676090402e8b03187611c42cd83810c72165c1fd83910fb625fc4a88985082e17ec607447180ba2c0c26983010b12166c21c833b07020dbc1208c3b11a241c445b82090b52173c5ff8b9519862f744298d04867706940cf8377070211c404b430189a6017433b8393041206940d083770702322418082f505e633bc62e821719ba233402089d700d50c0602e84d30726234433b8c43067608642d485cf038e0a24644820906022b9c44548d18c82258233bc19f034628e426680f48677034433b830180ba0e4c269820906ee0e041b7800f0602085c66e833b11a223344ebc2eb07fe338c53f90b319ad19de1048ae703fe1f84466875889a7017433b8b030b2e16241be81a503420ddc1c0836f12c2232c021880f13ae0ac426981c5077a069c0ef86b714c6284431f8665042e0e840354a118b12165c269836f06fa0ac40cf81a3188614862908c89185209e46734a0397fe2f3450e8be893c312e425f8cfc93b72f3407f8c288cef1fac33b89d780ba2324246800a8cef258402e837d07020dbc1588677038e09044638c43191233ac6688ce7162a30a233bc8b71966310c644907100ba33ac14b84bf0cee1d32491c1df03810ad600382b48cef401c45286770d1e2c0c1d98bcd07820f345868cd690a7165c2c4859b07560f3421d83fb082d017602e87eb86ee0e043f542b5856a16a2420c69111111f6e4208c9e8a3332cc2118ce2856b16241bb85910702177410b8519114d017649181a5033e017449182b5196631d44eb8c4310a61f6c7f981bd05263222429c20910a60824573800f19ba0b7c85d49d7841206940cf81a1012a41dc10c841d13ae1f6c4298ae720c202fc09e49d7833e068c8038ff3076a06f42548a8892470ad445b820920e22ffc63a822320ca214e4298cdc856b0ad446547f586ee0e0410b804121890ad615a8ce307262584175837707021fac4b088c70b2e16241be81a506ee0e040d187f5110e4314269876b17060a1c0f781ae922706940cf8435012d233e0218094919716241bb859106de232a3fac3770702085a15ac37707021fd423882b517fd1fd615a838106de17cc11e81a5033e02545ff42b58b120ddc2c8836f12460ddc1c082b50fd7085c00285890b22010446742b58b12166c2f98073087e0ad41c986410fae0df41dd822720e20ddc1c085a90b9e085c86287eb18ea310c64482930fe90ad62cd85f3122631ec15a49618b120ddc2c8836f12470c0428a800e9227067c0d1848d01e60a24113807320e208242ec82030fb63fcc81b8c74891b16241bb859106de02fc46542b586de16242f98735044e166c039843f070208f41be819f03460ad42468a1115422c5c0698c42891b0df41b782b5034a067c2468ceb1a162c6a468c1a50342001403548cf8a2e0cea466c38f19a1232e17f8ac89193165c2c4819f03460e4c00480f301ea0aac26748b7871a32ca2a9c6410aa5105e0d2819f082d229e007837706de0c02429c5d5040521065e48bd7079232ea20bca9f082e278404089d6882f06940cf8416901f16240d2819f0b36025404b823708710cee2cb8589033e0ddc2cd836f001e0cec17f46c59036205c40c87f910f2168413786c50ca11fce12f81ee8fd70f941f181ee80af0b6402b410d89f204323e8c53b09411ede0d781b103b22caa3d8c56309a5094e12986b68f471c6c0e383530611112e1e3844a8ed31e4450547578f460eca38ec1af163e06c238dc1c504b2071a37cc26501791b060d3866689db13b429e83868a33010428c45518aa21b0438d88cf0de91ba61d2849e8a27148c236c80d10aa144a05cc46d01711b6612f90588d9b00dc3a64577859615da15bc2f3056e1ea235ac22d15c11a9611a8cae8d3f287c101452988122ac2290c5210a5119c6590856b208a071a315cf171e46143476b460b88be182c82646018b1614522f8c5f11e0a3c1c2428e548be317c46408e588be312442418f268baf135426984ef0775026604a88a7013102e613480b88b7f09b43f8900702b9154e2ee85528b2b0b5407b45578a6613b42ad8386891f088c1138f24820f0a4c08381fb0f8d122e1c6875887bb0e3c42043b1871a0ec212ec46904b90c6e2ed908e853b0c6c1d441cd8bb60a720e5c1cd039642221b2c5d91729041e3ad8a2f03f2258201cc38b0072041c2ca88b8820f0e2c01c8365090643c408386b509790e0e1c9901280fb06c452a81ac807301f401c436794ca29f4096c2670c7501f61ee8393071601f4096803d13b60d9c2ee90b9071601f401e8ad3091d0d9e5698fc6825b01f41c5803d025a122c1c1412d87160f7403e89db05e600f4039812d144a3f0a096c50d025a2c742548a97077d01f603e83dd071605044ed838b21e228dc7404307890639f217bc25f065a085a03ec38b00fa0e2c1ee82f706ce243217bc3dd022a03442448b49031e) (ReplayFast.packedGroup 6 0xe4c07681ed01ce1fec1f4c3e900550e661e38398876b417c1da401388ba11a4173400f801e004a216c00f0f6d105e00784ec874f003c2ab4387801e15da1c0c00f0e390df600787a286ef003c5ad436f801e29aa184c00f0f190c06007842c85ff003c87942c7801e0b1a162c00f187d084e0078212853b003c14e42ad801e0e9a0d2c00f163d068e00787628343003c3a3419f801e1d0209ac00f026905d600786ce81b3003c528405d801e1672026c00f070d012e0078308809312a441740118086060c802400f919606840d284170b22003c2cd8418801f012c5ff8be9001e012c00885970b12166c02e843b0a4e012428c8079009a0b1426b404d891a149c02680d5034a068417f400f97d2068c00781a50ed62f34007805d01b2068c0d2876b091a02844ed804d834a068c2fd804d0bed03660d1800f034a1dac0258be5178612340d281a300ba2fd407f85fe809733444658043034a067c0d082ad012a233409f82df00e61104246859b0702012c3ac8c8906de1fdc254830104e2203c11b80d901ae148431c817486df2334220800f000621145bf84728603232c02181a5033e06841568095027e0b7c453805d091a0e041b7823d0c12195c6428cc11991012e4658043034a067c04b841d08821e2c24640498342145c180804b00922932156c5890b3614041bb83ab1196010c0d2819f012e10e420e880f091a1104008859706fa0dbc4b084d1055a0b8c24e46098346003c0d2876b06fa0e0436a8521801e165c2c883e30dd211c21bbc377088341c4220905c86ef1afc659800f091a06940d1876b13b612a41de83c106ee068c00781a50ed6148446e874d0ede00645e645219196010c02e804117d2068c00781a50ed6166c2c886b70346012402388f314050dde25485890b361b4c304843f0d061e243d78611001e0e44246801106fa067c1bb836f034625844df828705d60ac429047af80220df41b781c7058a0ac23c4c05d0346003c0d2876b06fa0e0436ac1ef03591b4e48988cd0eb223348738ce282eb067c0d18a0d034a067c0d189c3034227dc4658115001e017450083bd008e0c640ba852b0a5e28241d08a068d7f1b4c220905d0d7d1b4e83886bf87ba334235bc4190bed110601f84408d072e0c00746778baa289a32bc00f07220baa007c59b0b2210540074627844640745b645ff8bf617dc024804d809a27122fbc1a50342068c2fd89f900962702007c00f193d01c62418472801f01c42fb800f081233722fbc04520b9003e246805d0bf6149c06a80d3071633440078c888a4f17dc29345fb8342068c4fe81a50346283c02389c68bef06940cf81a10bee28d402389d88bef06940cf81a1009a012c4e44527834a067c0d08a99145201244e94517834a06844f68b09008e29e2038c1a5034201740388be889a712e41ee449d93c2195a246c0111885110602e85fe882f017484e43fb8c821a221fcc5d10a4d0fde1ff83a486e30e3419dc94b03710bfe4e789df009a27ba095c12b0f5e406a008c0111911090e31b85c882d322743f840f5871a227a064c7750035004607a80c919f6165c1be83770b2212841438c2d04f20bfc07a80bf0b2203242cb84a1033e166c0d180f3051200444f584d281eb123407a83711851003e1ee87590a021fdc51d800e81eb339c064c0c90756232c05f849d12c2067c0d188cb017e03cc07a867f09520a2484380c90756090c63c83fb17a60cec1c882eb18f2068c0cf80bf01ea12a40798289034a0e041b78cf9047a05a44678c048487067c0d180bf01e603d434184a90512421c1d585890b3616441c08627000e010402182eb087618dc20c824307820fdc59883a887ef0eac2cb859b07f20fdc63a4243834a068c0568029074a1f6c2cd83810c720df40f7836f0486105c5fc8c0f1786301c22081cf15da17dc57740c9891a032224ec5970b12067c0d18c90819332cc06485fb193e33440cf81a301e603d42548289019217ec6148483093a11cc13988450ff209c416f800f0b12164428b87f50361189e0cf81a10c4d17ee46589eb0bf5189e09d813d05be1e222fdc59b0b22134e20c83a88193068c0cf80f5095203cc14487dd0cee032466885970b120df41bb859b0b2211e424f849d08e609cc42287f904e20b7c00788cb13d605cc4b0863f137e1b4c2ee8663087e1b7c35b449d833e068c07980f501d30a242548a60819333440648c2501d2232a238c3e3214d03a661c837706fa0a1c0cf81a3017e1f7407980f50cee0a242548c3d033e068407484770a0204f43f581b081d320f4452882f1862077c0d740c999a2067c0d188cb017e03a413c8cc7110e0e4c3ee8bf101e603d4581828909522f7c0648473108a1fe413882df001e140457383dc819306940d081a3018e03244e080a101ca304a074c0bf19a20e3c0cf81a1034603cc07a8289095209b43fb884308ee1404074813c86e3067c0d180f306e203d217fcc6303420ddc1b781a305fe0bcc50a8b39018a295a008cca50b2e0df40d283770b22068c67d849d185a0a1c578827909221fdc4f28a1710320e741e0801100522f4a1fdc19f034603cc07a8289055612a42668c7919720fde0d281a3004e00a40e483c101c50cee65c800d0b2e166c1fc8ca50792038c0e481cf0b9633ca162c2c5067601742cb837d034a067c0d083770b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ee241897a80ab124402a4a1fa1b20b92007c00f02a128760e785b88b3b0eec1df84c90b39285e85b821704c6186250ac223026515ee002804b0af60dda508c1d903b6012a507c1d903b60ddc4b8c285009501ae057806a8fa32cfc07f83c11836037a37bc739183a25c2228c4510ded1bfe31f86fd0cc5143685387d107490e1628686b882af2b8c1de83bf13d20e4c31e89f3070a18341508685050a1aa40ab8c610dfe126c3334a0d8c962dcc6514a09871e3d8a1bcc48106f222f243fc87f0b751fa625487e8809322940244a078062122a501c4a90ea11d5625b84850ea9038625c80e09403099c64944878e8e42da1e2c487078a0e7239dc73b0e7a19324fec39309a127e61dd888c8b2f0b4c2cb49f780ca309a05bc467016d27be27784d0867700ec111833a93db00dc3ad4385838e0e141df49eb871616f2276c4ed01bd1c5e24287168fbf073c85a46a1838a071c0e482190d411c5e1c78716839b0be40e687df0d9527963cb8a0a93c300ec70848d987c22362051c5d10145143679f850d1e951a861ae8a45067918962dd85b90e7a1a843128bbc93bf2a6c64683ba93bb12a45d349db8baa3d9a4ecc5d51eb1275e2ed8f6e87b712a41ed47c3a0b61e54505462f80764122314c2f50f85171657f85c489ef198c33384f720d1171e34890a3105d08461e681cf10d6084212dc62f0b8d095e12b825b0c51275687483e50d3e274e3c683ba8d3f05ac5cb45518baa1a7a189c3130aa10d9601d836492530e3c494473f8c861cfa3c4c4850f1100462c280108d270e2c34949cf871a409a465c5851195170e1c6851a89c328e42e1408d8ad6023206bc4e101ad273631e8a70939300242d449c7886a0eea4e2c5d91501270e353863d0cc20ca451e446b8d121594343402388d6008c56248418096084c0f381ac8adb0f340e7856d16a114a61c585288eab0e3c3aa40ad874a210405686a70b0a2bfa4e0c88d074d26fe01e8eea92ff1a34343862d111a159c4b0c4f10099254601b8d9e92970d4c1a680f29227158c2b2861c91e7089470548d18ac6159430a48cf88be1872466c72116dd232e2c9888d0552133a2abc5630aae0132217c097086e10ba44cc4c500991cfe44c848509223cca224c54f08911bde296873f0bc642b437b414d829a232c25d84bf1e15232e7d784b91e25232611182271e59202e1c78fae889313741d684490987130c405442f885e013244fc355068e1b6a2b0c5350ab60132128c4ff04a203ec2b0804c8c2717445dd44f987e2429c27c80288b87106c3eb84cd0556054c38f80fb0b860d4c3458613113d0a8615382a1009522de31083c1153624f419e402f8f0e30341f980ed18ca07b4032802f114f0b5463f4099807e02bc04c415d897e03fc1e68b2502b9227e3eb84cd07f62d74345449d87c612721fbc3c107ed227644e8e4f1d72120c767489d913a39342488eb6913b12142408e488c03160c300408d8726023421d48999cc639942408e5c911b16142c984d091170f1c58c487b871e21b2399c22906b91c6e344868706961cca18fc31f0ade1c6c43d412b88aa2d1a01ac035025521ee692804a90a7168c332484787be0132420d0a7015a119417f480f8dca410480f85dd0c821c842a986db0a020b7c4468474893b0ef41dd849d0f191ec61de87b1077514762b580930a391e4e3b787928fd31fa4344408f88c2023a3cdc76d0f35200e2ea8d748ff72d2438d804a8feb0d141a7813a8fd708d45488351038d16fe14b85be8383076c15081c08efb1a4425f82970ef91f7621183f88fb70f1c62a47b78886226c3a847af86d20a1a3c0c38d078e227a36bc03d13a918de2c99090866b00cc05087810e990aee2d183bf0d1a15a41a5860d0dad040e4f38636815302a486f833481af0aec06b81028f4f0d1c0d24387863e0e1a3d1c38f0e991e362b181a0859b0d140d881af059a06923aac75508e51e2e1d08a7a8f1309e45248c9a8ed709b43b187f108f21dbc54990a68ec709b43d38a0a8e8f0da41ba823a8e8b0c0c1c14741836206b413981c914162dcc59f450b88122d52047c08f0a1507be12c823b06d607ba39cc69121091c7614a8bd48c631c842ee82e717d618c464946e987760efc1f084c900991b561dd83bd08b60ab2369c87b18c115b683e801c827b04f42b681428d9f0bd47e746c9852a210235fc0410d6f17546ed4683878e0f546b2464f88aa193a32bc61d077e1c24608418f86ae063a31cc7210bba185a010c0210221184639c830d0d9230da304c36906ea09022ffd0b704ae0da412045fb86aa1cc22fbc4ef009917be13385c1173d155e2628438866b0cd40bc44e389c6155a2b6c3490325063e2b6818e8b3b118c026406b807e211c195806a8b3719ec5bd450f8a4a1bd4401850e891f123c7064597863e0d1c0254591917e071a2c4c6210ba22ebc2f7887510f915de0e181c5035e06b4297c34d001d05be1c6816f18a913ee23086f8862b1d14660415789f61174026414d9d4e3abc25b8eaa81870c54061852f02ae307c83a814c8aaf192416186a080db116c03644478a92111c21345278a4e371c1798db68a4f0be417a8db08a27152422385128a430d443424519877e43bc2ae804c8a2f00dc6dc44ed8fe220f457940a38c42028c43744d78c82177444c449d88b612361f583a48883) (ReplayFast.packedGroup 6 0x23ba05dc38b071e0e347be8a090dbe02ec2318111077d02ee1c58a09071e0e347be86df07720ca4266838f1f4e0e2c504838d1efa04442328bfb01750ca61c58a09071e0e347be86df077227e4088431d88c60ee2126c24d0e0a0ca40d84265998a05561928216823f241448585f911e9045e4dd895f0bf226c2082c31d0a4a047c082811702a904461068243076e0e845cc83c100ae017c1c782650fae143c2a08d711f4e3ec47d48ec105b224fc08886e71f590b660e785771e2d099616c8243076e0e8402f838f083204dc7d38fb11f523ebc2a08c35017617ec2d18265148e1ac2132c38f132a09947d642d984860edc1d08b9909de017c1c784131ae23e9c7d78495009a16742b28ec111120b643198c9317d60dd4382899485b30e2405d82d90c2912561c78faf1f52017c7d88fa70e023eb4358826484871e3412144178bc6251212fc25f11810dce0b98ee086830c045cb804c85cf04dc1d442c788220e92132c6e70d2226e2086c6030f362cfa02bc38f071628241c68f7d093a0e2c504838d071e3df47d380571f5e043427783b707be0f940968d7104ca02ec163849b05fe39ec59b86e90aca3b0430d888901fe33c4483890b0cde23ea163c38f1f4e015c1c68f7d021a04b405d8265071628241f28d7107be0edc2778faf00be0e2416386e9009a3b04468888905b3214c1a08994858f0e2c5048581075215042fd899521ca094a05dc38f1f5e3ea402f80bb1f6109961c7838b1412015c7d78fa71f52017c7d88fad0d621b9c34889b90e0214f4173410d821a090e1c7838d07763df2086c38f071628241c68f7d0ac6049205dcfab0e5e188438589b480af0e2c504838d071e3df4263805707ca049202bc38d071e3df4266810d1d823e9c7d481c91ae202ec12189c71cf6015c7d589df01fe1582121c38b14120e3c1c68f7d099a3b0426383c107be0bfc28783a9022318f42a086610d1e16ec4408775167e39ea05dc38f1ae20e347be84c70716282405d8111144e04941ef82ff15ba143a092c69f034102ee132869f017504461c6838f1efa13341c78ec11cf6015c46e410d80be0e341c78f7d099a131427381251f523ec47d686e71f4e04347d589df0c4226c44d987010e061634194824312cd04361c58a09192e0e341c78f7d071628245fd850f098a139c7d4805f1f623eb4373810d136226e42a0870313220cb42f38946821b0e341c78f7d071628245fd850f00be133426384c509ce04947d48fb11f5a1b9c7608fa719a6333c34d824305b20edc1f281111ae20b1c23c810c858f147c16382e78a820ea2163c38b071e26cc4d4899d12d2242431181a701fe252424a85e72126264c40682c70a9226ba16cc38d071e3df41c58a0917f6274a121c38d071e3df42878fa900be3ec4373864904860b642d689b30a7a268a16cc9870a7a2602121c38d071e3df42668ec1098e0e2c50483e5022235c4086c10d11fa105c4844125871e3ea47d88fad0dce3b047d3838b14120e347be837b06e60b643818909137218ec4d985ad130e0f946b8810d81fe39ea02fc10d071e3eb4106812504860e2c504805f17f613242c281c909520ab42ee8fa717d60b9c1dd87091f5e0f04339869110fd16162bb8124899342bc5ec82670385017e106838b14121a7c106805f099a0e2c50489d5071e35c476082431f4e3ea47d58621041a277c73d86f301fe2412121c36f024b0e2c504820d04860f8c09289d284870e3c2648faf041a090c2ee81251e2e0e2c504810d1f5a3e9c1568beb0aca3cfc0d083c107ca1b246b844c984860e241754243824a161402fc38b14120834086805f09920f8c5bd837b05b6090a02fc38f1f5e3eac7d4810d1f5a3e9c358863300bd16161c78fab024a0e3c1c58a09041a16147d382ad0dbd16161c7820d0aa2131c0928f17071628247d4862103420f041f288051ae115461c782251e2d04962c9858d07162824106810d094204922a2cbfb0099143e263889889930f8c2e242cf87da0132106c38f071a3df2103c5dd16ed0436086838f071628241c68f7d0aca18fc1c485a90da2081c17f8a2f1451081e4ca90e50cf612744f84125972e0f7c604410d821a0e2c5d88a08821b0e3c1c68f7d0716043481f8a08821b0e2c1c78f63059e190c35d812505be04341ff85630ab615142c2838f1f523eac10386df1f4d081e000838f0b3e16ac3108633136a266c4d685fd040e15443ec820d110a143c2f5410d8992158c4b9838f1f523eac7608d71075204341dd8e7b0dbe2a6c07f8fa70ac318844824125859e13242b385630ab6131c31f86bb071e3ea46678cd31f563ebc76083bb0dbe0f9454d8fa71ae21884444897d133624b44d689b1024a1a5c289898f071e3b047d58fa9093a0eec7d389df11120e843108665136226d44cd866f0bfa25bc1418c4b12b90b3e1678381145228bc026856115d528be22d8b9694530ea417f83df07490e061c58a08859f0e3c7d583811e2e0b7c1c7859f044a0b3c79f43818ade15dc0ed8a11050a0e02444c38f1f4e0f0434788a920d20b6c0e28f170532222246ec0ff11b9289e1c78dd71ae202847154a2585b206ba50fc35b16e605ba2e1c5c30846433250bc28112fd17063019055174d04b62e0812c8e6306b45c48a168c33102450f45fb97d617ec398861906da324a416c2f51059)) (q (ReplayFast.packedGroup 6 0x1a24144839d102a206c7f987f918dd0e9e1c5863d07473ba40b685cf09490e862668b8718c213fc344438d8002194a1c5c30d1dd1072e7718d4f1dae3ba47798edd052a072c778848103ae3b941c580011dd207ec4de41cb9dae353c0e5838d1dca0a54774805b0c7e0e3e77a83930002230c40387f71c121d6480986d683970e34772816d0b9e072a1c6cee9096e0f24596830d8906394a0e5c0010c860a547748c5b18be1c54810886f061a3fcc68181bd07160ccc24181ca871700042518ee883af0f240eb43898baa3bb21c0c2251ddd0cfe14a874d0eb22c447f987f704d640a218ed06700050c6e00090d70e250c6607e80f682d305a413642f980021c5212ec1df12461a9c2e5825d014d0b6607f856c85a3401c7f983b320f206ea167c0010c9d04c60008130853b173c3e342698bb63bd2133c37f1ca5093e18d8ef484870f5440e420d84521f720f7c3f1059d073611380010c5d06560dd87cd0eea1e843e8418383760f1c1fe4029832a00a2099c29505263b2a08fc55b12c1045e2ad85f681b3060c04b40bd800241aa05bc593021d027e2b1804c810f08947e34085876a06ea03bc45f0c2d017602e82f505e63bea02ecf5305f23b7a02bc5d900a700043ad4051800242cc1fb833c808f22bc6ad40238d0a0b443464001808e0e2c1c7838d1efa282402e83a50002015c011887101b100061c7838b14120e347be804700a20e941f28d7107823e9c02e809f00a600042cf81ad05b2082400d82031fee1dc202ec05d071e0e2c504838d1efa014c02380010b3e3ea40288fa7074a0f041f28d7100ee3c5c099881d0f923eac7fb88710406015c10481ac80ef011c1c58a0900a202141c7838d1efa15dc53280d880a30e3c1c58a09071a01447be405d871e0e2c504838d1efa011c715805d100235c403b8bcb1f4d01de1c7859f05b206b42bb82090c4e3c5a02ec38f071628241c68f7d00ae02dc5c183df151a0e3c1c68f7d0716282402b90e91ae202dc1e081c91c56047c7d48077077e107408b805d144d01de023838f071a3df41c58a0900ae2e0c87481c91c56014c2cf8f1703de189c05e895280bb0e2c504804707520e3c7d4838d1efa015c5c18fa7016e0f7c1df808703b610c411a805d042614f403b411f871e03667d5838f071a3df41c58a0900ae2e0c7d380b707820724029859f1f5203645d7887d077e1eb451f411780a61dfc38740b7871e0e3405b8f7c8223133407d40bd8bce257203bc04700ee02f42f285e9131d02f602389930bce26ca029c053041901de0238949082e2502029c381008e25cc1c080bd00ee40bc029838f01b23e9c6b882d9127903661c781171f4d01de02b8111077a08640e383bf07022e0c87480bd00a617cc1c7807708663e9c6b88b371cf603641a8873502a63b0407f8905022f18847d440d9871e011c1c0805721d235c40888b831f4e0efc1de83e100ee0c0410c81c7017a014c59b8e7b023e03fc7608153101641a408b86910752126c7d64077822208640e38057077a0efc877838107c201dc1c78e2a80ef014c2f980731642008c66c80d9039a17e44788077125d073605e88ef00ee24b20bbc22711e5046604a856b087102f61c08047074a0e0402985f3017a0f8c54d41118aa2014a05ec053017a0e341128f08817b27d41c0804700a617cc2f783a480a70e2c1c780531ec5026e04e809b007e09a405e8d150c75017e2c085830941014e106805f043201441de83df02220e3c7d588711c56014c043c38f008e43a46b883bf0386071c21881c9051239ec79f83a908f20bfc7d6827915e21d8c3f88ec110d622940a985c71f5d017e02389730432015c0e1805f00a204440438047071e167c08c8177076e3eac7d48fb11e2e35c430d81cf0e1224f449a893b126e088c2f185e70a46111c2a481cd106e2154288417780ae070c02f80510222011c1c78fa91e2e35c40e7893d126a178c2f3893f126205dc1d1411982320f7c0bac3a7053904662ad805f008e0e8c299851482230e3c7d340b780ae0ef2043c051008e021661a83a480a7088c78b40519796011e1c7838d1efa011c1c081111705011e088838f071a3df41c090e907020e3c7d3805100a602142098fa9039204441c780471c560e347be8381077a0efc1e0805d00461074218856b1f562ebc310887d11de24b43d68077143102161c783811f52104c6b88111071a3df402382d9127a18847d583bd077e10c402e4053871e35c47d3831d008e38ac8578bd90992099c78b82d9044624ca028c38f1ae23e9c02380b7144e014c500805080a70e3c1214051808e02dc0888a2711ce0e041c483a111c6136c1e088ef071e375c6b88fa71c56334c667838d1efa0ffc1c580010392006c02987710eea093c3bd8783110201442dd852b06320efc20e8175010a021c475854d067e0464288885b10ae2044424869d09250e261c78111071a0ef47be431d82220e3c1c68f7d08b60c72088c38f071a3df41c0804700ae0444208846508ce40bc4008fa71ae2289c121c2d911bd04461c0811107c6090a194c9fb028502ee29a8414808f02ec22d838b071e0e347be8a09008e090c1de4047871e02ec1c68f7d086a3eac1c58a0908b60ffc1f083e507c60c046b88fa70826150c7d486331bae188448d804703920b62023c621078222dc2c484fb008e) (ReplayFast.packedGroup 6 0x7f477887390782081636a83a483fb3bcc7748edd03fa3a9425d829700023a9403d81f3115e353c1c88e530182419c59141fd80f607cc2bb81df1dba076c12981fd05120a945088a0f050a36cc0d886ff0412093a0fec00100f615dc0ef8eeb038e086425e875f1dda1a8477786a5141e0b946d941f39dc60004774807b115e353c0f98eeb07aa21b480c830d073907ce1b7807a82d31da441d4103896e287a07bc2a1009615f40e340a3896e2a9203dc269000205a477a80a31dae03dc0fe807b06323b944e7901f097a41ac3af8219020607a41118e0903e606c41048edd0f8e0bd4752820500621b5c05782130403061c04a41f384e62aac76e410380f603dc0fe83191dca05a40818ef482d3000407b81fd01463b5c1c882eb1a3a3bba051c0a31dea03dc0e481fd00f60c6477281039dba273c80f82f50401028e00080f7039206bc13981ad1dd207f403d83191dca394c1c886bb05d63bbc0818eeb01463bc42428165204e16841ad82cf0a8e21e441284df0b6619443f38525083e25e2051c00101ee07f403d81c9035a0e4417581031dd63bbc10481af04e63b5c77483191dca19ac3218edd1dda188487090b3139e1c5444283ff203e06d414785ed166609bc051852d0625040e3c383f318fa172203dc0011dd2394c76b8d4f02063bb403d8eeb02d23bd443d90270b420e34835875b0eda1e444318865203e20940f98eef04ee3bc424286e7043d09de00081fd06723ba46a78eed1dd63b5c72980f70cd60e4462d8643067607dc7048edd053a0a2c1378ea504ee290c77283cd076612ac3124201835e09cc1378edc83e700047768e5303fa03dc028833d04120f041e687411dca106c7524169800207f407b839105d63bbc6a781031dda01ec7758ed700a241ac0f9875a80f7353c081816900f608047788001020605a477a8eed0dce394c7748485204e21e410fc65104f23b72100c0011dea07f4729863d18661a9c5438273050a3b7417a826f0fe21fdc84587590dae210439589cd0d0e12a414482a90c063a9203dc0011dd2353c08181691dea16ac7768ed71ca6316c777807b04023bc424286e70f7a0e34835835b10f2087c328864d04fa4322100ced71dd207f407b863d0d4e2a1c05681a707de0f8c1f58edd1dca01f4144868908d612a417f804d16661504594416980023bb476b80f703fa0e441758eef067e42d2081ced70392073c77581031dea01ee0008eed01ee06b410481af04e605a4778845500f505a60fe80f7035e09cc5c481ad0c7a30bc05386a71dba098c2e5804b07820f8c090872b1dca273434384a9051205a2081c00103fa3b5c0e78eeb01ee07240d68209035e09cc7298ee907220bac1bc8eef1dda040c778848521ce1ef43ff835b10e6400c3cb8879006e151c7fb80cf0ca20414100410387220bac05380ad08d2098c081426981ee07f41c885d91dde0bac134437981ee07f41c88ed705d60e0203dc00100f61b9c1ff8b7f0ca10c661f28318864b12e41498a60820f000408342d989720b6218cc3bd0d3e131c0d041fd83fa03dc7748ed71de63b740e58ee507ca306c0fe80f71dd23b5c7798edd03963b945cc8479052a29842398273107a06bc7f987a4862f2cf462a41fd9dd23bcc76b80f718b6317c6a781fd1de23b7414a81cb1dca0c5c775871d039e1b2434887cd0f8a1f2c1c683c107ae0f64421886310ca407c40f8131214e403c814882f0cea11e42fa8337096611d4326852516b1072e23d81ca862f127407b41fd81ee3b5c6a78ee91dba07f4775871d039e1f3441281cb1dca3bb40fe8eeb1dae03dc14a807d041201440988eef118e3bd20fec0f71dae3ba40fe81c91a061f3441281cb093a3b920fec0f71dae3ba40d7827319361fc480381cb1dca0f8c238865d0b95072e0fe818396e6315207bced71dd2316c62f8ee300b6072c18c8e5309063b7418b8ee501ee3bc413c907f1d4a01fc775888b0896206c25484ab0f320de43bc871880ff016c0768c6503da0c9403f828709520b2c2ca40f7862e3b94774848300b60e2c775865f078e112c1ce8ea50952205440d886b0f321fe407b828918d6060a07bc63d01ee1a2407e868f0b6203321c5c63d1dd203b463281ed0d4e30cc19280a70b96098c1e0804b0caa2cb475284a905521a2218bc0011dd2016c1c9800b0062000c51b407f862e01fa1bcc00109020f1c38a826d0fe21fdc3f790071032210c43287e7073211d465386c30a250cfe7f9874e853b000414e89f286333bcc7748ed71dc60c647728edd061a07f218ccedd07263ba402d800b00623bcc05cc001067d02260f68d150882308c1f4808901710c5e2aa837883973b8c76b8ee91a9e072c76e838b1de212041c78eeb062e0a241498ea506320e84772438f9dd212046a7805b071e3b9438383c9165a3a9439b84a9102a206c7f987f9074e0e8c1448c6e874f00043208ef50d8a09e472943a38d121ab4357811301ed0e3e774848100b60e841d18641071d0e86774848100b60a241498ea5170e245c07e87990e32394a1c5cee91dba072c7718d4f1dae0e9c77583a11dca0e2c18b865905123a9418cc1cf07aa3ba402d81d5165a2054254876f063200721d0cd4f1dc60e9c77581cf0c7a3ba402d839313e6173c1c6828905260e8475243a78c7a3ba4353838b074e3b941e48b2d0952))) (q (q (ReplayFast.packedGroup 6 0x4ac3da800b008622bc7058e571e06022418e8a36824f121409340899ec63c5c6eb80891a260f04107c2190c323ea2095c83f0b09049e13c812a811302241dd402588361c7c1558025170d022668981dd15b501264ea80490cde13ba024c4ef0b52012409380890cea2ada044c089041e17542ec83151f82243c5f687f7108622f4254887108990c567da8fc70f123a02093c5cf0726049c33a89f30629049e2ed820f0d2217947e7812717d91a461078fcb17da1fe451b8e828ceb190432445e5918e19da024c39313ae17647b482eb118e02247b68f6b1eca0a544878bed1c2e1fc402488708b5313bc2e7820f0726161417985a90bca120445786750c8202247908f190d221a7413c8e568d3b2b7c13745e58b9e0e4c2d488af0cea18fc78f4585915e3c0a18ac5db1f99083e4ea869b062a3c5c79f8f63107e3ea41338ff707560bcc3d487e3041e179471543159e7e161418a869b8baa3ea218ac89715760c522c2cfab0bb23eac79f858507323cfa2c2cf170b0a099a1b0c7f906c11a5e14487508d17145c02946758bb63c8a075c0eb04f919ce0e780bc8ce3014c2ed8f4a8cdf17547a1465f8bb63f3a32ec2f300f519662ea8ec48cab08243a0465383ca06b218ac2f30629193e01b8daa87c707241e08318862b0f8c0fe41918e160c520c5c19103160d3c346464d8bb60444073464987262c2a251c5d1094518ce2ed80528c5f10c46df44df8bb6137a0e6c2f503990c0e70b83031c5d18a605a8028858f0f7c1634627832603c41b4837c8c4b0a541c6c38d15ee0be2311c111074f1f343f089c484ff0ef413f8684867b0cf457b83a68c2306bc3f981b08a3f147c57b8d028bfb04745a6833a8bf706bc36c81b0885b03fc21645f9956e014a2fbcaa904b917d60e381c305120724000454b8ad2183421f40e78fee1f8417a89b68113039c1c9808900150cde19b854a8a8318f4543425786ea095a126c5410499165e12c8596811b118404642758bb209d22a5c54b0c21094608f8250862738146ff83131a650fe61e383f88bdf42d46398bae89db208c803879f09d917ae254828901c517a607f80168bcf28143b682a48bcb3df41c18dd6823305ac08c45e39d0a0bac74045d781ca175a2f0c0af0dd5172e01e807a8b93010c4f145c79ce620fc73545c18cee014a090d0010242029a2dec4fb1e6902460e480908b6708c402545b18baa39fa2d6c2eb1af5168e6b682eb1ad116567ab85951b95111e01d84470afd1686227846c8b3f0e44409459d90ca09a22cac041213d163e6c182eb1b0d16262ee8721119e18e22c2cff7129d15b62b189fc8acb0aa4171456188be10ea2afccb705491556536824e8aa3175413e4549806e364a2a1c3cd1439119e10784668a7b1754107811c8a57073c28242dd85ba16ea292c16101f1147e14a83e88833108c20c418383062cd228dc7d500a514462e8827c8a0b08942ec80bc89f7175402943a3863a0e8a277c03d00a513a608887e0882f0a5420b44e7852e0be2251c4a307f9137e17a83e3026112f614b81fc83ab120c0ea412d938e29940968a7c87c72a2c1f144a385120be2250c39113e512567f990070e4217740dd81b905120864171889b0c39124e018805288e30e4431e85a921361c8c36882ff0cc111a62af802288cf09f43af882888cb044441844638ebe09f222ad01904d1111e08887cc8003000437b412b800204aa220c00121a110c600089ec885b00043a4441f8002178219dc001067510660008732882f00044ff43fd80021a821fbc0010f8500d6000803487e3000428d433580020cd21f5c0010e710fa60008b1087c700047fc43db80021b321ebc0010b1d0ed60008504874f000451943a3800216f21d0c001149d0e66000890c823b000408e438f80021f1a094c00102510e2e0008806871300043ff436580020d921bfc00106fd0e0600090f486f30004873435d8002438219fc00106b90cf60008a8e863b0004574431980020cf209cc00102710c4e0008b22861b00043a642a58002413a14ec00120350a2e000905a84fb000425e42778002409a134c00110d9099e000900284bb00042d0424f800221ba001c0010005018e0008062843f000481241fd800240820f9c0012065054e0e7838c822300043ac409187822d4a03dc38900f607f44578d4f1dd2024477281111de2054c14482ab1d4a12e42e08e5282a700040888ef101223b9403d81fd115e353c76e81530392077c77583cd204e21b42d0880910c620942dd8b510d1e12a434583fb0e123bd477686e705ea1b2a0a9c1c500f504460488ee500f607f44578d4f1dd218f457a811105560a9c752815303be28447758285079a06c4216887708f21b020a9c00102223b741448921035d044600081fd0c7a0244772807b03e622bc6a781111dd60f340a981c910da168443188250b760f6c5a8415380020244772807b03e607f44578d4f02223bac1e68af51dd21c7c5c48ea50ff6192c3bb8e08822318f41c8825c812300040488ef102220a241338edc8223000403d81f30aee077c77581fd0722071c10c8edd1dda1a8477782eb17263bd43148e088123000403d81f303fa0e4431e8091097a030418e409194720aac0a987d70222002c27480910ce107f677981fd1dca3ba408181f283fb000477981f300f615dc0e481df1dd6) (ReplayFast.packedGroup 6 0x13ea15ac3930c7a27cc3eb84cd056a177a218c657156e0e4c2188595066a172c24e80e51bb21b5c6d545958ec604442ca4207840e16ce337862e840f1d4c103877e89f7186c11c85b2840f18fc2768111074e13ec1038fbc8eff1d4c55b875b80a613b61c88037066a172c6e88d9d1bae03946d58229852612e4276877f04511d4e02b865f8fb61d6a32bc9d70fb6014a2cac7f70fc20cf41c8835f0bfa039c6db8d9b01ca36ba250c5cf0942197a152c85d1bad015e1528657100e0a942ca8d631a5634f402b86bb1006120c277825d0b9a21cc1ad8ab30f2e113c26e8547080e066c5e7846c80af015c69646579a5234ec6ab84830a523562303cd2b006e18cc6be42a5854a36fc2ca8807054a195c01b800300a6211440d87531e7e231c3038f468caf36f401b80030aa23cea152c807054a195c40585cb066a041c6d5839301c9202e1c986bb02221f343fb837900a61fcc3a74657806e015c08887cd0fee195c02987f30cea22ea32bc0370006206c42283930bba231c1758607006e044445587cd1f960a5422381bd0432195c21a8e3280af00dc02b803702221fdc3e6839305d6014c1e9c7f31f5d0a962ca8dd1100e16547388f7d006e0a943c880031036211435d848321c611cc0cd8547020e25ec1ce8cb50806101c1e984c3076a11b2403c595100e37446ce87630852375a403c595100a201c21888098bb63a1a403c037000610c451b8ab8900b2bec2184681883e124434048018fee1f345098f3f05d631c47d747f3852a40a40fc81bc8b2b16544018595112234aa2cac5950d361fca2cac5950baa0f242d88483073a206c3cc8dda8fff115428547f39122375a2cac3c90a7a16546ce47ef807a11923f1c4830a610ca624180370f320a2c23288450f2a0b7c19490e28fbb06b45c48171004d1f6e01b8dca8fb30724282455b866a014a29cc359028a04ec396853888d3160c2ad84688a0f141c28184c2841b38441068f448fab0bac7ec44af895e0cea3e8c0e51d791f2e3ef8f448f93221c03d47c78bfa38aa3e2c03b1c0d1f0e018909e8f7b00ec01b8d948f53084c0d6457f8afe0cec7dc81cf1af51e967e084471c5d1b961da8fc08ba317541d042dd8ba20d743108863110a0b720a5c14b05c7190446642dd8bda16dc372868f0cc5038e1e3872101c60a24171868709521a3c5668b5e81c706ec07187c50952218c16e479b9c7a3b443db8ef68c7318e42c4886688f711ec3ed4799806e0bc2011c7210c82162430e86370876158c0114487835e06b40aa848704c618e2100c2390401188e01b86228f1f0e3c75a478d9c56120470b47878f0e38423c5c0371bad1e2634d81cb0e0d1e1e33785fc8edb38ac175876c8f0738ac3b6c1cb1c69157e0e4855e875b38dc1d68fc28a8b23644f485448683122446c83408e93039403d471d8fca01ea364c5fd1c211b0e01d8e2e8b0f086411c823100962e240e480bc831b0bd40c6452585ea09d21fbcf37071e3af21d6cf891f7610647e442298f9a1fdc5b042239f8a3e146bc8ddf04521d2208ec2230baa04745a680bc862b02fc38e42618b1a0982012c02506290cd601d8ac0836b010c7f5418d8baa1b0a012ca39004901fe321807e824b04941de418b890a0fda041c18d0315005e2548289054a1db414e87830142005c1d6801b003206d407e85250105005e1448033054a1db405086c9066a06d40b08587002d1dfe4218a0c8ef318cc7d04777954a35fa3b8cf850cda39c238bc2790e2d1da62ec8ddc8ec7176c2ea8df48eb7276c02947598006060a2a4c03d0a91060e41381828eaf0f347b2474f9bc237741758de28e9b35f41e48f6e8e93108c36443298a020ca239cc5db0d411cbe3978f8e8e6f01246aa455f8066157a39acdd1145a10c22afc0a10abd1cce13c88b28e5f016c7ae44e19c46016c70a431589c20c5238ec17d02751c6e7ba80011ee11c6622a8ba28e2b12fc7d7470f8752126c3c5470b8cf2229412747078baa3f02381c4b904ba0d6c412870283e307c44a1405780ae3eaa381c4791686429a2decdbb006e16f20c8c4bb032114d629a85148e0302bc01346f781fe286a356c7570c050fbe2c986ad07de1712379c2850ccd1ba6203846c87ef09e41fb46df890617da36cc4850e311b5e14981528dab2b7459489c30e091b4e853903515ba122442345398a721452246c41109191b2601986c88da312a4596419185ea0642366c3c90a791b2e1448a028d9302843c7830c8d8b15c403d44678baa119a361c0371055119e01b8466871300dc1c446c1806e13a2358c3cd10391abe17a821e8d432ab413e469d890a29a2348c6a70e3513a627482e48b53108c87f4183908a060a2cac037081d16161e3853d890617321ebc3c704190986020841304c10eee33f86a918c10c5651c841b099a0aac369412b852e3fa2044cab900a501260448f3f025602244578f01009201ec1c9800b008638443da8dbf0a7a3d0a095c05b13aa3cc2044c9d5009201ec044812b107e02fc0838eb48257012403d808907261ed40058031008604ac18a83bb1c02365c24185291c5d0eee1c9838b063a014c422881b146e173c3038e8321723a1a18ac04900f60e4c005804301120eac2ca8e170a7a3d9a095c04900f60e4c00580430f6a02247158dd704460f5c3f082e51f510226024807b0726)) (q (ReplayFast.packedGroup 6 0x2eac5d683a882f71d5c6ad4173868e05c602582130ca505264f288a08213124432840ab83da03b46328b890fba05c416a84fc811307b409080ec80c70bac3c4405782e21baa01ac017009200d2027c65d04e900d60b981070bb2060c35d80570722005c00684ed021201ec179808902aa0ed4145829d04e61d3c80f877b1fee06c41388209051e07fc10d85e3006a052480a8063009e114c05587650a9a1efc0bd410980ae13b40b981070306065408380570bb2173c1c880170172146c07281cb067607240d681af17120d8c084869483970e443b68e30832b04541c886a3096a0bac2e481e08307065402b81830bb6172c404807b02aa02e413c84a11f99060e0ca85cb0e1a06542e58182832b015c0b9810709da176c1c880171d9a039405c8e3709420cec0e481ad035e2e241b18109050d05ce3ad8056823b0e443e84057802e012402b408986762bdc0aa40578112015c4ed40898112015c3ed870c8113015c4ec80570112005c08e83a11dc104762fe8e15020e3acc0e58209032a05cc08e82fd04e606bc5d281a4832b010c17d81948397010c5d481ad036207940cf8173064e0c5208ecdc9006e041c75985fd17de0adc70a82df06e5015e39a81f9023a015c08381cb03f60a246ec878b0ba6172c19a8dab078e120c3688750839737646eb8d9d078e1f8a02bc11d03f21cd404480570ed1055617987ee823b07e439a8089023a072c386411d802e015c632827303da2e243868ddd0f16174c2e5833504ea120c16f832502e636aa02bc01703da2e2463280ed0366177408e8057186605543ee8171216e1cc41b6826304b613fc01586eb083a0abc30b83c107ea1c9c17687e708761d4441385cb05e107e639a8089049a224433b8891006e0a2c80f81110f9a31c418681f905e6119413981af0392125438341f9912200dc145901f0f3215440d9826504d609bc0fc83710392121c3d2426b84e612bc1354265912200dc145901f020e01cc135826f05be07e41b881c9171201ec02181731d820994725426b806e0a2c80f81110f9a31c414e877b0f32220c40d8827020e09cc13581af036209c40e482090512440419483c70ffa1e041d8839d0b76100c20384db0a9e1cf43a184e286530c341b8849504321e6a126c735006e0a2c80f801702221f3463887990aa2188c632827304de0bcc00b8089049a3ef2132c05b065109366328273023a015c4f3861f000e3f5c77c83291d3907867c384471c4106561958314826f00dc3264089811204dc6e787db0c9904de04480171ba204dc6f185db032a072e3c58d9d0b0a37620cac01718ca05061398738826f193417881111bde3694422881b074e120c59a8df71bf2015c5978df28113022401b864d1edd015e02b811c8113188c01b8089026e0504402879902221934422881b0fee06541e3884b03c20e720cac0370f763f8c6868d111d3214c423a8473073e0f142b883c309621ba20a0c11d002d04de01b8017028204dc3bc87990c9a206c7f088511d4104de01b81370f3219342a88fe6828300dc0a081830f32206c3268fbb078e0e742418e86830718cc7c44141806e005c632805704e602e43678464826f319413980ed041207b45c48afb020e17f415b8bef05be0bd475f8ee702e638a2044c03701110476076826518c9015e0f680ed0d4e2e2412d8216802f005c6aa8137002e015c6ad8d2b006e0cf408e8d49028201ec17984671ae905061c880e50499047601b8141072204740e58111074e16b46bb411d806e0cf41c8811d1a9a04a41da85a2823b0e4408a8183023a359a0c1cd471a9a039469a4141806e0e441ed81111fe60e9c28f858e826f005c30340e78bb6039a00bc5b3002e04dc02b8431030606540a0824d82221f3428f80530cea12742bf8e348283065412681410b81093608887cd0a3e1fdc001884500a622ec1e98fcb1d0a2774438418388621f6c08887cd0fee014c33a87f31ed9005e00b89d108fa093409b84350306397c73187591ccd060e088800307223cdc0c18f490eaa200402941839eaa060c7a7443593a20e44175843488fb005c02b85bc844700ec2a440178b2a015c126865f002e0cd408887cd074e147c23e8e84802f165419a8057026e093432f83910d76000c19e8111108a1f343fb83a70a3e088c578851b0e9e11f471a8f870bfa005c5d3880088fb0e441758e3108fa17f2111c3910bf2167411145f99c860bac723459580ae04dc126865f072216542e981110f9a0e9c28f85e28ba700dc6ce4595872216542e581110f9a1fdc1d3851f0d8a3f142cec2eb1f9516561c880e509da0e44088833d0f9a0e9c28f851b9d8e0bac765424d849a2744126867089f7174c2ce869c849b04dc2fc80370ec6377c6ce86af1bc5081e2ed86ae826f04dc4e88137040e0934463843582220e9c7a24137840e093402b8435026e065601b819488e3089433941958f86172c6ce849d017e37646d581cf0526065209bc8c7072604dc33b8111067a02e42fe83a70c8e3b4c72280e51df904de4638677118e06cc088833d074e191c76388c7093a1f5c266869f08e21aac3088273050a0af423283a905be04dc5b8817300f510d63ed88c70a35093602b82070862274402b8207086219c2092c39313e618f424e83410912126c09283a90bbe30d4126843510e2198437990e50cf6) (q (ReplayFast.packedGroup 6 0x8c4353836d0e561a1c3428289068a0aa41a684a91d7a01c47c482eb17620c3c7ab8f7d0a02270424183dd207607dc4ab4071806a018c6198f37118620b43f88e21211603b43018d6280d7006c79b8f81196a32c40318a2d0cd63dfc0358bb11eae3df4241838f06b61734559887309ba0f3c2028547098501ae00d8f3700c600d451681b31f120e2c09886a104ba0e841c78e21051209cc421807b1d7a075c06c87511efa3d5c25480708037018c01a863d003630cc11886a706da1cac343868505120d14154834d09520b4403585dd061e162430e862d022e107480081c9010901ae55b824e8037006c0cd806b01c6175434d89db1f66120c1e3844b0a6212a41d781fa81c700d40cd806b0e421774031863d049e0e3424a828903921a1c0d681af185e1ea432d889f0c7101ae031819b003600d431e8f310cde3d0479f80e3078e120c2fe81c9039e11bc7088c2f00d635520cdc01b00c600d455b827b050e06e412e838f071a17f41d08819051201ec147829b03362144715429b8082018c0dc80af0b0e2c04587841d08823b0a147c25d104a385c75a85870f6d0a1e03181b303ae09cc3508f6f0e9a14f47d841d78c7a06c40eb861084f73cc47a08221878e14f479f401b80c600d45d88ab70c7a006c110818904c509ae0dc821314be05c2110cab700c606cc110827304f6055403d85fd07220a1c072826b1c6d0a1e143822904d63b32143cfa70dae3b0213dcd7d04d7273c17a8ba08037018c01a8bb1156e006c0c486c880373d046aa8f3f05b2006a090c1210359099639289cc846330cc10987a90362079c4b8421f8552084c03e406b883a3fbc3188231047201ac02541ef8426194c11e4119815e00fc08c8fee836f0a2423540ed81da084c01f80ab015e08020c4c03f015e278c27c818901b302bc27c803f072203640db83ed03de07fe17f8adc831303040c4870f0749062601f8411082601340c4842e81b30104057843701b1075e3558a84837307a4617419b9c5a0e2c7dd414f8faa3f6a08dce2705d63892089cf3100b63cfa067c1ed18ca2e240a7870080ff055403d406380c601fc08280cf0d362adc2d8867713b611342ea803b1f7e1e9418e828b04f2203c45140cf80c601fc08280cf0092044c2fe8e00822709f4089831d1c5e38cc5fe878d180238ac71084fb03fd044e2fe8e16819f018c13e807f020a00d40678107063a13bc3e48e0682130e3c1d085fd00f61f9470341058cde3cc446b8e10819f01fc031827d063a385c7008e331a6e0c6c710407f80c600d40228073019e0124057840b0226041434d85b10bb2276c2ea8a2d10d2016c7df907f202609e432c88e502aa258c03f811b00f633144d28cf500b104161c783a100f6041473d8e831c9639a446284a90d2e0e32082c3a100f609a480c827710f24104127840b015e012401f8045020a1f9458780590432107430580911f023df47c28cb11eae120433688d50e2213ec13c821f02122acc4d2854709ba0b8422840919fe6401c3f38091037104161c78ec10f1e22747648c41188a041475e4113819e01240318035008a19bc6438e6119163d1c7988f3f1e6e1cfc082c19b03fd033e0318035020a033c34d8ab70b6219dc4ed88030baa097c7df8f8104f2075c3898707102e203c1e540cf80c60414083803509de01ec0678887071a0a243a880bd09521dc47be40bd82fa02fc12790070f6e1d44079821909e602f408981c905aa06ba067c78f1a923b24725825f019d041601a866f1e8635547308f471e620c6c3a28f36819f0c6c75e4063806a033c024810500c6098c1c8803f015e404c27c850d07820fcc132406387222adc33b8063145909960248391074209dc134824f071e01ec370901f10c622148038ff3116a2b2c25a859f076631c47608ec91882311425587e709f605942898ecd087a146a131c3a1071e17f403d8e070082167a082c0cf00920e4401a866f1cc23d1c79b8f3f0f0e093c133810302ca1c0c01f90131fe63fdc758859f0b960e144e28a9c819f0e441318105019e2adc33b85d505d61e92067c10504c600d402287c7074209dc1c785fd00f61e5443c8e071c0238cc443866d04f2087c2428165019e3882082c263072200d40228105156e19dc2ea826b05d61b943a44105872209dc1c783a10f2a21e403d80e51d8209947258ec90cda12140b2849d07ee09e410f80cf8962033c082865084d7041c32c426584fa0e3c7258d491d863b24001867303ee087a131c3910cde35547308f471e7e1e1c12780530cda3fcc2e584a901ca3ac43818f37093a21c43e58f4084bf20fc1c1425b807e1f3a01ac03513a219bc00b80490e1a3cda055c1ed0bc202aa126c1c900a108860d881af0c220b6c54241a1911a27bc0d04211890614a20cdc4830335007601e80371b69006e127886b04fa418c12e8775104a0f340e7867304222d4450a8bd50fbe150c3f385bb003a006c11084590a9e0b24213829b0ece20e210dc7511c0107fe20788c520961734559803d096212ac29185a08337176c340841f118a412c24b85cd0f22219425884ab0a06113c1e3819b0e76217c4309097106610343d986e704f6129a0fcc1810129079624885cd0d0635fc7c5831b1ee107863ca876f0ca905a6242816910b1072e0d8825f035d06562fd83270305017e02f82e68307) (ReplayFast.packedGroup 6 0x118c101401b870602740c080c0802f006c00b8e6100c600d42d8823104fa0d841c68e85051218f435386870e4a3a1c2a082730d41013e353863d072208c44f3872b0a821b544e6868704e611e4074401b802e39fc73e8035003639a42d8804f00921d1469e8e01039e19cc1ea840f00ea032412e404f802e398473e8e7f1ce216c400d8e69071a0a241c78e4b170212a42e885fd043601ea00dc035002e39fc73085d5071e17442fe88b51162380200bc01b00c6013c03880170c4a01fa00bc01b093a005a038c5e5156d005e02780170036018c03888c70cee1892038c04f052a2adc1c64017809e005c00d87370cde3d040a985fd00a60a64708803d0d720e0a027c01b00e2005c027807d1f823d247b685d50bfa097c71a407d8036018c1c989f30b9e01fc353863d002e08c403e88c704ca1c9409084c50d0e2a8c1448a5480fb006c031839313e6173c00b85fd00fe08c431e86a701b2177c2a0872b04e62734343815505120d3c03d807d0082069c80080a707ce0edc04d8303001501fe00d80171e863cc42fe87451c21013e038801b0092013c7e08faf1af63ee47b685d50dbd013e0388017003601241c9806313e6173c02788c7010a01fc12f8f651ab611c47b44085802e006c0248f431e623d047a2874501c5013e00d8063072627cc2e78071002e01240d981d704fa09cc3fc8085071e09bc02782f51d99021600b801b1e863cc43a2810480e3006c24e806300e218fc00d88c70c92005c163804900fe00bc6bd8fb9010e19ca03fc01b009217f47168e310a5634da038c01b093a2adc00d8071009201fc7e08d7b1f7219cc2fe838f0ba208641128e35152e3b2c221807a80ff2adc00d804900c606cc09281d704e617f43508e3680e3006c00b82c700c619bc7a485fd005e3842035c28303d606aa017c489005d013e0318049009e0a24151821e809f0e4c31e87d7083613344f982b508ba1a2434686a90e46152c630802f85fe1b4a00bc01b0092005a00dc0711e6e006c7c382951f0232d46588a2d1efa00bc7ab8483074204c41ad8873156612b42598523080211b2017c0711e6e006c7c38295006a018c0278c33036600bc0688447076a01aa017cf7d1f0e3af426a82b3005e042c25d86f71ac501c600d807100c600d4027823100fe0a541c681fb017101fe7e08faf0e0e17441c6824f04ba0e3c2fe807b02020a240999007108638d402087510f6e061c254834716f20512038c01b0cde3d2479f8103092e120c798404f8036013c0388f371f061a8c7c382950aa901c6027801b006a19dc038807f00e20e441d0838d021201ec0728132809f006c01a804f1e6e3e1c516841703e60e3c12e83a11c420b7c75e884300f612d42bc88b10a023df48718f56809f00d400d808500e2013c08380890baa1c1c34d847b1f6502261c685fd07420a2414a81331c6a01ec14d80bc810b018c03887890bfa02140c48782810b0e342fe83a1051204cc3c180bd00f501c6337807080ff09741c68819052a3ee47d788511ed901c67a08f3f1e9212dc0818b811e61013e4ed86251ed9006e03880630036013c7c187d9024101c60318035009e08c400d8121039201fc03186a70c7a1c9413280710d0e0f0446585c480ff006c031804f011200d409081c9010a045c31e82310d4e03641b685410bbe09cc0d3809113e6272403e800705121a1c1ab853900fd045e7a28f311aaa3cfc1e487110f5642d206cc34d0af9024631e83870d21021603180350036013c09081c9046218f45bb80ad0782177c038c6a70c7a1c9413285eb0d0d013e00d866b0cee013c0388f37196232d47c08f831efe3d5c1128f7d09060e3c19f835b10e617345598523089101c600d804f0cee01c40428119012217f412e8e1710322142048cf631f520f5c71540718036013c038867701223e9c7b28483020e014c1c6835b1d861b2c4df40918036018c01a804f00e219dc08e8225022e06e405783a1049e141403d80910392107406c4117822e0974339881910a2356a08ecfab0b0a3da208cc5fd1c59038e11285fd1c2e38bc1218d3680e300d40318f431e823d147988225078e090c1fc812900e217bc6aa841d00f607240dc80af01b301642f0404f803600d433b804f1e6e0e3c2fe83a100d7388425a88b0809f00d400d806b01b219dc0278263006902162fe8e30809f00d400d806b01b2018c31e804f01c60214135404f87223ed47d38229009e039476140e38722038c11281170452013c0728ec50d62352208bcfa90d6235c2071c01b006a3eac7de82290ba21fb445840d980c618f40d98f431e823d1431082250d623554135836d010a18d4122823f189e2c9a042c725007e02bc08c834d06a6025c0b586ed0aae1a32038cf43041a3d02035c01b0cd62b940358f37196232d47bf8f89071e097440c884300e23d5c1e88f7d09061c44871835b079e141a038cae51e6e0e3c1d085fd00f60474710406b803601c4572825d10320214127806b006a0e3c14383a100f609d406c82f5075902160428fb481b302bc112827501220bd420e80591d9902167d588511ed101c601a801b00d62b941c8810907420e3c01f89e3066214943f6406b95ca00d47a18f4100d60884798406b9e823d147a58f3f083214443818e110ebe00fc4f184d90d71006e031863d006a006c79b806b1866))))) (q (q (q (ReplayFast.packedGroup 6 0x84c0b8812100ea07b40d8830b0e8e0c9c359840b0be201a44ab89771286269c00f8333048e04bc47f406d802e22bc009806d016b382c054c03b0141029637181450c5501b600480af030e03c407d818909e603ca009c007002602bc036820100eb084c0b8816b036101b6009805900520e4c00980590dda02bc0398017115e00241c8804500da01d40788355068e03ec2ab8135088a116c22f8b5314f607b408a80a51e323c241e38f02814b2614470898912ea249412a8559015101d645781ee8027005c45783931c1601d400985a7000e02d40a8826b0f52084c0b8812103da06c419380a508d214d403741518b4e0e4c2d282a90e561a3430e861712261582090c21316ea05c2052c0b50026005c4578009000e0294135821302e206c41938150814b169c2d282a90e561a341ac861d02fe029205ac013002e22bc70585a50012169c003874702e605c41b6835506a60364154868d099604840a280a50c5618544cc892b031e01e435388ed016a42ba090c009000e059c28a815b0275004e2d385a502421c840cd817300261b8a0cdc1210e420e4c2d2802b0b12187426b855308760c8c489856502e1048600c8017115e382c1c98245047e066c0d28955035211044648c6503da04845374173915e1d1c0b94097802e382c1c98075848a025a009c8af002e382c1c980130056091403a402b8726169439085890c3a157421d40138a0222bc2d280171c1600ec00485a7043208fc3a3872102e21b6c06c82a9129614dc3468251095202d4009802b03da2dbc32d8f170362082400c8b8d08ed05460a181c0814b0e4c00384cb08761634230845b0981024e1c984d5029a23a44b6824b014a0ce4115878480db0e4c0038353011a024c2b5815100da10ea0e0c62b031d00a61c98245015e1bb400380950ad610e42c9845b08ba29ec5878028812f08fc03ac1a502ee255202cc8af000e02bc7f7809706a608f412b805900e906a61138f0e82ef05dc78e41a59e12108c78e419b87223c0a0c7c3910be2102c4d0418980120e4c003809701f6158c267417592ca247c06a88f88133169c1c98007015e026404a80f1031e25fa059c8af047e05d411d80b304b21baa0bac0090b4e0e4c003834d0e560d4c06c868d028a13c4882416d85aa0b4c380416b864e096a078c007069a0d3c04a40bd872609142478954806302f458280f1118e027c87780310386071c0ec867f0dfe0a82018c0bd01e200c446385ff036100c646380a703620a9c10481c7043200c408bce1f1c3a0ff470d403187261f0400580311a2e00645a040f1817a05b458285df02ae27a407880a715ea15bc3958235054e189c1ac40f182da177c58280bd02ae0cd470b8e2d01e211e43498d3681e3199c332867f038a0bdc0d840bd86de03c405e8ae30c7605b458281af03b6045c0df88bf085605ac30682ad04fd05ae1c9830302d5045e0e3860f19c103c61bb836f035e0da41b5836d054e03dc670859b145502f608b81c3038e07040ec8289054e05d413f84a9098a131c07881b1034a416458281890d3e0134449813f017906261c9816b0f821ef41894175999a0efc8778508822f2c142ff8609022e06ac0ef8cf114220d54670416b9c66002c018816b1c1e38646998e05031637fa0b5c0310249054e00c84a4829731847fd87b0826727c445483bc813f15cc65e843f0b06027c630412982ea1462092c019081d047671d8d99026e384a08cc3cd0b7102f600c80bc822f076c69281aa806b006401a41098032093a083c019092d041601b80a08207006413441018032124a07ac01904b903a625f82970d59038e14b879c81af006438640c9814e00642ad40c780322e0205ec22300a5028600c80528137120c426408795c61a94025829f0d4a28440e2402385aa289200cc0230cee00642268a7d03be021c2ea8fb2810f2adc33b85cf00460064226823714fa077c54887210e0e1c24043812d145a2e4c14483cd0d3612dc62a88210cf1008e00b8394803301cc33b8ab70032008c51688c70d6e02f435f807b0136028205ec5cf0cee02245718393010e0034005857b0173076c2bb409b8cde1a6c38b85b0811308d461d87ea804701cc00c8677156e173c1d585d50076376c0118707011208d435287290c3a1d2c32c40898e0e1754337808906de3eca044c5d5014e3efc04383cd0136196404481c9062e1a6a044c1c505120a7c10980890351008e1b78599014e008c11780b903b6052a05cc36f0b32029c3dc87210c820b8c10981a9070e32b2053caf5141e1ea204dc3cd0ef9006601980870cee2adc00c809b13b5006655b867700660064516869b118e078c050c5d51f7d00660198003010e0f2400c8ab70d76209c422881b0de20ecc285839b073a337c66d84db0a261a6c87185b08033021c05080330cde0e041778111104e206c3b787f7014e276c05c8a2d079216bc378850b01ea00641ce84070806108466f8cdb09ca0554179885f018e09c43b080d6817319dc55b869b118e1bbc48b40a78066021c33b8ab701370e44175869b0e0e1d645168577040a0f042af4087802e021a048c9f70dd5022613983e8810f0e544578802810b3aa4705803b09a501fe44a81ad0b2e06c203ec5a706d60d341a9835501b2025c5b7868d0d5215b203ac37b04b21782038c03b1c55018e01d8e20806b) (ReplayFast.packedGroup 6 0x641f54053803205ba024c0190741011600c837e80670064494402f80320be2015c019027100a600c835a8047006413b401f8032099a009c0190bd9003600c81fc800f3c5c00380131e06003478c8e5700323c0412e884304d2219413e87f904f21ccc0b28af1090a2e9c167865104de3c8414484a90d1e1b1c1fd8f22801b003478f400f803214f2003c023000e007c7814007800e12747844007800e3c7c78b8e57016a3c0413c8155001d007e78b80138032016c0098f09003e00a40294013808a395a006c023000f001c6a98f171e0200cc00683830055003678b80131e0200cc0178f21003200341d084bb084900ce01980488027006478b8f01000e354c015849d1e12004c0294049803209f4458831d1c1500ce02c8f08805f3c040038d531e2e1a7c017802a800f001c00c804900663c2412e8a0713c500ce00c8db91e2e0f944b98b990a7611e424c835b09520ee41808032809301640248f08800f3c5c7808049000e3c2202cc0191e2e3c041d087030849001e00c800704ce3fdc13b901f0e060d7c38e8ea8805300a40108516809f006422a401f803e354a009c0130b95013600c827c808b00642148f168073172c05040339c1600cc050402b9c1600ec72b801900563c0c18e884521c6120c2808473007203ac1b282df05ea3c7479184d7118e3c8425b8f0880730c74422802b1e06120c23984a91036075478c8209003201ac14587950222191c0d881ad00f609cc14281e714160fa4066804b1d520a2407e817f01f100ae08880e71e462ec478e83f11e3500a601d8e0a804f0064488402380321a2a006cf171e32008c78480491aa6009c0068f02804f00640118f090092354c1c98f17207e0b1c72b8027110e3aa407f824f04ba0d6c3b7908b0f2e210c23c860301ba1d0423b83a915ba0a2414b816100ce14040268f21027e131c15d89f2804f00641d0807a8047006478b8f19018e3c0c1c88f1b139e1c0c127826706b64104754886b10ea11e423b83a9214e0ffc1e087e5087a18ac5d88f1c80273c5c0098f0300b6007c6a98021800e404a00fc0190d9a395a009cc330756395c1c8848d01ca3aa4055810b0972354c59980ff0826007c009863d0d4e02b41f783c1009a06dc356401f9d523c0479082b309aa4292009c0191cae3c0408a8517001e30cc0768d53009e1b34781400f8032395c78080cf1e3e354c18d82791e0605a41c884252025003600c83d502461732003c019001a0e444578017000e0dac15c81e900462ea40dc8ba50e02009c1048061081617c416582d7001e382c48a895712d624e44d3803b03320ce4124873d03a61f4c3ae831101d5001e00b88af07261694009806d005613540a680291c16001c1408353003e09142b58076803f0e4c2d289970c3a0692003c017115e00a47058393002600ac0a684d500da3aa40048391000e249c0b18039132e020403c895911d205cc1a6896d01a62404010801f130606bc0d688a700c201944cf813b13160e5c76a4039802600a41c98637007210ec67f862880730e4c0148637002600ac26a88af002e0534493806d1d5200242d380070b4a15742b489ab014a0d144b680d3021e2402014c393002622bc00b802b029a135403680090b4e001c2d2802904720d541a9834700b200e42ae80a5135500e61c98013115e005c015814d09aa3aa4057806d01e225b40148353124e034c480823900b202dc21c4029815e01b407880730726004c45780170056053426a8045001a3fbc4ac80930be600a2015c06d0026001c01580af007202540c08098807300ac057806d01e2004c2d38393000e08e41aa807d00b21a340f686ed026a2d4a015c06d115e005c0098ea90b4a00242d38393000e382c015817306aa0d4c06c834d01661a34446862d023e0294495816300f500ae00b88af1c1601b40098ea9072600ac01c80830e56091403a40839c160e4c2d28083048a01de03b843a81070e4c2d2861d00eb06944aa40398012169c1c980070b4a160c396810f11ee00e403a834f123a03544ac9105014a256a03ac5a70726285c1ac403986920d1448e80d3129900ae1c988af002e1694009806d0b4e00ac1a2834b0d0e1a3427884d1122605da015c017115e382c0098ea9043a01b41b485a7008a030c03a80390b061cb4087802b030a020a015c581002e00242d380070b4a021485e802b0a020292015c0171c16025c0158166812f24ac48c890302c6031472840859c1600241c980070b4a0514280855d0c3a021201cc8af0722005c02280131d5201b470583930b4a087406180750be20da401c80bd012e42f4883858b0c5a288c087862b120624ac06a89aa812f0024003815b028a1454015c02b012d02f62d38393159e285a01cc06d002600242d38393000e00e43fa8a17027500e600b8013115e0e4401c8ea8810b069405e8085035100e600b8f171e0200e478140c3865e00241c885a7000e169463f840b01e603ec354853f093e16042998a230a7604f404186a7057a18ac0ba89191206030c4c64039807201ea07dc5a70a421a22079c3910726191203ac8af002e004c754806d1e2e382c11383931e120e4c2d284b9133e223478e872b0c3a244c21d406d802e22bc1c8826b042605c409080750e8e102c2f8895703e225da009c017115e0e44003800d01a2004c036826b0f52)) (q (ReplayFast.packedGroup 6 0x8a04dc0790002008c13c848502921a7204ac0151f01020603f8d72802b020400380950029020604a88af0002008c07a88250c96026c1e680808137000402d8d5a810301fc000805b1ec901fe1b780ae805b000402d8e68802b01e4011829300fe06f40dd80f5039208640118001097201e4149805b000a20943d083b30d7a038406f83c1083a058404080fd002a02740168d3280ff3fcc08440278002009c011407980fe3d04011800106de044c24e8079015501fe03f8112812b008c03c800080ff000403f8017000e16ac79b8577040a07241e083df1cc2132401187371e8610b459f89e10eea29944408baf1e8901fe03c802280e3401c43587e90765015e01180d100ad0186139802e8007020c0114001802e001c00180011ef9012601180d100c1000e73d80490366000c79f404986de008c7b18071009201fc7a68fd5097e02541e083c91afe2c14182827301fa038a04ac36f1e9a008c2df8273160a3a240748d7e80ff01240388f6300461c5406340499ec601240504071800201fc4578f6300e20dbc79c89eb01420c7401b8e231ba602b42e380950e5d01fe038836f00023e2c7b18f3900463e4452080830eea09cc0d78b050392359450285c680e3000401180d100e201fc79c8f8d1f220a5c098804d1f260c7406c8e2280ff01c47b188af06de008c07a88251f5e12fc063877680e33cfc7b1800900e20bac7d540719f621934024c8af06de35c4038878b1cf63e9c04280ad013500060008049107e3d8a024c0010f823cca000cf3f00020dbc457807700923a3474480e51d1501de02c8545025a15dc0ec81db01d622bc01180d1018209840ca8077027e02f402f40778aee07640e58387063d01662bb81d903b608141ef80eb115e0dbc01180d1001227cc85780c101e6177c2a289e9025a055c13082ad0c4e06542c8807f027d00067d7836f0046000402c87c11e663dcc14b807715ee00ba02cc00100460344457836f02962bd4099805904e61f040418f3280b3162c27a81b10cca19a431f888e8003000401180d1018208141e0857703923cfc14b81d903b603ac1b7805900a23a2474583191d1a04c40d18e9280b322bc6b8405180460a5c07f8b3f0ed61dcc13987950f3e407c0d880db198202940b08bc4800327542bb81c9000208141e0802301aa01441b78e8880a327542bb81c9000208141e08051004604243b78b3f1d1d01462bb81c9040a0f0402c80511d2100061b780231aae35fc6c38d85052e0002028c577039208141e089d500463ebc0288d5701863612028c0d50045012601180170aee072410283c106de000c06a8d651afe360c0728d808007000c003836f115e014402481ae80a322bc1b78045035a01260e48d711f563e9c1e683191f5101160d381c50a5e070a001c003008a0a240038b93038e08d4064404580062ec40988fb080070114001804904e10116001800701660a2457188af172607140e381db046a15ec022827900a101167ee81371bd5000e02282890166000c17a8f2a80072b8c4578b93038a071c0ed82350af60134001803b023902ce011829701a200241758aa706de03642bb8fd51c7200ec0694045816601142f980230012001c0a7836f115e3f4c0ae8d848167011417a8fdc80c311ac0d0868880a309bc024d01f00c1008e01180bf0071008e02480231d69012602d8ec08047005c7608eb100a202cc76280071d960dbc761801f004603d402487ad10f2209445a87331d922ec457a8ec701ca188475e84b70b522d4470380571a9102de10283df07c2004405381b5086607fc1804011840a0f7c0758577032a1be4008813f016e14742ba40d98bba08dc044857480a33ac4754836f1d8a3b0c76682f5001a1ce41448273036206bc10481c900a2024c7638b930f89015e06c8056816702cc7548eb11d9a137c39c864f0f8a09cc07ccb4906ed02ce7588ea9001219ac1b780b31d8a146c0728ec281cf039c011405f8af6065402f88da81e715dc0ec81db040a0f7c075800905d603e407980c1033e03ec150867d0dfa1b7207dc641038e09041aa86dd0d1a1bec28740e7a03e41045788289174e12a451540b38cd603ec1b788af00123af4762851b1d8602cc76480e706322d2c02240fb915e0dbc004866b1d7a3b1428d80b30b86381c1c480ad1b5503e62bb864116920d0450886fb09361bca079c64101ee0a1437f40ed8ad6159c1df40eb840a0f7c1f088930251039e73080491169039610283e30aed015e5ce90db03ba015a06ccb0503ba05b42f040d5967e1dbc0844035807600d2069c1c903ba361c2f3830d1eea1dbc59f83c1079a08147c840c584120312009c6130c42004c29686f4819f0a2c3d181e106c903364e5804c80230e4c00885d7077d006600c8d611cde3dec0c58eba803300647368d5f02563ae200cc01900663922065c48302a5031610c803481870a5c02240bd86d20d3c1be40b7808608cc0fc40b5897200a2059cec3079a3522057c017000d024686d81dd15ea0242056cb49014d02ae00b8efe814b051c1608b7f0195006600c8126813300643ff409780321c6204ac01903c9024e00c80ea810b00642fb40838032139a03ec0190e1501e600c870280ef006438d407580320e62039c019112101b600c84bc80d700642fa406580321732000c0190001018600c89ce80b3) (ReplayFast.packedGroup 6 0xe44005400180021ed2014c0010f85009e0009012804700041c140218002008200dc001219d0066000813a8017000400540158002050a008c36b017900260dc8308800b00044584003a13e000600b8007002a002410283c1005a15dc0e488af004600040018d7b085a3a12001c02301a2002400a802d000615d41b481c7068a0d3c07580c1027e060c1448079004e11e41d4806700c206c2000c005005a000401d8e34800b002401180d1002a00b4001857506d2071c1a2834f01d6030409f818302b60014162801a8003008c0688001001200540608205078203ac01680030aea071c1a28577039222bc0148079006600440288e83007602dc7004011804603440048015018200b40018575038e0d144578d79007602dc69b400980f201fc01680150006071c14480090aee076c099802301a215d41b488af0296162c27a801100c2214c33490b90e09004601180d1002a00b400181c7000222bc03f814b0b26004402d8367197a1074144802900f2003400c81f71ed20cfc7b34011802a22bc01180d1005a01fc0a58593013e008c0688015000222bc016807f029613d402d80110056006401d8e16803300b400088af005201e402d802301a20062015c02301a2005401680030aea071c1a8857703b601fc09988531521004600a802301a222bc016807f0296164c2bb8ac50b16000c2ba81c7068a0d3c02280110c3e0304300813f02be105485f4011804603442bb81db005a000c3d785748007000400a88af00fe000c01180d1005a052c2c98cbd011e162c0608011008a016c20a90bf0cbd000e01180d1018200542bb80110b2e00b44578003025a02dc0154003802a008c06880c101d615dc008859703b2076c4578003046a2844142805e8007000c008802304e601e40248083002a08141e0802d0aee07244578029004600c40728e9f085a363a018c02d000222bc0118fe51b1a033c74e4003802a0044139802d0052000c71f80e51c89000e00180788023000400a85770022284411a8233037e06c4104821900fe016c0188035022d00c62bb8011142208d41198031009300a400a803b0d8603947184031818a06c2008c57703b606c43d3802301a20da410a832b0062030400a80eb005a22bc01180d1002204fc0768192806300040d8821500b6197a016c02d00ae0124000801500fe016c02c806d0362082403b81c7043201f40188367015a37343608f768063015c31e8049002a01fc01180d1006101f610c803480ef06c402b863d009200542bb81d9115e01fc150832d0de6198c27a867f18c101b602c80570c7a012400080150aee07640ed88af00fe01e402d82850542284407b81c7063e1fec354865b046a0d5470f8c61063a00ec25488450c9a11dc0778f7880b3015c0248001002a15dc0ec81db00fe016c2f98059050a0a843fd83a3022d016601480570c7a00042bb81c90362082416e8049115e016c1bc810906ca1dd43d0884310d6234c6ae8001004603440608115002a15dc0e4802900f203fc2f48b3f033a115c1e083d9077a12a423b860301ba11cc148854d02f211fc58940578092005400080570c8200b42bb807901ce000402d8f6a80af00b402480790002016c7b582071edd00b60168049802a016403b802b802a08141e085770392012402b8fbf005639fa02bc049002a08141e08577039200a40728fc500563a02024c015115e00a46ba80e51aed00a603f80af115e35cc014807f1f7201fc000805b1eca02bc00a8577039201fc102805907823edc73e802b80f2000401180ff167e1e4c36c4029802e001c0118029002a15dc0e48079052e000425d807f00b63d9410283c1021a39f2014c8af0101005603f80151efe01e40008023009200cc00a80291f3600a404a802300f2012414b8001097619ac0528017002a01fc068863f1e1a2bd41298e75005611e41d4866504e609b43f8908b0c06359c02b80908057005c00a8f0d004601e414b800109763424561883d04e6422c58286031acd00a604a80790002008c0248033052e12ec052806d002a00ac014802f0d1e11e4139807d01363e7a04ac049014a0254036801500f2008c7d08f9d00fa09cc0414049812a00540248f9d0092005404a80171e2a22bc6b7806d1f42029401183f100fa1dd43cb80450e8239e2024c06d002a3e0c00a8f8101ea1e5c3ba80a5002e0054011807d00923c4c45780451ada1d0473b404980f2029403e8273005e0a243108641015e040c43180a50aee297402440a5802a000402d8f56813718fc3324095802a000402d80951eb201b400a800100b602547ad80af00f2008c00f81911fee3d7c39c81cd031a09cc27080f91b9102560368095002a3e0c03c814100fb06c40d78209049901b600b8007000215dc03f8095014a325c04d85f300f2008c05980ab09760a5c00f802b00fa01b4014802f01ea21d416184790f42210c1d4819708ee0ffc10583368167026c00a800905d63e22055c0230aee076c4578ae30be6005406880091f4a32ac06c85750af6046c10c8dd5007613a2052c09b002a01e4000805b004600247b082eb0c3e3d7c0198f5c8137025403c82f500da0294055809b002a39c2055c8af002a358a052c079026e029400a80ab1f0e3e1415380a6815700546e840a58aee076c4578ae3002a2e4c0e382350af63742036c07900da))) (q (q (ReplayFast.packedGroup 5 0xe0088289000609cc00682850026005435a82a0802b001400a8017005e04146e04017879200bc08280531b8900560178020802700a4092400d86de000c1398289002222bc02482a5005e370c0428d2880070dbc001400780ca054c00b40038362082400888af002a0cb400180130556001c08282a501ea2064012800502a6375a003c289002202e427b863f0032003401b8006801b149c00688ad0125006609986690b9611e400c852701250066049852900b9004e0018015065a0da405c88af0026001400c82b10c7a0eec3314019915e082400880290032006c00f8d851a7e360402a8d50803f3ea420483431f4d006e377801b0a521a4c0f18fde80371bbc2948d7480330a9400c8d2b0d26078c6f840199a5a1a4c6f240138006004400f400380860054190832b003205f40088003000a0424050900700261e2a00ac0110d6a085a008c0b9007e00540d881af06ee085411980110ade027400d8038802b02e401c8045002a00fc18f81c700620c9c034808b0031005602281ad0d6a00fc0df802d00462c040da80b114220c9c03780bb0029008e0138045035a00fc00d832700d2023400c401b804e16940118a110082004404480b1006a006a019c10320320414012c2a500660e7200fc0a1021200dc01e8abd003a401c45c8da680272af445c864e801302bc0048f3106de3da401d804e80133cc400f836f1ec63d947b380131eda00246ad8025000a0ff415380a70cbd004e7b18f6506ba218c1f888250c42012c009828907fa001425b8b51008d004e7b2835d110a0fc464e8ca1026200340178f6f05c20ba4139863f160a356c00982dd03ea0442009c643039207440d590a9041243ac009404b8d320a342db82bf005d0096310810910d60de4412863d16a20f3408284a9097216d418c868f03921a14344871f06a2029c6d4401f9e62012c1b78f651ed63d9c00f8ff700763da43108051004a01d47b6807b00d6221c10c82e51b9501467b2810910d6401c7b18005115e356c0bd811918aa072438f8f6c807701d403d8051000a22bc0438109200e05ec3f38105083a372c510803a80a3221c32f404b86de012c027ceb5009a013c096831d1c2d013e08490071ec6001432588af02f5012e75a836f1ec63d947b48e691ed63d9c2428279016a128c002401787920012003c0d7000b1cd47be80a1009e01fc7bf80071ac6018c0028e7103aa3d5a003c017115e001a010cf371aaa00840398dbe809300dc0924041804e00c407881c6807701041ba821502b2181201ac55d0871002e080800a80670f241e38d2e806308b4119804a805b0e1c166402b9a5635d41088d708017) (ReplayFast.packedGroup 3 0x1e0018b7d00260c1c003401380062df400881051bc90036057800900062df400888af000a003400980151afe379404c8fd0802b00140849007002a04145a880a11bda12a425f801d0ea236b200ac1051a59004e00480af115e00440018b7d001a001400983c70206003c80c80151a4e213c6a140158212401c08280a31b45004e00280f50026120c4a8848a8027019408383c91b15003600181c7043207140e480b90ff600145be8011115e0054142863d001a0f240098103020a40646cf87111bc9003602681090ebe21ac00683c70b7629cc0324015915e000c5be80110065004e1e480710211003669782e51b11)) (q (ReplayFast.packedGroup 2 0x1d46fd4007805634c2001c0af0012003400181c70432001c00983d5002a004430c800f1cfd004600a800700260f54008800f1b390056009800700062e4c00880151bd20ff46f3401587aa083c0e34013800e000c5c988af0026360c1fe8d80802722bc0a984831a79001e0018b7d115e001c6bf80cb1a81) (q (ReplayFast.packedGroup 1 0x2a400280071c02003c715400786de13aa000c0af0012000c00080cd1c5500061b780a91c5a02a41c988af001a000400380cb106a025a006c0cb1bfa) (ReplayFast.packedGroup 0 0xb015e00240018001115e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31903 : (runProg 6 (evenMask 217) (s31903,get4 s31903 0) p31903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h66 h67 h74 h82 h85 h89 h101 h105 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s31903 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3579,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u21 (R Z1064 u17 17) 21),Z4922,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1936,(R (R Z6139 u37 37) u101 101),Z1936,Z1936⟩,⟨(R Z2810 u51 51),(R (R (R Z7045 u37 37) u74 74) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z320,Z3799,Z320,Z320⟩,⟨(R Z1333 u18 18),Z5173,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2144,Z6444,Z2144,Z2144⟩,⟨Z3041,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3041,Z3041⟩⟩,⟨⟨Z568,Z4100,Z568,Z568⟩,⟨(R (R Z1514 u85 85) u89 89),Z5429,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2295,(R Z6652 u105 105),Z2295,Z2295⟩,⟨(R Z3205 u118 118),(R (R (R Z7580 u37 37) u89 89) u101 101),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z764,Z4563,Z764,Z764⟩,⟨(R u96 Z1655 96),Z5779,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),(R (R Z6864 u105 105) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3384,(R (R (R Z7771 u37 37) u101 101) u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z185,Z3645,Z185,Z185⟩,⟨(R u21 Z1159 21),Z5028,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1995,(R (R Z6192 u74 74) u89 89),Z1995,Z1995⟩,⟨Z2841,(R (R Z7137 u37 37) u101 101),Z2841,Z2841⟩⟩,⟨⟨Z354,Z3848,Z354,Z354⟩,⟨Z1395,Z5227,Z1395,Z1395⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z6539 u37 37) u101 101),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3075,(R Z7289 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z632,Z4211,Z632,Z632⟩,⟨(R u96 Z1547 96),Z5541,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z6706,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3248,(R (R Z7610 u37 37) u101 101),Z3248,Z3248⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4656,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1749,Z5862,Z1749,Z1749⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6914 u74 74),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3428,Z7793,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3703,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1198 u85 85),Z5070,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2028,(R (R Z6261 u37 37) u101 101),Z2028,Z2028⟩,⟨(R u113 Z2930 113),(R Z7166 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z3870,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u32 Z1425 32),Z5264,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2212,(R Z6584 u118 118),Z2212,Z2212⟩,⟨Z3109,(R (R (R Z7370 u37 37) u101 101) u105 105),Z3109,Z3109⟩⟩,⟨⟨Z668,Z4335,Z668,Z668⟩,⟨(R u32 Z1581 32),Z5649,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2388 112),(R Z6758 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7706 u37 37) u89 89) u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4733,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨Z2673,(R (R Z6985 u89 89) u105 105),Z2673,Z2673⟩,⟨Z3465,(R (R (R Z7810 u37 37) u101 101) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z287,Z3759,Z287,Z287⟩,⟨(R u96 Z1241 96),Z5137,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),(R (R Z6320 u37 37) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2993 u114 114),(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4012,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u21 Z1471 21),Z5312,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2249 48),(R (R (R Z6612 u37 37) u101 101) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3156,Z7444,Z3156,Z3156⟩⟩,⟨⟨Z724,Z4419,Z724,Z724⟩,⟨(R u32 Z1631 32),Z5727,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2431 112),Z6846,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3331,Z7740,Z3331,Z3331⟩⟩,⟨⟨Z1024,Z4816,Z1024,Z1024⟩,⟨Z1846,Z6020,Z1846,Z1846⟩,⟨Z2736,(R (R Z7014 u37 37) u101 101),Z2736,Z2736⟩,⟨Z3524,Z7839,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z4930,Z1095,Z1095⟩,⟨Z1943,Z6148,Z1943,Z1943⟩,⟨Z2822,(R (R Z7074 u37 37) u101 101),Z2822,Z2822⟩⟩,⟨⟨Z330,Z3820,Z330,Z330⟩,⟨Z1360,Z5185,Z1360,Z1360⟩,⟨Z2151,(R (R (R Z6502 u37 37) u89 89) u101 101),Z2151,Z2151⟩,⟨(R Z3049 u115 115),(R (R Z7272 u74 74) u105 105),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z599,Z4115,Z599,Z599⟩,⟨(R (R Z1518 u85 85) u89 89),Z5473,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2308,Z6664,Z2308,Z2308⟩,⟨Z3211,(R (R Z7597 u37 37) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z768,Z4588,Z768,Z768⟩,⟨Z1659,Z5808,Z1659,Z1659⟩,⟨(R u112 Z2476 112),(R Z6869 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3394,(R (R Z7775 u37 37) u101 101),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3654,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1167,Z5058,Z1167,Z1167⟩,⟨Z2002,(R (R (R Z6202 u37 37) u74 74) u101 101),Z2002,Z2002⟩,⟨Z2864,Z7144,Z2864,Z2864⟩⟩,⟨⟨Z377,Z3855,Z377,Z377⟩,⟨Z1405,Z5236,Z1405,Z1405⟩,⟨Z2189,(R Z6552 u118 118),Z2189,Z2189⟩,⟨Z3081,(R (R Z7324 u37 37) u101 101),Z3081,Z3081⟩⟩,⟨⟨(R Z639 u9 9),Z4235,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1558 96),Z5563,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R Z6720 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3252,(R Z7616 u105 105),Z3252,Z3252⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4667,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5866,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6922,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3436,(R (R (R (R Z7798 u37 37) u101 101) u105 105) u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z262,Z3710,Z262,Z262⟩,⟨(R u32 Z1206 32),Z5083,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z6270,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2962,(R Z7178 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z478,Z3877,Z478,Z478⟩,⟨(R u32 Z1432 32),Z5269,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2233,Z6594,Z2233,Z2233⟩,⟨Z3121,(R (R Z7374 u37 37) u101 101),Z3121,Z3121⟩⟩,⟨⟨Z676,Z4363,Z676,Z676⟩,⟨(R u96 Z1601 96),Z5671,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R (R Z6771 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3317,(R (R (R Z7710 u37 37) u89 89) u101 101),Z3317,Z3317⟩⟩,⟨⟨Z989,Z4751,Z989,Z989⟩,⟨Z1822,Z5994,Z1822,Z1822⟩,⟨(R (R Z2677 u114 114) u115 115),Z6992,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3501,(R (R Z7814 u37 37) u101 101),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3763,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1247 96),Z5141,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2073 112),Z6338,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2998 u114 114),(R (R (R Z7249 u37 37) u74 74) u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z548,Z4028,Z548,Z548⟩,⟨(R u21 Z1477 21),Z5372,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2260 48),(R (R Z6620 u37 37) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3165,(R (R (R Z7461 u37 37) u101 101) u105 105),Z3165,Z3165⟩⟩,⟨⟨Z738,Z4463,Z738,Z738⟩,⟨(R u96 Z1643 96),Z5744,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z6852,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3339,(R (R Z7744 u37 37) u101 101),Z3339,Z3339⟩⟩,⟨⟨(R u82 Z1029 82),Z4854,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1854,(R (R Z6070 u37 37) u101 101),Z1854,Z1854⟩,⟨Z2754,(R Z7018 u105 105),Z2754,Z2754⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨Z159,Z3620,Z159,Z159⟩,⟨(R Z1121 u18 18),Z4971,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1963,Z6156,Z1963,Z1963⟩,⟨Z2829,(R (R (R Z7120 u37 37) u89 89) u101 101),Z2829,Z2829⟩⟩,⟨⟨Z342,Z3827,Z342,Z342⟩,⟨Z1372,Z5192,Z1372,Z1372⟩,⟨Z2156,(R Z6512 u89 89),Z2156,Z2156⟩,⟨Z3054,(R (R Z7276 u74 74) u105 105),Z3054,Z3054⟩⟩,⟨⟨Z616,Z4147,Z616,Z616⟩,⟨(R u32 Z1522 32),Z5505,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2317 u37 37),Z6671,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3226,Z7602,Z3226,Z3226⟩⟩,⟨⟨Z774,Z4611,Z774,Z774⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5816,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2480 112),(R Z6884 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3412,(R Z7780 u105 105),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z194,Z3672,Z194,Z194⟩,⟨Z1184,Z5062,Z1184,Z1184⟩,⟨Z2020,(R Z6210 u74 74),Z2020,Z2020⟩,⟨Z2876,(R (R Z7148 u37 37) u101 101),Z2876,Z2876⟩⟩,⟨⟨Z383,Z3860,Z383,Z383⟩,⟨(R Z1409 u89 89),Z5253,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2200,(R (R Z6569 u37 37) u101 101),Z2200,Z2200⟩,⟨Z3099,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3099,Z3099⟩⟩,⟨⟨Z647,Z4255,Z647,Z647⟩,⟨(R u32 Z1573 32),Z5583,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),(R Z6731 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3260,(R (R (R Z7689 u37 37) u89 89) u101 101),Z3260,Z3260⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4711,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5871,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2647,(R Z6935 u89 89),Z2647,Z2647⟩,⟨Z3446,(R (R (R Z7802 u37 37) u101 101) u105 105),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3724,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1218 32),Z5100,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),Z6278,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7189 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨(R u96 Z1446 96),Z5287,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2237 u105 105),(R (R (R Z6602 u37 37) u101 101) u105 105),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3133,Z7386,Z3133,Z3133⟩⟩,⟨⟨Z680,Z4384,Z680,Z680⟩,⟨(R u96 Z1605 96),Z5692,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),(R Z6786 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3321,(R (R Z7723 u89 89) u118 118),Z3321,Z3321⟩⟩,⟨⟨Z1008,Z4763,Z1008,Z1008⟩,⟨Z1832,(R (R Z6000 u37 37) u101 101),Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R (R Z7001 u37 37) u101 101),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3510,(R (R Z7818 u105 105) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3769,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5145,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2105 u9 9),Z6412,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3009,(R (R (R Z7257 u37 37) u74 74) u101 101),Z3009,Z3009⟩⟩,⟨⟨Z557,Z4047,Z557,Z557⟩,⟨Z1482,Z5389,Z1482,Z1482⟩,⟨(R u112 Z2274 112),(R (R Z6628 u37 37) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3176,(R (R Z7465 u37 37) u101 101),Z3176,Z3176⟩⟩,⟨⟨Z742,Z4511,Z742,Z742⟩,⟨(R u96 Z1647 96),Z5748,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z6856 u37 37) u101 101) u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3353,(R Z7748 u105 105),Z3353,Z3353⟩⟩,⟨⟨(R u21 Z1044 21),Z4875,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1859,Z6090,Z1859,Z1859⟩,⟨(R Z2759 u50 50),Z7024,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3639,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1148,Z4985,Z1148,Z1148⟩,⟨(R (R Z1974 u101 101) u118 118),Z6166,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R Z2836 u115 115),(R Z7130 u105 105),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R Z349 u67 67),Z3831,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1380,Z5213,Z1380,Z1380⟩,⟨Z2176,(R Z6532 u89 89),Z2176,Z2176⟩,⟨Z3061,(R Z7282 u74 74),Z3061,Z3061⟩⟩,⟨⟨Z622,Z4172,Z622,Z622⟩,⟨(R u32 Z1533 32),Z5528,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2345 u101 101),(R Z6686 u118 118),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3233,(R (R Z7606 u37 37) u101 101),Z3233,Z3233⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4632,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1734 u2 2),Z5849,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2484 112),(R Z6894 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3420,(R Z7787 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3688,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1194,Z5066,Z1194,Z1194⟩,⟨(R Z2024 u101 101),(R Z6222 u74 74),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2891,(R Z7156 u105 105),Z2891,Z2891⟩⟩,⟨⟨Z403,Z3864,Z403,Z403⟩,⟨Z1413,Z5260,Z1413,Z1413⟩,⟨Z2204,(R Z6574 u105 105),Z2204,Z2204⟩,⟨Z3104,Z7359,Z3104,Z3104⟩⟩,⟨⟨Z652,Z4288,Z652,Z652⟩,⟨(R u32 Z1577 32),Z5601,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),Z6742,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7698 u89 89) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4723,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1812 u115 115),(R (R Z5922 u37 37) u101 101),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6963 u37 37) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3455,(R (R Z7806 u37 37) u101 101),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z277,Z3739,Z277,Z277⟩,⟨(R u96 Z1232 96),Z5122,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),Z6290,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,(R (R Z7220 u74 74) u105 105),Z2984,Z2984⟩⟩,⟨⟨Z531,Z3885,Z531,Z531⟩,⟨(R u96 Z1456 96),Z5304,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2241 u105 105),(R (R Z6608 u37 37) u101 101),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3152,Z7420,Z3152,Z3152⟩⟩,⟨⟨Z705,Z4400,Z705,Z705⟩,⟨Z1624,Z5707,Z1624,Z1624⟩,⟨(R u48 Z2411 48),(R (R Z6834 u89 89) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3325,(R Z7736 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u82 Z1016 82),Z4775,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1838,Z6008,Z1838,Z1838⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z7010 u37 37) u101 101),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3517,(R Z7827 u105 105),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z309,Z3793,Z309,Z309⟩,⟨Z1317,Z5157,Z1317,Z1317⟩,⟨Z2136,(R Z6422 u105 105),Z2136,Z2136⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7264 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4072,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u21 Z1486 21),Z5411,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2281 112),(R Z6638 u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3184,(R Z7481 u118 118),Z3184,Z3184⟩⟩,⟨⟨Z748,Z4535,Z748,Z748⟩,⟨(R u96 Z1651 96),Z5752,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),(R (R Z6860 u37 37) u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3373,Z7765,Z3373,Z3373⟩⟩,⟨⟨(R u21 Z1057 21),Z4906,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1866,Z6118,Z1866,Z1866⟩,⟨Z2796,Z7036,Z2796,Z2796⟩,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3613,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4924,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z1937,(R (R Z6140 u37 37) u101 101),Z1937,Z1937⟩,⟨Z2815,(R (R Z7048 u74 74) u118 118),Z2815,Z2815⟩⟩,⟨⟨(R Z321 u3 3),Z3800,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u82 Z1348 82),Z5178,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2145,Z6446,Z2145,Z2145⟩,⟨Z3044,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3044,Z3044⟩⟩,⟨⟨Z588,Z4104,Z588,Z588⟩,⟨(R Z1515 u89 89),Z5450,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2301,(R Z6656 u118 118),Z2301,Z2301⟩,⟨(R Z3206 u118 118),(R (R Z7589 u37 37) u101 101),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z765,Z4568,Z765,Z765⟩,⟨(R u96 Z1656 96),Z5785,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),(R Z6865 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3385,(R (R Z7772 u37 37) u101 101),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z186,Z3647,Z186,Z186⟩,⟨(R u21 Z1160 21),Z5053,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1996,(R Z6196 u74 74),Z1996,Z1996⟩,⟨Z2852,(R Z7138 u105 105),Z2852,Z2852⟩⟩,⟨⟨Z372,Z3849,Z372,Z372⟩,⟨Z1396,Z5230,Z1396,Z1396⟩,⟨(R (R Z2186 u74 74) u105 105),(R (R Z6540 u37 37) u101 101),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3077,(R Z7291 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z633,Z4212,Z633,Z633⟩,⟨(R u96 Z1549 96),Z5543,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),Z6710,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3249,(R (R Z7611 u37 37) u101 101),Z3249,Z3249⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4659,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1759 u114 114),Z5863,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u113 Z2515 113),(R Z6915 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3430,Z7795,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3704,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1199,Z5071,Z1199,Z1199⟩,⟨(R Z2029 u101 101),(R (R Z6262 u37 37) u101 101),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2946,Z7167,Z2946,Z2946⟩⟩,⟨⟨Z471,Z3873,Z471,Z471⟩,⟨(R u32 Z1426 32),Z5265,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2214,Z6586,Z2214,Z2214⟩,⟨Z3113,(R (R Z7371 u37 37) u101 101),Z3113,Z3113⟩⟩,⟨⟨Z669,Z4344,Z669,Z669⟩,⟨(R u32 Z1582 32),Z5652,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4734,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1819,Z5958,Z1819,Z1819⟩,⟨Z2674,(R Z6986 u89 89),Z2674,Z2674⟩,⟨Z3467,(R (R (R Z7811 u37 37) u101 101) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z288,Z3760,Z288,Z288⟩,⟨(R u96 Z1242 96),Z5138,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2067 112),(R Z6322 u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2994 u114 114),(R (R (R Z7241 u74 74) u89 89) u105 105),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z539,Z4023,Z539,Z539⟩,⟨Z1472,Z5362,Z1472,Z1472⟩,⟨(R u48 Z2254 48),(R (R Z6614 u37 37) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3157,(R (R Z7445 u37 37) u101 101),Z3157,Z3157⟩⟩,⟨⟨Z735,Z4444,Z735,Z735⟩,⟨(R u32 Z1633 32),Z5733,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2432 112),(R (R Z6848 u37 37) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3333,(R (R (R Z7741 u37 37) u101 101) u105 105),Z3333,Z3333⟩⟩,⟨⟨Z1025,Z4822,Z1025,Z1025⟩,⟨Z1847,Z6026,Z1847,Z1847⟩,⟨Z2748,(R (R Z7015 u37 37) u101 101),Z2748,Z2748⟩,⟨Z3525,Z7841,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3617,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u21 Z1099 21),Z4932,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1946 u37 37),(R Z6150 u118 118),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2823,(R (R Z7099 u37 37) u101 101),Z2823,Z2823⟩⟩,⟨⟨Z334,Z3821,Z334,Z334⟩,⟨Z1362,Z5186,Z1362,Z1362⟩,⟨Z2153,(R (R (R Z6503 u37 37) u89 89) u101 101),Z2153,Z2153⟩,⟨(R Z3050 u115 115),(R (R (R Z7273 u74 74) u105 105) u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z612 u74 74),Z4119,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1519,Z5480,Z1519,Z1519⟩,⟨Z2311,Z6668,Z2311,Z2311⟩,⟨Z3222,(R Z7598 u105 105),Z3222,Z3222⟩⟩,⟨⟨Z771,Z4600,Z771,Z771⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5810,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2477 112),Z6872,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3395,(R Z7776 u105 105),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3656,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1173,Z5059,Z1173,Z1173⟩,⟨Z2009,(R (R (R Z6204 u37 37) u74 74) u101 101),Z2009,Z2009⟩,⟨Z2865,(R (R (R Z7145 u37 37) u101 101) u105 105),Z2865,Z2865⟩⟩,⟨⟨Z378,Z3856,Z378,Z378⟩,⟨Z1406,Z5241,Z1406,Z1406⟩,⟨Z2191,Z6556,Z2191,Z2191⟩,⟨Z3082,(R Z7325 u105 105),Z3082,Z3082⟩⟩,⟨⟨(R Z643 u9 9),Z4236,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1559 96),Z5564,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R (R Z6723 u37 37) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3255,(R Z7617 u105 105),Z3255,Z3255⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4676,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1765,Z5867,Z1765,Z1765⟩,⟨Z2628,(R (R Z6924 u37 37) u101 101),Z2628,Z2628⟩,⟨Z3437,(R (R (R Z7799 u37 37) u101 101) u105 105),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z263,Z3715,Z263,Z263⟩,⟨(R u32 Z1209 32),Z5091,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z6272,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,(R (R (R Z7180 u37 37) u74 74) u101 101),Z2965,Z2965⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3878,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z5272,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2234,Z6598,Z2234,Z2234⟩,⟨(R Z3127 u57 57),(R (R Z7375 u37 37) u101 101),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z677,Z4375,Z677,Z677⟩,⟨(R u96 Z1602 96),Z5679,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),Z6780,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3318,(R (R (R Z7711 u37 37) u89 89) u101 101),Z3318,Z3318⟩⟩,⟨⟨Z995,Z4757,Z995,Z995⟩,⟨Z1824,Z5996,Z1824,Z1824⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6993 u37 37) u101 101),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3503,(R (R Z7815 u37 37) u101 101),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3764,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1255,Z5142,Z1255,Z1255⟩,⟨(R u112 Z2074 112),Z6340,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,(R (R Z7250 u74 74) u105 105),Z2999,Z2999⟩⟩,⟨⟨Z550,Z4031,Z550,Z550⟩,⟨Z1478,Z5377,Z1478,Z1478⟩,⟨(R u48 Z2261 48),(R (R Z6622 u37 37) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3166,(R (R Z7462 u37 37) u101 101),Z3166,Z3166⟩⟩,⟨⟨Z739,Z4488,Z739,Z739⟩,⟨(R u96 Z1644 96),Z5745,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z6853,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3341,(R (R Z7745 u37 37) u101 101),Z3341,Z3341⟩⟩,⟨⟨(R u82 Z1030 82),Z4860,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1856,(R (R Z6072 u37 37) u101 101),Z1856,Z1856⟩,⟨(R Z2755 u50 50),(R Z7019 u105 105),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨Z160,Z3632,Z160,Z160⟩,⟨(R u82 Z1133 82),Z4979,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1968,Z6158,Z1968,Z1968⟩,⟨Z2833,(R (R Z7121 u89 89) u105 105),Z2833,Z2833⟩⟩,⟨⟨Z346,Z3828,Z346,Z346⟩,⟨Z1374,Z5197,Z1374,Z1374⟩,⟨Z2157,(R (R Z6516 u89 89) u118 118),Z2157,Z2157⟩,⟨Z3055,(R (R Z7277 u74 74) u105 105),Z3055,Z3055⟩⟩,⟨⟨(R Z617 u74 74),Z4148,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1523 32),Z5507,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2319 u37 37),Z6672,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3228,Z7603,Z3228,Z3228⟩⟩,⟨⟨Z775,Z4615,Z775,Z775⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5832,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2481 112),Z6886,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3413,(R Z7781 u105 105),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3675,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1191,Z5063,Z1191,Z1191⟩,⟨Z2021,(R Z6212 u74 74),Z2021,Z2021⟩,⟨(R Z2887 u118 118),(R (R Z7149 u37 37) u101 101),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,⟨(R Z1410 u89 89),Z5257,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2201,(R (R Z6570 u37 37) u101 101),Z2201,Z2201⟩,⟨Z3100,Z7353,Z3100,Z3100⟩⟩,⟨⟨Z648,Z4259,Z648,Z648⟩,⟨(R u32 Z1574 32),Z5586,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),Z6738,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3261,(R (R Z7690 u89 89) u105 105),Z3261,Z3261⟩⟩,⟨⟨Z936,Z4715,Z936,Z936⟩,⟨(R (R Z1789 u3 3) u51 51),Z5872,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2648,(R (R Z6938 u37 37) u101 101),Z2648,Z2648⟩,⟨Z3451,(R (R (R Z7803 u37 37) u101 101) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3733,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1219 32),Z5104,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),Z6282,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2978,(R (R (R Z7194 u37 37) u74 74) u101 101),Z2978,Z2978⟩⟩,⟨⟨Z518,Z3882,Z518,Z518⟩,⟨(R u96 Z1450 96),Z5293,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2238 u105 105),(R (R (R Z6603 u37 37) u101 101) u105 105),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3139,Z7393,Z3139,Z3139⟩⟩,⟨⟨Z694,Z4387,Z694,Z694⟩,⟨(R u96 Z1606 96),Z5697,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R (R Z6810 u37 37) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3322,(R (R Z7726 u89 89) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R Z1010 u18 18),Z4769,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1833,(R Z6002 u105 105),Z1833,Z1833⟩,⟨(R u49 Z2686 49),(R Z7002 u105 105),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3512,(R Z7820 u105 105),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z300,Z3771,Z300,Z300⟩,⟨Z1307,Z5146,Z1307,Z1307⟩,⟨(R (R Z2107 u9 9) u57 57),Z6416,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7258 u74 74) u105 105),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z559 u67 67),Z4063,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u21 Z1483 21),Z5408,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2275 112),(R Z6630 u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3180,(R (R Z7466 u37 37) u101 101),Z3180,Z3180⟩⟩,⟨⟨Z743,Z4512,Z743,Z743⟩,⟨(R u96 Z1648 96),Z5749,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),(R (R Z6857 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3355,(R Z7751 u105 105),Z3355,Z3355⟩⟩,⟨⟨(R u21 Z1045 21),Z4900,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1860,Z6092,Z1860,Z1860⟩,⟨Z2787,Z7026,Z2787,Z2787⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3641,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1149 21),Z4996,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z1976 u118 118),Z6168,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2838 u115 115),Z7131,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z351 u67 67),Z3832,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1383,Z5217,Z1383,Z1383⟩,⟨Z2179,Z6536,Z2179,Z2179⟩,⟨Z3066,(R (R Z7284 u74 74) u118 118),Z3066,Z3066⟩⟩,⟨⟨Z626,Z4175,Z626,Z626⟩,⟨(R u32 Z1534 32),Z5531,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2346 u101 101) u105 105),(R Z6688 u118 118),(R (R Z2346 u101 101) u105 105),(R (R Z2346 u101 101) u105 105)⟩,⟨Z3234,(R (R (R Z7607 u37 37) u101 101) u118 118),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4635,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5852,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2485 112),Z6900,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3422,(R Z7788 u118 118),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3697,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R Z1195 u85 85),Z5067,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2025 u101 101),(R Z6224 u74 74),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2892 u118 118),(R Z7157 u105 105),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z404,Z3866,Z404,Z404⟩,⟨(R u32 Z1419 32),Z5261,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,Z6578,Z2205,Z2205⟩,⟨Z3105,Z7360,Z3105,Z3105⟩⟩,⟨⟨Z665,Z4295,Z665,Z665⟩,⟨(R u32 Z1578 32),Z5603,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2385 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7700 u89 89) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4727,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5930,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6982 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3456,(R (R Z7807 u37 37) u101 101),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z281,Z3741,Z281,Z281⟩,⟨(R u96 Z1235 96),Z5126,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),(R (R Z6317 u37 37) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,(R Z7224 u74 74),Z2985,Z2985⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3886,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5305,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z6609 u37 37) u101 101) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3153,Z7421,Z3153,Z3153⟩⟩,⟨⟨Z706,Z4404,Z706,Z706⟩,⟨(R u32 Z1627 32),Z5712,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),(R (R Z6840 u37 37) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3326,Z7737,Z3326,Z3326⟩⟩,⟨⟨(R u82 Z1017 82),Z4779,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1843,(R Z6012 u118 118),Z1843,Z1843⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R (R Z7011 u37 37) u101 101) u118 118),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3519,(R Z7830 u105 105),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z310,Z3794,Z310,Z310⟩,⟨Z1323,Z5160,Z1323,Z1323⟩,⟨Z2138,Z6428,Z2138,Z2138⟩,⟨Z3031,(R (R (R (R Z7265 u37 37) u74 74) u101 101) u105 105),Z3031,Z3031⟩⟩,⟨⟨(R Z564 u67 67),Z4075,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1502,Z5414,Z1502,Z1502⟩,⟨(R u112 Z2285 112),(R Z6642 u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3190,(R Z7482 u118 118),Z3190,Z3190⟩⟩,⟨⟨Z749,Z4536,Z749,Z749⟩,⟨(R u96 Z1652 96),Z5760,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),(R (R Z6861 u37 37) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3375,Z7766,Z3375,Z3375⟩⟩,⟨⟨(R u21 Z1058 21),Z4910,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z1869,Z6120,Z1869,Z1869⟩,⟨Z2797,(R Z7038 u74 74),Z2797,Z2797⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4926,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z1941,(R Z6142 u105 105),Z1941,Z1941⟩,⟨Z2817,Z7058,Z2817,Z2817⟩⟩,⟨⟨(R Z322 u3 3),Z3810,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u82 Z1351 82),Z5183,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2146,(R Z6498 u89 89),Z2146,Z2146⟩,⟨(R Z3046 u115 115),(R (R (R Z7270 u37 37) u74 74) u101 101),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z590,Z4107,Z590,Z590⟩,⟨(R Z1516 u85 85),Z5453,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2305,Z6658,Z2305,Z2305⟩,⟨(R Z3208 u118 118),(R Z7590 u105 105),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z766,Z4576,Z766,Z766⟩,⟨(R u96 Z1657 96),Z5788,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),(R Z6866 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3392,(R (R Z7773 u37 37) u101 101),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z187,Z3649,Z187,Z187⟩,⟨(R u21 Z1161 21),Z5056,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1998 u37 37),(R Z6198 u74 74),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2853,Z7141,Z2853,Z2853⟩⟩,⟨⟨Z374,Z3852,Z374,Z374⟩,⟨Z1403,Z5231,Z1403,Z1403⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z6542 u105 105),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3078,(R (R Z7299 u37 37) u101 101),Z3078,Z3078⟩⟩,⟨⟨Z634,Z4216,Z634,Z634⟩,⟨(R u96 Z1556 96),Z5555,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z6712,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3250,(R Z7614 u105 105),Z3250,Z3250⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4660,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5864,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u113 Z2516 113),(R Z6916 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3433,Z7796,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z247,Z3706,Z247,Z247⟩,⟨(R Z1200 u85 85),Z5072,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2030,(R (R Z6263 u37 37) u101 101),Z2030,Z2030⟩,⟨Z2958,Z7168,Z2958,Z2958⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨(R u32 Z1430 32),Z5266,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,Z6588,Z2223,Z2223⟩,⟨Z3114,(R (R (R Z7372 u37 37) u101 101) u118 118),Z3114,Z3114⟩⟩,⟨⟨Z670,Z4355,Z670,Z670⟩,⟨(R u96 Z1599 96),Z5658,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2401,Z6766,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7708 u37 37) u89 89) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4736,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1820,(R Z5964 u74 74),Z1820,Z1820⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6990 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3498,(R (R Z7812 u37 37) u101 101),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z289,Z3761,Z289,Z289⟩,⟨(R u96 Z1244 96),Z5139,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2070 112),Z6328,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2996 u114 114),(R (R Z7245 u74 74) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z541,Z4024,Z541,Z541⟩,⟨(R u21 Z1474 21),Z5368,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2255 48),(R (R Z6616 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,(R (R Z7453 u37 37) u101 101),Z3158,Z3158⟩⟩,⟨⟨Z736,Z4448,Z736,Z736⟩,⟨(R u32 Z1636 32),Z5738,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2433 112),(R Z6849 u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3335,(R (R Z7742 u37 37) u101 101),Z3335,Z3335⟩⟩,⟨⟨(R u82 Z1027 82),Z4831,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1848,Z6030,Z1848,Z1848⟩,⟨Z2749,(R Z7016 u105 105),Z2749,Z2749⟩,⟨Z3527,(R Z7844 u118 118),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3618,Z141,Z141⟩,⟨(R u21 Z1104 21),Z4933,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1948 u37 37),(R Z6152 u118 118),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2827,(R Z7100 u105 105),Z2827,Z2827⟩⟩,⟨⟨Z335,Z3823,Z335,Z335⟩,⟨Z1364,Z5189,Z1364,Z1364⟩,⟨Z2154,(R (R (R Z6504 u37 37) u89 89) u101 101),Z2154,Z2154⟩,⟨(R Z3051 u115 115),(R (R Z7274 u74 74) u105 105),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z613 u74 74),Z4123,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1520 32),Z5499,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,Z6669,Z2314,Z2314⟩,⟨Z3223,(R Z7600 u118 118),Z3223,Z3223⟩⟩,⟨⟨Z772,Z4604,Z772,Z772⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5813,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2478 112),(R Z6876 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3397,(R Z7778 u105 105),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3658,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1180,Z5060,Z1180,Z1180⟩,⟨Z2010,(R (R Z6206 u74 74) u105 105),Z2010,Z2010⟩,⟨Z2866,(R (R Z7146 u37 37) u101 101),Z2866,Z2866⟩⟩,⟨⟨Z379,Z3858,Z379,Z379⟩,⟨(R Z1407 u89 89),Z5242,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2192,Z6560,Z2192,Z2192⟩,⟨Z3086,Z7329,Z3086,Z3086⟩⟩,⟨⟨(R Z644 u9 9),Z4239,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1560 96),Z5565,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),(R Z6724 u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3256,Z7619,Z3256,Z3256⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4695,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1770,Z5868,Z1770,Z1770⟩,⟨Z2645,(R Z6925 u105 105),Z2645,Z2645⟩,⟨Z3439,(R (R (R Z7800 u37 37) u101 101) u105 105),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z267,Z3716,Z267,Z267⟩,⟨(R u32 Z1215 32),Z5094,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),(R Z6274 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7181 u74 74) u105 105),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3879,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z5280,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2235,Z6600,Z2235,Z2235⟩,⟨(R Z3130 u57 57),(R (R Z7376 u37 37) u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z678,Z4376,Z678,Z678⟩,⟨(R u96 Z1603 96),Z5686,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),Z6784,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3319,(R (R Z7712 u89 89) u105 105),Z3319,Z3319⟩⟩,⟨⟨Z997,Z4760,Z997,Z997⟩,⟨Z1828,(R (R Z5998 u37 37) u101 101),Z1828,Z1828⟩,⟨(R Z2679 u115 115),Z6997,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3505,(R (R Z7816 u37 37) u101 101),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3765,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5143,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z6342,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,(R Z7254 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z551,Z4032,Z551,Z551⟩,⟨Z1479,Z5378,Z1479,Z1479⟩,⟨(R u112 Z2269 112),(R (R Z6624 u37 37) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3167,(R (R (R Z7463 u37 37) u101 101) u118 118),Z3167,Z3167⟩⟩,⟨⟨Z740,Z4492,Z740,Z740⟩,⟨(R u96 Z1645 96),Z5746,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),Z6854,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3351,(R (R Z7746 u37 37) u101 101),Z3351,Z3351⟩⟩,⟨⟨(R u82 Z1031 82),Z4868,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1857,Z6080,Z1857,Z1857⟩,⟨(R Z2756 u50 50),(R Z7020 u105 105),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨Z161,Z3633,Z161,Z161⟩,⟨(R u82 Z1138 82),Z4980,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R Z1971 u101 101) u118 118),Z6160,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R Z2834 u115 115),Z7128,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z347 u67 67),Z3829,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1375,Z5203,Z1375,Z1375⟩,⟨Z2158,(R Z6524 u89 89),Z2158,Z2158⟩,⟨Z3056,(R (R Z7278 u74 74) u118 118),Z3056,Z3056⟩⟩,⟨⟨Z618,Z4164,Z618,Z618⟩,⟨(R u32 Z1531 32),Z5508,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2342 u101 101) u105 105),(R Z6680 u118 118),(R (R Z2342 u101 101) u105 105),(R (R Z2342 u101 101) u105 105)⟩,⟨Z3229,Z7604,Z3229,Z3229⟩⟩,⟨⟨Z777,Z4620,Z777,Z777⟩,⟨Z1712,Z5834,Z1712,Z1712⟩,⟨(R u112 Z2482 112),Z6891,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3417,Z7784,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3680,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1192,Z5064,Z1192,Z1192⟩,⟨Z2022,(R (R Z6216 u74 74) u118 118),Z2022,Z2022⟩,⟨(R Z2888 u118 118),(R (R Z7150 u37 37) u101 101),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z392,Z3862,Z392,Z392⟩,⟨Z1411,Z5258,Z1411,Z1411⟩,⟨Z2202,(R (R Z6571 u37 37) u101 101),Z2202,Z2202⟩,⟨Z3101,(R (R Z7354 u37 37) u101 101),Z3101,Z3101⟩⟩,⟨⟨Z650,Z4279,Z650,Z650⟩,⟨(R u32 Z1575 32),Z5592,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),Z6739,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3262,(R (R Z7692 u89 89) u118 118),Z3262,Z3262⟩⟩,⟨⟨Z941,Z4719,Z941,Z941⟩,⟨(R (R Z1791 u3 3) u51 51),Z5883,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6939 u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3452,(R (R Z7804 u37 37) u101 101),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3735,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1221 32),Z5110,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),Z6284,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2979,(R Z7217 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z519,Z3883,Z519,Z519⟩,⟨(R u96 Z1451 96),Z5298,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2239 u105 105),(R (R (R Z6604 u37 37) u101 101) u105 105),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3141,Z7413,Z3141,Z3141⟩⟩,⟨⟨Z695,Z4392,Z695,Z695⟩,⟨(R u96 Z1607 96),Z5704,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3323,(R Z7730 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z1014,Z4773,Z1014,Z1014⟩,⟨Z1834,(R Z6004 u105 105),Z1834,Z1834⟩,⟨(R u49 (R u21 Z2688 21) 49),Z7007,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3514,(R Z7821 u105 105),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z303,Z3773,Z303,Z303⟩,⟨Z1310,Z5147,Z1310,Z1310⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6418 u37 37) u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7260 u74 74) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4067,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u21 Z1484 21),Z5409,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2279 112),(R Z6632 u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3181,(R (R Z7467 u37 37) u101 101),Z3181,Z3181⟩⟩,⟨⟨Z746,Z4516,Z746,Z746⟩,⟨(R u96 Z1649 96),Z5750,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z6858 u37 37) u101 101) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3357,(R Z7752 u105 105),Z3357,Z3357⟩⟩,⟨⟨(R u21 Z1050 21),Z4903,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1863,(R Z6102 u74 74),Z1863,Z1863⟩,⟨Z2789,(R Z7030 u118 118),Z2789,Z2789⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3642,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1151 21),Z5001,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1977,(R Z6172 u74 74),Z1977,Z1977⟩,⟨(R Z2839 u115 115),(R Z7132 u118 118),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z3842,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1385,Z5224,Z1385,Z1385⟩,⟨(R Z2183 u105 105),(R (R Z6537 u37 37) u101 101),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3067,(R (R Z7285 u74 74) u118 118),Z3067,Z3067⟩⟩,⟨⟨Z627,Z4200,Z627,Z627⟩,⟨(R u32 Z1535 32),Z5537,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2347 u101 101) u105 105),Z6692,(R (R Z2347 u101 101) u105 105),(R (R Z2347 u101 101) u105 105)⟩,⟨Z3235,(R (R Z7608 u37 37) u101 101),Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4643,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5853,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2487 112),(R (R (R Z6909 u37 37) u74 74) u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3424,(R Z7790 u118 118),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3699,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R Z1196 u85 85),Z5068,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2026 u101 101),(R Z6226 u74 74),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u113 Z2921 113),Z7161,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z405,Z3868,Z405,Z405⟩,⟨(R u32 Z1420 32),Z5262,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2208,Z6580,Z2208,Z2208⟩,⟨Z3107,(R (R Z7362 u37 37) u101 101),Z3107,Z3107⟩⟩,⟨⟨Z666,Z4299,Z666,Z666⟩,⟨(R u32 Z1579 32),Z5624,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7704 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4731,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5934 u118 118),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2671,(R Z6983 u89 89),Z2671,Z2671⟩,⟨Z3460,(R (R (R Z7808 u37 37) u101 101) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z282,Z3756,Z282,Z282⟩,⟨(R u96 Z1236 96),Z5127,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),(R (R Z6318 u37 37) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,(R (R Z7238 u74 74) u89 89),Z2988,Z2988⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3975,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5306,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z6610 u37 37) u101 101) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3154,(R (R (R Z7436 u37 37) u89 89) u101 101),Z3154,Z3154⟩⟩,⟨⟨(R Z720 u74 74),Z4407,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1628 32),Z5720,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),(R Z6843 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3327,Z7738,Z3327,Z3327⟩⟩,⟨⟨(R u82 Z1018 82),Z4805,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1844,Z6014,Z1844,Z1844⟩,⟨(R u113 Z2718 113),(R (R Z7012 u37 37) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3521,(R Z7831 u105 105),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z314,Z3795,Z314,Z314⟩,⟨Z1326,Z5164,Z1326,Z1326⟩,⟨Z2141,(R Z6432 u118 118),Z2141,Z2141⟩,⟨Z3032,(R (R (R Z7266 u37 37) u74 74) u101 101),Z3032,Z3032⟩⟩,⟨⟨Z565,Z4095,Z565,Z565⟩,⟨Z1508,Z5417,Z1508,Z1508⟩,⟨(R u112 Z2286 112),(R Z6646 u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3191,Z7484,Z3191,Z3191⟩⟩,⟨⟨Z761,Z4539,Z761,Z761⟩,⟨(R u96 Z1653 96),Z5764,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),(R (R Z6862 u37 37) u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3380,(R (R (R Z7769 u37 37) u101 101) u105 105),Z3380,Z3380⟩⟩,⟨⟨(R u21 Z1062 21),Z4912,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z1870,(R (R Z6137 u37 37) u101 101),Z1870,Z1870⟩,⟨Z2807,(R (R Z7042 u74 74) u89 89),Z2807,Z2807⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4928,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z1942,Z6146,Z1942,Z1942⟩,⟨Z2821,(R (R Z7060 u37 37) u101 101),Z2821,Z2821⟩⟩,⟨⟨(R Z323 u3 3),Z3813,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5184,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2150,(R (R (R Z6501 u37 37) u89 89) u101 101),Z2150,Z2150⟩,⟨(R Z3047 u115 115),(R (R (R Z7271 u37 37) u74 74) u101 101),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z591,Z4111,Z591,Z591⟩,⟨(R (R Z1517 u85 85) u89 89),Z5459,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2307,Z6660,Z2307,Z2307⟩,⟨(R Z3210 u118 118),Z7594,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z767,Z4583,Z767,Z767⟩,⟨(R u96 Z1658 96),Z5807,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),(R Z6867 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3393,(R (R Z7774 u37 37) u101 101),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3651,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u21 Z1164 21),Z5057,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2001 u37 37),(R Z6200 u74 74),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2862,Z7143,Z2862,Z2862⟩⟩,⟨⟨Z375,Z3854,Z375,Z375⟩,⟨Z1404,Z5235,Z1404,Z1404⟩,⟨(R Z2188 u74 74),Z6548,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3080,Z7323,Z3080,Z3080⟩⟩,⟨⟨Z638,Z4232,Z638,Z638⟩,⟨(R u96 Z1557 96),Z5562,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R Z6714 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3251,(R Z7615 u105 105),Z3251,Z3251⟩⟩,⟨⟨(R u82 Z920 82),Z4664,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5865,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u113 Z2518 113),Z6917,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,(R (R (R Z7797 u37 37) u101 101) u105 105),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z261,Z3708,Z261,Z261⟩,⟨(R u32 Z1203 32),Z5077,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),(R (R Z6264 u37 37) u101 101),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2959,Z7170,Z2959,Z2959⟩⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨(R u32 Z1431 32),Z5267,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2232,Z6590,Z2232,Z2232⟩,⟨Z3115,(R (R Z7373 u37 37) u101 101),Z3115,Z3115⟩⟩,⟨⟨Z671,Z4359,Z671,Z671⟩,⟨(R u96 Z1600 96),Z5662,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),Z6770,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7709 u37 37) u89 89) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4742,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1821,Z5992,Z1821,Z1821⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6991 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3500,(R (R Z7813 u37 37) u101 101),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z293,Z3762,Z293,Z293⟩,⟨(R u96 Z1245 96),Z5140,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2071 112),Z6336,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2997 u114 114),(R (R Z7246 u74 74) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z542,Z4027,Z542,Z542⟩,⟨Z1476,Z5371,Z1476,Z1476⟩,⟨(R u48 Z2259 48),(R (R Z6618 u37 37) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,Z7460,Z3163,Z3163⟩⟩,⟨⟨Z737,Z4455,Z737,Z737⟩,⟨(R u32 Z1642 32),Z5743,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),(R Z6851 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3337,(R (R (R Z7743 u37 37) u101 101) u118 118),Z3337,Z3337⟩⟩,⟨⟨(R u82 Z1028 82),Z4848,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1850,(R Z6036 u74 74),Z1850,Z1850⟩,⟨Z2750,(R (R Z7017 u105 105) u118 118),Z2750,Z2750⟩,⟨Z3528,(R Z7845 u118 118),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3619,Z158,Z158⟩,⟨(R u21 Z1105 21),Z4957,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1950,Z6154,Z1950,Z1950⟩,⟨Z2828,(R Z7118 u89 89),Z2828,Z2828⟩⟩,⟨⟨Z336,Z3825,Z336,Z336⟩,⟨Z1371,Z5191,Z1371,Z1371⟩,⟨Z2155,(R Z6510 u89 89),Z2155,Z2155⟩,⟨Z3052,(R (R Z7275 u74 74) u105 105),Z3052,Z3052⟩⟩,⟨⟨(R Z614 u74 74),Z4124,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1521 32),Z5501,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2316 u37 37),Z6670,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3224,Z7601,Z3224,Z3224⟩⟩,⟨⟨Z773,Z4607,Z773,Z773⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5815,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2479 112),Z6879,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3399,(R Z7779 u105 105),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3660,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1181,Z5061,Z1181,Z1181⟩,⟨Z2013,(R (R Z6208 u74 74) u105 105),Z2013,Z2013⟩,⟨Z2873,(R (R (R Z7147 u37 37) u101 101) u118 118),Z2873,Z2873⟩⟩,⟨⟨Z380,Z3859,Z380,Z380⟩,⟨(R Z1408 u89 89),Z5247,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2193,Z6568,Z2193,Z2193⟩,⟨Z3087,Z7330,Z3087,Z3087⟩⟩,⟨⟨Z645,Z4251,Z645,Z645⟩,⟨Z1572,Z5582,Z1572,Z1572⟩,⟨(R u48 Z2363 48),Z6725,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3258,(R Z7625 u118 118),Z3258,Z3258⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4703,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1786 u51 51),Z5870,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨Z2646,Z6931,Z2646,Z2646⟩,⟨Z3445,(R (R (R Z7801 u37 37) u101 101) u105 105),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3719,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1216 32),Z5097,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2041 48),(R Z6276 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7185 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3880,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z5284,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2236 u105 105),(R (R (R Z6601 u37 37) u101 101) u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3131 u57 57),(R Z7380 u105 105),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z679,Z4379,Z679,Z679⟩,⟨(R u96 Z1604 96),Z5687,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),(R (R Z6785 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3320,(R (R Z7715 u89 89) u105 105),Z3320,Z3320⟩⟩,⟨⟨Z999,Z4762,Z999,Z999⟩,⟨Z1830,(R (R Z5999 u37 37) u101 101),Z1830,Z1830⟩,⟨Z2681,Z7000,Z2681,Z2681⟩,⟨Z3506,(R (R Z7817 u37 37) u101 101),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3767,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5144,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2084,Z6344,Z2084,Z2084⟩,⟨Z3006,(R Z7255 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z554,Z4035,Z554,Z554⟩,⟨(R u21 Z1480 21),Z5381,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2273 112),(R (R Z6626 u37 37) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3175,(R (R Z7464 u37 37) u101 101),Z3175,Z3175⟩⟩,⟨⟨Z741,Z4499,Z741,Z741⟩,⟨(R u96 Z1646 96),Z5747,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),Z6855,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3352,(R (R Z7747 u37 37) u101 101),Z3352,Z3352⟩⟩,⟨⟨Z1040,Z4870,Z1040,Z1040⟩,⟨Z1858,(R Z6084 u118 118),Z1858,Z1858⟩,⟨(R Z2757 u50 50),(R Z7021 u105 105),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3637,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4984,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1972 u101 101),Z6162,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R Z2835 u115 115),(R (R Z7129 u37 37) u101 101),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z348 u67 67),Z3830,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1376,Z5211,Z1376,Z1376⟩,⟨Z2162,(R Z6528 u89 89),Z2162,Z2162⟩,⟨Z3060,(R Z7280 u74 74),Z3060,Z3060⟩⟩,⟨⟨Z621,Z4171,Z621,Z621⟩,⟨(R u32 Z1532 32),Z5524,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2343 u101 101) u105 105),(R Z6684 u118 118),(R (R Z2343 u101 101) u105 105),(R (R Z2343 u101 101) u105 105)⟩,⟨Z3232,(R (R (R Z7605 u37 37) u101 101) u105 105),Z3232,Z3232⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4628,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,Z5837,Z1723,Z1723⟩,⟨(R u112 Z2483 112),(R (R Z6893 u37 37) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3418,Z7786,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3682,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1193,Z5065,Z1193,Z1193⟩,⟨Z2023,(R Z6220 u74 74),Z2023,Z2023⟩,⟨(R Z2890 u118 118),(R (R Z7151 u37 37) u101 101),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z401,Z3863,Z401,Z401⟩,⟨(R Z1412 u89 89),Z5259,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2203,(R (R Z6572 u37 37) u101 101),Z2203,Z2203⟩,⟨Z3103,(R Z7355 u105 105),Z3103,Z3103⟩⟩,⟨⟨Z651,Z4283,Z651,Z651⟩,⟨(R u32 Z1576 32),Z5597,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),(R (R Z6740 u37 37) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3264,(R (R (R Z7697 u37 37) u89 89) u101 101),Z3264,Z3264⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4720,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1796,(R Z5887 u74 74),Z1796,Z1796⟩,⟨(R (R Z2650 u50 50) u51 51),Z6945,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3454,(R (R Z7805 u37 37) u101 101),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z276,Z3737,Z276,Z276⟩,⟨(R u96 Z1229 96),Z5116,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),Z6288,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2982,(R (R (R Z7219 u37 37) u74 74) u101 101),Z2982,Z2982⟩⟩,⟨⟨Z522,Z3884,Z522,Z522⟩,⟨(R u96 Z1452 96),Z5303,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2240,(R (R Z6606 u37 37) u101 101),Z2240,Z2240⟩,⟨Z3146,(R (R Z7415 u37 37) u101 101),Z3146,Z3146⟩⟩,⟨⟨Z697,Z4396,Z697,Z697⟩,⟨(R u96 Z1608 96),Z5706,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R (R Z6832 u89 89) u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3324,(R (R Z7733 u37 37) u101 101),Z3324,Z3324⟩⟩,⟨⟨(R Z1015 u18 18),Z4774,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1837,Z6006,Z1837,Z1837⟩,⟨(R u49 Z2692 49),(R (R (R Z7009 u37 37) u101 101) u105 105),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3515,(R (R Z7825 u105 105) u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z308,Z3774,Z308,Z308⟩,⟨Z1313,Z5152,Z1313,Z1313⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6420 u37 37) u101 101),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7263 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4068,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1485,Z5410,Z1485,Z1485⟩,⟨(R u112 Z2280 112),(R (R Z6636 u105 105) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3182,Z7477,Z3182,Z3182⟩⟩,⟨⟨Z747,Z4528,Z747,Z747⟩,⟨(R u96 Z1650 96),Z5751,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),(R (R Z6859 u37 37) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3359,(R Z7759 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u21 Z1056 21),Z4904,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1865,(R Z6104 u74 74),Z1865,Z1865⟩,⟨Z2795,Z7033,Z2795,Z2795⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨Z184,Z3644,Z184,Z184⟩,⟨Z1155,Z5007,Z1155,Z1155⟩,⟨Z1983,(R Z6183 u74 74),Z1983,Z1983⟩,⟨Z2840,Z7133,Z2840,Z2840⟩⟩,⟨⟨Z353,Z3847,Z353,Z353⟩,⟨Z1394,Z5225,Z1394,Z1394⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z6538 u37 37) u101 101),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3074,(R Z7288 u74 74),Z3074,Z3074⟩⟩,⟨⟨Z628,Z4204,Z628,Z628⟩,⟨(R u96 Z1546 96),Z5540,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,Z6698,Z2348,Z2348⟩,⟨Z3236,(R (R Z7609 u37 37) u101 101),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4652,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5859,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u49 Z2500 49),(R Z6911 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3427,Z7791,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3701,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u85 85),Z5069,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2027 u101 101),(R Z6232 u74 74),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u113 Z2924 113),(R Z7165 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3869,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1424 32),Z5263,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2209,(R Z6582 u118 118),Z2209,Z2209⟩,⟨Z3108,Z7369,Z3108,Z3108⟩⟩,⟨⟨Z667,Z4307,Z667,Z667⟩,⟨(R u32 Z1580 32),Z5643,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),(R (R Z6757 u74 74) u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R (R Z7705 u37 37) u89 89) u101 101) u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z967,Z4732,Z967,Z967⟩,⟨(R (R Z1817 u67 67) u115 115),Z5951,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2672,(R (R (R Z6984 u37 37) u89 89) u101 101),Z2672,Z2672⟩,⟨Z3464,(R (R (R Z7809 u37 37) u101 101) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z283,Z3758,Z283,Z283⟩,⟨(R u96 Z1238 96),Z5133,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),(R (R Z6319 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,(R (R Z7239 u74 74) u89 89),Z2991,Z2991⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3987,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1466,Z5309,Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R (R (R Z6611 u37 37) u101 101) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3155,(R (R Z7439 u89 89) u118 118),Z3155,Z3155⟩⟩,⟨⟨(R Z723 u74 74),Z4411,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1629 32),Z5724,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),Z6845,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3328,Z7739,Z3328,Z3328⟩⟩,⟨⟨(R u82 Z1019 82),Z4807,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1845,Z6018,Z1845,Z1845⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R Z7013 u37 37) u101 101),(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩,⟨Z3522,(R Z7834 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z315,Z3797,Z315,Z315⟩,⟨(R Z1329 u18 18),Z5167,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2143,Z6440,Z2143,Z2143⟩,⟨Z3035,(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),Z3035,Z3035⟩⟩,⟨⟨Z567,Z4096,Z567,Z567⟩,⟨(R (R Z1513 u85 85) u89 89),Z5427,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),(R Z6648 u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3203,(R Z7579 u89 89),Z3203,Z3203⟩⟩,⟨⟨Z762,Z4560,Z762,Z762⟩,⟨(R u96 Z1654 96),Z5767,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),(R Z6863 u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3382,(R (R Z7770 u37 37) u101 101),Z3382,Z3382⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4916,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1924,(R (R Z6138 u37 37) u101 101),Z1924,Z1924⟩,⟨(R Z2809 u51 51),(R Z7043 u74 74),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31903 ok31903)
