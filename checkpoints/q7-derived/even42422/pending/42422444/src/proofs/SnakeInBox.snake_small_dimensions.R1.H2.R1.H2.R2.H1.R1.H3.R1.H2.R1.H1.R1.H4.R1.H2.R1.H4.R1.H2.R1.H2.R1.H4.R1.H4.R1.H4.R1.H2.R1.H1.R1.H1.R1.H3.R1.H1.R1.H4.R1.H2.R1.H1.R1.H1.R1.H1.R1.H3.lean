import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33779 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1116985077504344104) (lf 1204363) (lf 1204363)) (node (lf 7583703057) (lf 8855419026968287068190) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074416656582) (lf 891790796242731022) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298276040562678857908) (lf 8781541976481743814682) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 26939175854093) (lf 1135009371618508858) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639529) (lf 78067741761550) (lf 8120639529) (lf 8120639529)) (node (lf 1098995421161226388) (lf 8781559984283183562766) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1056881) (lf 134148203626534) (lf 1056881) (lf 1056881))) (node (node (lf 50031738724379) (lf 7895981161854204739600) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 1107974029354909722) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 7453376399873705295892) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359067) (lf 1126034055449444402) (lf 3359067) (lf 3359067))) (node (node (lf 3489988645) (lf 8855274910680699322396) (lf 3489988645) (lf 3489988645)) (node (lf 13490512069) (lf 666609713215078412) (lf 13490512069) (lf 13490512069)) (node (lf 137454927306954) (lf 1044942872669356054) (lf 137454927306954) (lf 137454927306954)) (lf 878304192119652376))) (node (node (node (lf 13490266265) (lf 819750800632234030) (lf 13490266265) (lf 13490266265)) (node (lf 31339638579237) (lf 8043618180232095678508) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948559) (lf 8781343811501069385742) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393785) (lf 127550328455204) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10403094675) (lf 954876381639639118) (lf 10403094675) (lf 10403094675)) (node (lf 67624059232283) (lf 88520618442772) (lf 67624059232283) (lf 67624059232283)) (node (lf 103367511432038939215052822) (lf 882786895388655636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3490073) (lf 1107994367903711270) (lf 3490073) (lf 3490073))) (node (node (lf 8043618172539877081226) (lf 7600770210677578252312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564849) (lf 107760797122598) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 9003056024455457079316) (lf 6241755165) (lf 6241755165)) (node (lf 3506545) (lf 9003083073541012045894) (lf 3506545) (lf 3506545))) (node (node (lf 127555698294953) (lf 6420241643651337650206) (lf 127555698294953) (lf 127555698294953)) (node (lf 5235114059) (lf 7305604284502109274124) (lf 5235114059) (lf 5235114059)) (node (lf 16175194287) (lf 1126010965704917014) (lf 16175194287) (lf 16175194287)) (lf 810737553593761820))) (node (node (node (lf 42334217707533) (lf 819754099167117364) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098981675520925844) (lf 7822338323837052616762) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 118211795902611) (lf 891790796242862094) (lf 118211795902611) (lf 118211795902611)) (node (lf 2056315) (lf 1044942872669356068) (lf 2056315) (lf 2056315))) (node (node (lf 117110136283283) (lf 1080983768276009050) (lf 117110136283283) (lf 117110136283283)) (node (lf 137451571470490) (lf 88521021014038) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901717) (lf 882786895388770324) (lf 8120901717) (lf 8120901717)) (node (lf 3457327) (lf 1126030756914511910) (lf 3457327) (lf 3457327))) (node (node (lf 720662262378037388) (lf 6641539521041959993372) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5100863557) (lf 137449758998578) (lf 5100863557) (lf 5100863557)) (node (lf 1876131) (lf 3355738134) (lf 1876131) (lf 1876131)) (lf 3383707)) (node (node (lf 12617908397) (lf 7600869293167915466782) (lf 12617908397) (lf 12617908397)) (node (lf 5167996941) (lf 945832893064986636) (lf 5167996941) (lf 5167996941)) (node (lf 132507124760752) (lf 891797393312612378) (lf 132507124760752) (lf 132507124760752)) (lf 878297595452440606))) (node (node (node (lf 2080514063) (lf 954863187500105782) (lf 2080514063) (lf 2080514063)) (node (lf 65424633159703) (lf 88520081457164) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762089264516544363790356) (lf 7305793436785970806798) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852675792889672658288700) (lf 1071972167417741348) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838725143) (lf 6346391609265000529936) (lf 5838725143) (lf 5838725143)) (node (lf 16980091067) (lf 134151224066070) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 1107966880112754708) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 945866977925742642) (lf 3547567) (lf 3547567))) (node (node (lf 855771900802187406) (lf 8043555121041219354652) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5839118407) (lf 1126015366369067090) (lf 5839118407) (lf 5839118407)) (node (lf 66527500509225) (lf 130849265991702) (lf 66527500509225) (lf 66527500509225)) (lf 963859940119330832)) (node (node (lf 131404458745999) (lf 7822257243650597011486) (lf 131404458745999) (lf 131404458745999)) (node (lf 43435743043599) (lf 5682263785514463297550) (lf 43435743043599) (lf 43435743043599)) (node (lf 65978550091828) (lf 1107970178647638042) (lf 65978550091828) (lf 65978550091828)) (lf 1116982328389730334)))) (node (node (node (node (lf 1597587) (lf 819749701120606252) (lf 1597587) (lf 1597587)) (node (lf 16174686383) (lf 9298239963929923944478) (lf 16174686383) (lf 16174686383)) (node (lf 1071970524325265550) (lf 1071934784021905422) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8054038582) (lf 7748542322750639390746) (lf 8054038582) (lf 8054038582))) (node (node (lf 10035389090458612408334) (lf 954873083104755784) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639129) (lf 88520215904270) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254355) (lf 8781596013080202592270) (lf 65426915254355) (lf 65426915254355)) (node (lf 3547567) (lf 909834881834975270) (lf 3547567) (lf 3547567))) (node (node (lf 87421711769747) (lf 7822230214356251344912) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564855) (lf 8657354788) (lf 1564855) (lf 1564855)) (node (lf 120410617757850) (lf 9002902902068126203924) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375457) (lf 7748542345840383574084) (lf 3375457) (lf 3375457))) (node (node (lf 3691323431) (lf 7822338307344378200092) (lf 3691323431) (lf 3691323431)) (node (lf 15638012103) (lf 693631310174011404) (lf 15638012103) (lf 15638012103)) (node (lf 8389238829) (lf 1126007667169984534) (lf 8389238829) (lf 8389238829)) (lf 954852741401444376))) (node (node (node (lf 13423149208) (lf 927837191689322542) (lf 13423149208) (lf 13423149208)) (node (lf 64324987412517) (lf 9298113870836938735660) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 78067876003854) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445145505848) (lf 137447141064740) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1220629) (lf 1117005968225271886) (lf 1220629) (lf 1220629)) (node (lf 67624193450011) (lf 882786895388745748) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116164807) (lf 1044916484389912596) (lf 135804116164807) (lf 135804116164807)) (node (lf 3440925) (lf 1098989367538040870) (lf 3440925) (lf 3440925))) (node (node (lf 51129237069845) (lf 9150296712871999160344) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548449) (lf 115454224154657) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 84664945688598) (lf 6376087583) (lf 6376087583)) (node (lf 3424633) (lf 9076897078030818508882) (lf 3424633) (lf 3424633))) (node (node (lf 475182) (lf 8043555122140730982430) (lf 475182) (lf 475182)) (node (lf 113813212455051) (lf 76969169682444) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 1126015363751493654) (lf 16040714415) (lf 16040714415)) (lf 900809546141335580))) (node (node (node (lf 112709673787531) (lf 927840490224205876) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 8043744288718243676218) (lf 1499191) (lf 1499191)) (node (lf 8929206034056162730178) (lf 1071934784022036494) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255127610) (lf 1044943972181000228) (lf 8255127610) (lf 8255127610))) (node (node (lf 117110136348821) (lf 5756068777307456864272) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124077) (lf 8657354774) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 1044916484390027284) (lf 8120901657) (lf 8120901657)) (node (lf 3424565) (lf 891820483057057842) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 7526983236581629083676) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 1098986072023400516) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 115454224138262) (lf 1990851) (lf 1990851)) (lf 878288798419763216)) (node (node (lf 103365905588364) (lf 9150395795362336374814) (lf 103365905588364) (lf 103365905588364)) (node (lf 112713566560397) (lf 1107962482066243596) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846332147) (lf 1071941381091786778) (lf 16846332147) (lf 16846332147)) (lf 878304192522305566))) (node (node (node (lf 5301985295) (lf 1080963977066709046) (lf 5301985295) (lf 5301985295)) (node (lf 135252682408119) (lf 88520081686540) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704738771155) (lf 8781532962685419290638) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980590780) (lf 1071984262045827108) (lf 16980590780) (lf 16980590780))) (node (node (lf 48932092846101) (lf 7526983229984559317008) (lf 48932092846101) (lf 48932092846101)) (node (lf 12684992669) (lf 88521021095962) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978075) (lf 909808493555761172) (lf 67626206978075) (lf 67626206978075)) (node (lf 3490121) (lf 1107996566926999602) (lf 3490121) (lf 3490121))) (node (node (lf 1318945) (lf 7527055294175667142684) (lf 1318945) (lf 1318945)) (node (lf 113263121064130) (lf 5682236762817187397644) (lf 113263121064130) (lf 113263121064130)) (node (lf 128108474212521) (lf 107756703334422) (lf 128108474212521) (lf 128108474212521)) (lf 1116982327450206224)) (node (node (lf 1071961176731410574) (lf 9150422816960100646942) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 100949364644900102929465358) (lf 7231790287708884205582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028069) (lf 909811792090644506) (lf 139104933028069) (lf 139104933028069)) (lf 783718705078321192)))) (node (node (node (node (lf 581647) (lf 927836092177694764) (lf 581647) (lf 581647)) (node (lf 11879653521) (lf 7527055302971760164908) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 693632410356760590) (lf 7583965263) (lf 7583965263)) (node (lf 16712130743) (lf 9224281848650087874586) (lf 16712130743) (lf 16712130743))) (node (node (lf 114908697059469) (lf 1117002669690388552) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622837) (lf 909815644944941070) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 9003056021156922195982) (lf 65426781003847) (lf 65426781003847)) (node (lf 3440913) (lf 1098986069003108390) (lf 3440913) (lf 3440913))) (node (node (lf 120409073885339) (lf 7600977371862391160848) (lf 120409073885339) (lf 120409073885339)) (node (lf 516153) (lf 107762944606244) (lf 516153) (lf 516153)) (node (lf 6241869909) (lf 8560199058696801173524) (lf 6241869909) (lf 6241869909)) (node (lf 3490145) (lf 8781695121958818873412) (lf 3490145) (lf 3490145))) (node (node (lf 26940786663461) (lf 8043735265026314502172) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270277) (lf 891789696731103244) (lf 14564270277) (lf 14564270277)) (node (lf 8322121772) (lf 1071965570347876374) (lf 8322121772) (lf 8322121772)) (lf 1116982327987077144))) (node (node (node (lf 13624254603) (lf 963877534318641198) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 7822257255745224917044) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855378520966094717072) (lf 909805195020763150) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905775456473) (lf 115454224252964) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46732801187861) (lf 981901277938794580) (lf 46732801187861) (lf 46732801187861)) (node (lf 8254873627) (lf 945837291111456788) (lf 8254873627) (lf 8254873627)) (node (lf 135254427492550) (lf 1125981278890541076) (lf 135254427492550) (lf 135254427492550)) (node (lf 3359007) (lf 1071972167417741350) (lf 3359007) (lf 3359007))) (node (node (lf 85837127537679366701088780) (lf 7379472332187444281368) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 855787295642878112) (lf 134151224066086) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 106390194915959185433296928) (lf 909811792090447894) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539321)) (node (node (lf 401453) (lf 6862972508620426952734) (lf 401453) (lf 401453)) (node (lf 8634004080183119200394) (lf 945832893064970252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211025) (lf 1099009158747635734) (lf 7584211025) (lf 7584211025)) (lf 963859940924637212))) (node (node (node (lf 112711552868493) (lf 1080962877555081268) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508519) (lf 9298113888429124780108) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 882783596854001678) (lf 1744981) (lf 1744981)) (node (lf 16846119099) (lf 1126008766681628708) (lf 16846119099) (lf 16846119099))) (node (node (lf 954862087519248530) (lf 7822104113566684741648) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074909) (lf 107760797122582) (lf 4094074909) (lf 4094074909)) (node (lf 14564384921) (lf 81367216209940) (lf 14564384921) (lf 14564384921)) (node (lf 3391803) (lf 1098986069003108402) (lf 3391803) (lf 3391803))) (node (node (lf 34636696870927) (lf 8043492070646436053020) (lf 34636696870927) (lf 34636696870927)) (node (lf 954875284611965122) (lf 1071965573770756166) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16443580645) (lf 135247849357334) (lf 16443580645) (lf 16443580645)) (lf 878297594512916496)) (node (node (lf 7449485359) (lf 7896026205547059920926) (lf 7449485359) (lf 7449485359)) (node (lf 114362968260748) (lf 945832893065084940) (lf 114362968260748) (lf 114362968260748)) (node (lf 16846315731) (lf 84665751093274) (lf 16846315731) (lf 16846315731)) (lf 927848736225869854))) (node (node (node (lf 113811198713999) (lf 918836589504331834) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655861) (lf 1098966829160628236) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319253) (lf 7748524301755060109326) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846282943) (lf 1126034055449444388) (lf 16846282943) (lf 16846282943))) (node (node (lf 10330573028833030774804) (lf 9150296708473952649232) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228341815) (lf 891797393312587802) (lf 4228341815) (lf 4228341815)) (node (lf 67626341195803) (lf 1098959680723894292) (lf 67626341195803) (lf 67626341195803)) (node (lf 3457359) (lf 1098993765584617522) (lf 3457359) (lf 3457359))) (node (node (lf 270353) (lf 8043591149838238384156) (lf 270353) (lf 270353)) (node (lf 57729259987013) (lf 7231763265011608305676) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 127550328553494) (lf 136904835670185) (lf 136904835670185)) (lf 756694357796782104)) (node (node (lf 3288719401) (lf 8043699237328807100446) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 8781316789903305113614) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664461525) (lf 1098962979258777626) (lf 139104664461525) (lf 139104664461525)) (lf 900812295390167080)))) (node (node (node (node (lf 1179981587828359182) (lf 1080958479508570156) (lf 1179981587828359182) (lf 1179981587828359182)) (node (lf 3624304691) (lf 9150395803058917769260) (lf 3624304691) (lf 3624304691)) (node (lf 5436416017) (lf 7305604285601620901902) (lf 5436416017) (lf 5436416017)) (node (lf 1117028513516011702) (lf 107756703236132) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 11879456909) (lf 963882481382768716) (lf 11879456909) (lf 11879456909)) (node (lf 9150418326558640242840) (lf 1125988427059118094) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65427317907479) (lf 693635708220522516) (lf 65427317907479) (lf 65427317907479)) (node (lf 3375385) (lf 945864778902454310) (lf 3375385) (lf 3375385))) (node (node (lf 8043492070650799079562) (lf 7526974227183351070744) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 499761) (lf 3355754529) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 8560235087493820203028) (lf 6241820749) (lf 6241820749)) (node (lf 3408241) (lf 8560235114981610897478) (lf 3408241) (lf 3408241))) (node (node (lf 57728185999397) (lf 9150566931048665137180) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 693631310845132812) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7517102126) (lf 945866977925742614) (lf 7517102126) (lf 7517102126)) (lf 756694358065217564))) (node (node (node (lf 909811796654784651) (lf 1080971124630487086) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 134702591025301) (lf 8855392017465150701620) (lf 134702591025301) (lf 134702591025301)) (node (lf 5772050515) (lf 1098956382188896270) (lf 5772050515) (lf 5772050515)) (node (lf 1121531563521933528) (lf 135247849472036) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86321931657363) (lf 981902377450422358) (lf 86321931657363) (lf 86321931657363)) (node (lf 104466222637210) (lf 1098959680723755028) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973401673) (lf 7453178241490100633620) (lf 5973401673) (lf 5973401673)) (node (lf 3490079) (lf 1071984262045827110) (lf 3490079) (lf 3490079))) (node (node (lf 86322065875085) (lf 8043618169236979400728) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 111061479538738) (lf 1728707) (lf 1728707)) (node (lf 14497218720) (lf 1098962979258581014) (lf 14497218720) (lf 14497218720)) (lf 3441021)) (node (node (lf 499757) (lf 9150368773764572102686) (lf 499757) (lf 499757)) (node (lf 5436448843) (lf 76969169698828) (lf 5436448843) (lf 5436448843)) (node (lf 132507192074449) (lf 1126034055449444374) (lf 132507192074449) (lf 132507192074449)) (lf 1134996726765027356))) (node (node (node (lf 918828891648401546) (lf 900819991971561526) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 30239992635415) (lf 88521021857818) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158341) (lf 1044913185855258638) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732084797) (lf 1098989367538040868) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 47830836387863) (lf 6862891436130552741904) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 127550328414230) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 945837291111497748) (lf 16711885001) (lf 16711885001)) (node (lf 3440961) (lf 1071965570347876402) (lf 3440961) (lf 3440961))) (node (node (lf 86441664369572614550798358) (lf 8043537106642709839900) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630279) (lf 1044950569250865185) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 108856349081622) (lf 1908841) (lf 1908841)) (lf 900809545336029200)) (node (node (lf 7449468943) (lf 9297978755151535980574) (lf 7449468943) (lf 7449468943)) (node (lf 44535523139655) (lf 8560172032700990390284) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528305913909) (lf 945840589646381082) (lf 66528305913909) (lf 66528305913909)) (lf 981874339568369694))) (node (node (node (lf 927837190414786698) (lf 981886984287633466) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825639465) (lf 666610818833612814) (lf 3825639465) (lf 3825639465)) (node (lf 134704470204565) (lf 9076689875064563744782) (lf 134704470204565) (lf 134704470204565)) (node (lf 16779165886) (lf 111055640870950) (lf 16779165886) (lf 16779165886))) (node (node (lf 972878685320454292) (lf 6862963493724590800912) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 4228309023) (lf 945844442769276954) (lf 4228309023) (lf 4228309023)) (node (lf 67626072629275) (lf 8560172037099036901396) (lf 67626072629275) (lf 67626072629275)) (node (lf 3424597) (lf 1099005860212703282) (lf 3424597) (lf 3424597))) (node (node (lf 1319057) (lf 7600896313666168111132) (lf 1319057) (lf 1319057)) (node (lf 12101532535098593321028) (lf 9002650696090946486284) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1117020815994978472) (lf 137447141163030) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 878297595049787416)) (node (node (lf 3288702993) (lf 9150512888952648220702) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717255) (lf 78067741671438) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298276040563618513076) (lf 8781532969282489057306) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 954855490918711336))))) (node (node (node (node (node (lf 1335435) (lf 1134999476013858856) (lf 1335435) (lf 1335435)) (node (lf 11879702701) (lf 9150566932148176764958) (lf 11879702701) (lf 11879702701)) (node (lf 936862535504150670) (lf 909805195020648462) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023543) (lf 9002902905366661087258) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 918844286085726280) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639513) (lf 88520215789582) (lf 8120639513) (lf 8120639513)) (node (lf 1098997070629994644) (lf 9002920913168100835342) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3449251) (lf 135247849472038) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 8043555114444149587984) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564859) (lf 1125988427864424474) (lf 1564859) (lf 1564859)) (node (lf 138003407855771) (lf 7748524305053594992660) (lf 138003407855771) (lf 138003407855771)) (node (lf 3391835) (lf 7748524331441874059332) (lf 3391835) (lf 3391835))) (node (node (lf 3490021413) (lf 9150422815860589019164) (lf 3490021413) (lf 3490021413)) (node (lf 128107132035271) (lf 666609714020384780) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389533773) (lf 1071964470836232214) (lf 8389533773) (lf 8389533773)) (lf 900809545872900120))) (node (node (node (lf 11275534480) (lf 837765199141748782) (lf 11275534480) (lf 11275534480)) (node (lf 33538661834789) (lf 8043699245025388494892) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448465) (lf 9002704740385986658318) (lf 14027448465) (lf 14027448465)) (node (lf 66528440295513) (lf 130849265991716) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161191059) (lf 963883580894396494) (lf 14161191059) (lf 14161191059)) (node (lf 4228341811) (lf 81366410862612) (lf 4228341811) (lf 4228341811)) (node (lf 119311441748167) (lf 891794094777614356) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522841) (lf 1126008766681628710) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 7822131139562495524888) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 108856349081633) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 9076897043945958047764) (lf 8389369885) (lf 8389369885)) (node (lf 3539313) (lf 9076897071433748742214) (lf 3539313) (lf 3539313))) (node (node (lf 3959808045) (lf 6862963501421172195358) (lf 3959808045) (lf 3959808045)) (node (lf 6040420427) (lf 7748326142271943819276) (lf 6040420427) (lf 6040420427)) (node (lf 132507191861423) (lf 1044950569250865174) (lf 132507191861423) (lf 132507191861423)) (lf 819744752848519196))) (node (node (node (lf 42334217805837) (lf 837768497676632116) (lf 42334217805837) (lf 42334217805837)) (node (lf 134152768102548) (lf 8043699252721969889338) (lf 134152768102548) (lf 134152768102548)) (node (lf 120410819158163) (lf 909805195020779534) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727731871803) (lf 1098986069003108388) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99516339658901) (lf 1117024659922944112) (lf 99516339658901) (lf 99516339658901)) (node (lf 137451705688218) (lf 10804822038) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973385241) (lf 891794094777729044) (lf 5973385241) (lf 5973385241)) (node (lf 3522863) (lf 1108019656671526950) (lf 3522863) (lf 3522863))) (node (node (lf 846764701413228692) (lf 6715326497336932417564) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5637734469) (lf 945863679390810145) (lf 5637734469) (lf 5637734469)) (node (lf 1990891) (lf 107756703219734) (lf 1990891) (lf 1990891)) (lf 734170311808974864)) (node (node (lf 11812577420) (lf 7822230222052832739358) (lf 11812577420) (lf 11812577420)) (node (lf 5436448837) (lf 1044912086343532556) (lf 5436448837) (lf 5436448837)) (node (lf 1085498367650955440) (lf 909811792090529818) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 810737553727979550))) (node (node (node (lf 25840603766799) (lf 963870386754863158) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730989123407855638) (lf 725164211797442572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 7453367389375915655182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139105067245757) (lf 1098993765584617508) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 47832447049751) (lf 6420178585559972954128) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 134149076582422) (lf 12685058221) (lf 12685058221)) (node (lf 51133398278219) (lf 1125981278890672148) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375433) (lf 1044946171204288562) (lf 3375433) (lf 3375433))) (node (node (lf 87971601793166) (lf 9297933718055750565916) (lf 87971601793166) (lf 87971601793166)) (node (lf 47284235075655) (lf 1108013059601661985) (lf 47284235075655) (lf 47284235075655)) (node (lf 65978214719560) (lf 134148203528214) (lf 65978214719560) (lf 65978214719560)) (lf 963877532305375248)) (node (node (lf 104465417232526) (lf 7896044219945569435678) (lf 104465417232526) (lf 104465417232526)) (node (lf 61029271330891) (lf 666610812592488462) (lf 61029271330891) (lf 61029271330891)) (node (lf 68177573347380) (lf 1125984577425555482) (lf 68177573347380) (lf 68177573347380)) (lf 1134996726899245086)))) (node (node (node (node (lf 106663500726410) (lf 837764099630121004) (lf 106663500726410) (lf 106663500726410)) (node (lf 11879686313) (lf 9298275992726942973982) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 1098956382188781582) (lf 1712209) (lf 1712209)) (node (lf 65978684325942) (lf 8560199061995336056858) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 10035389090458612408332) (lf 963880282359513160) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16711622839) (lf 78073983025166) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254343) (lf 9002956941965119864846) (lf 65426915254343) (lf 65426915254343)) (node (lf 3358983) (lf 945863679390810150) (lf 3358983) (lf 3358983))) (node (node (lf 102815008792731) (lf 7527109330774125920272) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 3355738145) (lf 12819226783) (lf 12819226783)) (node (lf 137453652033690) (lf 9076689878363098628116) (lf 137453652033690) (lf 137453652033690)) (node (lf 3408225) (lf 9224281871739832057924) (lf 3408225) (lf 3408225))) (node (node (lf 3691372583) (lf 8043699236229295472668) (lf 3691372583) (lf 3691372583)) (node (lf 128107132035269) (lf 76968230043660) (lf 128107132035269) (lf 128107132035269)) (node (lf 8322416716) (lf 909835981346619414) (lf 8322416716) (lf 8322416716)) (lf 963859940656201752))) (node (node (node (lf 109962438312080) (lf 927848737299611694) (lf 109962438312080) (lf 109962438312080)) (node (lf 64324987412501) (lf 9298276000423524368428) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948553) (lf 78068681310222) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955257345633878072) (lf 107756703334436) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29139004497941) (lf 1135020366734786638) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840795) (lf 882794047583322132) (lf 3959840795) (lf 3959840795)) (node (lf 118761685926086) (lf 1071938082556788756) (lf 118761685926086) (lf 118761685926086)) (node (lf 3473693) (lf 1107996566926999590) (lf 3473693) (lf 3473693))) (node (node (lf 33537051025421) (lf 9297870665461944008728) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515697) (lf 127554154201126) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 84665750994966) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 9003083092232709718120) (lf 3449251) (lf 3449251))) (node (node (lf 1417261) (lf 9150359766565317345310) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 882782497342259212) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317913600174) (lf 1071984262045827094) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 918823944650850332))) (node (node (node (lf 112711552835723) (lf 954862087988478004) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772796967) (lf 8855419042361449857082) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 1098956382188912654) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599019) (lf 1071965570347876388) (lf 16980599019) (lf 16980599019))) (node (node (lf 810733705035423890) (lf 5829855753602429288464) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094124061) (lf 10804936726) (lf 4094124061) (lf 4094124061)) (node (lf 14564384981) (lf 1071938082556903444) (lf 14564384981) (lf 14564384981)) (node (lf 3359031) (lf 909834881834975282) (lf 3359031) (lf 3359031))) (node (node (lf 17044242358287) (lf 7600770212876601507868) (lf 17044242358287) (lf 17044242358287)) (node (lf 125908377215173) (lf 1126007669787672644) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 127550328438806) (lf 1990819) (lf 1990819)) (lf 756694357259911184)) (node (node (lf 1433647) (lf 9297969747952281223198) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1125976880844161036) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662547) (lf 1098962979258662938) (lf 16443662547) (lf 16443662547)) (lf 900809546275553310))) (node (node (node (lf 43433863667727) (lf 1116992774085738550) (lf 43433863667727) (lf 43433863667727)) (node (lf 16510288055) (lf 882794047046451212) (lf 16510288055) (lf 16510288055)) (node (lf 119311307530389) (lf 9002893891570336563214) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980541628) (lf 1099005860212703268) (lf 16980541628) (lf 16980541628))) (node (node (lf 10330428900450345598996) (lf 7600770206279531741200) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16980091053) (lf 88521021112346) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905995) (lf 945837291111596052) (lf 52232909905995) (lf 52232909905995)) (node (lf 3539273) (lf 1126010965704917042) (lf 3539273) (lf 3539273))) (node (node (lf 270367) (lf 7600842270470639566876) (lf 270367) (lf 270367)) (node (lf 117661167575234) (lf 639588115316588556) (lf 117661167575234) (lf 117661167575234)) (node (lf 136905372803273) (lf 108856349179926) (lf 136905372803273) (lf 136905372803273)) (lf 1134996725959720976)) (node (node (lf 130854635823246) (lf 9297996769550045495326) (lf 130854635823246) (lf 130854635823246)) (node (lf 100949364644900102929432590) (lf 7305577264003856629774) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028053) (lf 945840589646479386) (lf 139104933028053) (lf 139104933028053)) (lf 810740302842593320)))) (node (node (node (node (lf 319511) (lf 954857689941966892) (lf 319511) (lf 319511)) (node (lf 16174686377) (lf 8855220876281263800364) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 693632410490978318) (lf 5436465169) (lf 5436465169)) (node (lf 136905775308983) (lf 8560235090792355086362) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11879456911) (lf 1135017068199903304) (lf 11879456911) (lf 11879456911)) (node (lf 12416524441) (lf 945844441963970574) (lf 12416524441) (lf 12416524441)) (node (lf 47834326425623) (lf 9076842997451894620174) (lf 47834326425623) (lf 47834326425623)) (node (lf 3457297) (lf 1107993268392067110) (lf 3457297) (lf 3457297))) (node (node (lf 120407194820755) (lf 5829873772398985314328) (lf 120407194820755) (lf 120407194820755)) (node (lf 516145) (lf 107760797122596) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 9002920916466635718676) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 8560199086184591867974) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174565) (lf 9298113862040845713436) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638012101) (lf 909804095509020684) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 1098987168514752534) (lf 1957999) (lf 1957999)) (lf 1134996726496591896))) (node (node (node (lf 10403045515) (lf 981880387217866798) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593337380) (lf 7896044232040197341236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 945833992576598030) (lf 1728595) (lf 1728595)) (node (lf 136905641238745) (lf 127550328553508) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 28589181566997) (lf 1080980469741125716) (lf 28589181566997) (lf 28589181566997)) (node (lf 94905178124558541550665754) (lf 945844442366623764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135254360342726) (lf 693635708891643924) (lf 135254360342726) (lf 135254360342726)) (node (lf 3408159) (lf 1098993765584617510) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280084) (lf 7527046284777389129752) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 137449758998566) (lf 1614019) (lf 1614019)) (node (lf 1777873) (lf 945840589646282774) (lf 1777873) (lf 1777873)) (lf 3375485)) (node (node (lf 4094009381) (lf 7600842271570151194654) (lf 4094009381) (lf 4094009381)) (node (lf 8634058123378647646346) (lf 1044912086343516172) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584161873) (lf 1108016358136594454) (lf 7584161873) (lf 7584161873)) (lf 981874339434151964))) (node (node (node (lf 112711552966797) (lf 1116991674574110772) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508503) (lf 9150666042126304673878) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972369477) (lf 891790796242960398) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298289549712696230074) (lf 945866977925742628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 954862087519273109) (lf 5829873768000938803216) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8389107765) (lf 108862456250390) (lf 8389107765) (lf 8389107765)) (node (lf 14564368585) (lf 882786895388786708) (lf 14564368585) (lf 14564368585)) (node (lf 3522875) (lf 909835981346619442) (lf 3522875) (lf 3522875))) (node (node (lf 52228882915343) (lf 8855148809891132719132) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026932878649893058) (lf 1126008769299300422) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241477) (lf 137447141048342) (lf 15638241477) (lf 15638241477)) (lf 810737552788455440)) (node (node (lf 3154436111) (lf 8043600158137004769310) (lf 3154436111) (lf 3154436111)) (node (lf 112713499443340) (lf 1098955282677383180) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007157) (lf 882790193923670042) (lf 2007157) (lf 2007157)) (lf 954852741804097566))) (node (node (node (lf 113811198828687) (lf 927843788759089210) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655849) (lf 1125988426924900364) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771141) (lf 8560181040999756775438) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577847487) (lf 1126035154961088548) (lf 16577847487) (lf 16577847487))) (node (node (lf 12416393365) (lf 9297870661063897497616) (lf 12416393365) (lf 12416393365)) (node (lf 4228341807) (lf 891801247240732698) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694859) (lf 1125981278890770452) (lf 67626072694859) (lf 67626072694859)) (node (lf 3539279) (lf 1108000964973576242) (lf 3539279) (lf 3539279))) (node (node (lf 1319071) (lf 6863008536317934354460) (lf 1319071) (lf 1319071)) (node (lf 57730333745223) (lf 7748272099076415275020) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117024664621449416) (lf 130849266090006) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 774708756306296856)) (node (node (lf 3288719377) (lf 8855355976573503766558) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 9002677718788222386190) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104664461493) (lf 1107970178647736346) (lf 139104664461493) (lf 139104664461493)) (lf 918826693899681832)))) (node (node (node (node (lf 11342651537) (lf 1116987276527599660) (lf 11342651537) (lf 11342651537)) (node (lf 3892740147) (lf 9297969755648862617644) (lf 3892740147) (lf 3892740147)) (node (lf 7583965201) (lf 7453178238191565750286) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 108856349081636) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 1080976071694614604) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 88520618328084) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 81366276554772) (lf 65426780905495) (lf 65426780905495)) (node (lf 3408153) (lf 1044943972181000230) (lf 3408153) (lf 3408153))) (node (node (lf 8043618172539944263826) (lf 8043483061248158040088) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 96718788214909369626001440) (lf 10804936742) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 9002956945263654748180) (lf 8389369941) (lf 8389369941)) (node (lf 3441009) (lf 9002956972751445442630) (lf 3441009) (lf 3441009))) (node (node (lf 10920940896786848227366) (lf 9298140883638609985564) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1663051) (lf 693631310979350540) (lf 1663051) (lf 1663051)) (node (lf 61580100878382) (lf 1071967769371164694) (lf 61580100878382) (lf 61580100878382)) (lf 774708756574732316))) (node (node (node (lf 1155085) (lf 1116988376039227438) (lf 1155085) (lf 1155085)) (node (lf 134702859460757) (lf 9298113875234985246772) (lf 134702859460757) (lf 134702859460757)) (node (lf 6040485971) (lf 1107963581577854990) (lf 6040485971) (lf 6040485971)) (node (lf 1121531563521802424) (lf 137447141163044) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108257235091) (lf 1080981569252753494) (lf 117108257235091) (lf 117108257235091)) (node (lf 137451705696443) (lf 1098966829697499156) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901719) (lf 9002704743684521541652) (lf 8120901719) (lf 8120901719)) (node (lf 3424553) (lf 1099005860212703270) (lf 3424553) (lf 3424553))) (node (node (lf 103914386186389) (lf 6198817663272125448220) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 115459526115378) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1107970178647539734) (lf 1925349) (lf 1925349)) (lf 3473789)) (node (node (lf 368653) (lf 9297942726354516951070) (lf 368653) (lf 368653)) (node (lf 5167996997) (lf 882782497342275596) (lf 5167996997) (lf 5167996997)) (node (lf 132507191877809) (lf 1126035154961088534) (lf 132507191877809) (lf 132507191877809)) (lf 756694358199435294))) (node (node (node (lf 918828892453707914) (lf 918834390481076278) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633258023) (lf 137449759055994) (lf 65424633258023) (lf 65424633258023)) (node (lf 46734814781461) (lf 1071934784022134798) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615709) (lf 1107996566926999588) (lf 8389615709) (lf 8389615709))) (node (node (lf 3691192343) (lf 7600761199080276983824) (lf 3691192343) (lf 3691192343)) (node (lf 12685107381) (lf 127554154201110) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 1044916484390043668) (lf 14564270233) (lf 14564270233)) (node (lf 3473729) (lf 1098987168514752562) (lf 3473729) (lf 3473729))) (node (node (lf 86441664369572614550798350) (lf 6862963500321660567580) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 47834058006599) (lf 1071972167417741345) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 111055640772630) (lf 66528037642313) (lf 66528037642313)) (lf 918823943845543952)) (node (node (lf 61026049777679) (lf 7379535385880762466334) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806795) (lf 8781532961585907662860) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727329169461) (lf 1044919782924927002) (lf 68727329169461) (lf 68727329169461)) (lf 981891931754414110))) (node (node (node (lf 927837191354318991) (lf 981891933633462330) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639449) (lf 88520215674894) (lf 3825639449) (lf 3825639449)) (node (lf 1098997070630109380) (lf 9224263827654508593166) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16510730430) (lf 115454224252966) (lf 16510730430) (lf 16510730430))) (node (node (lf 1269787) (lf 7527046280379342618640) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 1044923634571608090) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357961242) (lf 8781532965983954173972) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3359063) (lf 1108013059601662002) (lf 3359063) (lf 3359063))) (node (node (lf 29140078370853) (lf 7822257242551085383708) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 9076437672385918910476) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846282987) (lf 891820483057057814) (lf 16846282987) (lf 16846282987)) (lf 810737553325326360)) (node (node (lf 7583703085) (lf 9298086841542593069086) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 78067875889166) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298276040563618382004) (lf 9224254827052323602458) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 963862690173468712))))) (node (node (node (node (node (lf 1597579) (lf 783720904101576748) (lf 1597579) (lf 1597579)) (node (lf 11879702697) (lf 9298140884738121613342) (lf 11879702697) (lf 11879702697)) (node (lf 1071971074416656526) (lf 945833992576483342) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 66528440148023) (lf 9076689881661633511450) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10035244966473436872716) (lf 918844288233209928) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12416639157) (lf 88520215805966) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 9224281842053018107918) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 137447141163046) (lf 3482023) (lf 3482023))) (node (node (lf 49481915793435) (lf 9297933711458680799248) (lf 49481915793435) (lf 49481915793435)) (node (lf 12819292335) (lf 2550431777) (lf 12819292335) (lf 12819292335)) (node (lf 138003407790235) (lf 8560181044298291658772) (lf 138003407790235) (lf 138003407790235)) (node (lf 3440987) (lf 8781541999571487998020) (lf 3440987) (lf 3440987))) (node (node (lf 30239724216359) (lf 9297996768450533867548) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 7305577262904345001996) (lf 14027399367) (lf 14027399367)) (node (lf 8389533741) (lf 1098986069003108374) (lf 8389533741) (lf 8389533741)) (lf 918823944382414872))) (node (node (node (lf 13423018128) (lf 900815593925050414) (lf 13423018128) (lf 13423018128)) (node (lf 33538661834773) (lf 9298077842039919706156) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432137) (lf 9076491716680959082510) (lf 14027432137) (lf 14027432137)) (node (lf 66528440295481) (lf 134148203528228) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161240211) (lf 981897979403911246) (lf 14161240211) (lf 14161240211)) (node (lf 4228341787) (lf 88520618459156) (lf 4228341787) (lf 4228341787)) (node (lf 135804250415315) (lf 909808493555531796) (lf 135804250415315) (lf 135804250415315)) (node (lf 3375389) (lf 945866977925742630) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 8043492068447412797464) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548473) (lf 108862456250406) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 9224470996535902896148) (lf 6376087639) (lf 6376087639)) (node (lf 3375481) (lf 8781695125257353756746) (lf 3375481) (lf 3375481))) (node (node (lf 376876) (lf 7379472335485979164702) (lf 376876) (lf 376876)) (node (lf 6040436811) (lf 9224065668171392303116) (lf 6040436811) (lf 6040436811)) (node (lf 16040943823) (lf 1098993765584617494) (lf 16040943823) (lf 16040943823)) (lf 837759151358033948))) (node (node (node (lf 41784394776589) (lf 900818892459933748) (lf 41784394776589) (lf 41784394776589)) (node (lf 134153036538004) (lf 8043708259921224646714) (lf 134153036538004) (lf 134153036538004)) (node (lf 120410953375891) (lf 945833992576614414) (lf 120410953375891) (lf 120410953375891)) (node (lf 8322506842) (lf 909835981346619428) (lf 8322506842) (lf 8322506842))) (node (node (lf 117108525703317) (lf 1135039058432458864) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548349) (lf 2550407190) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 909808493555646484) (lf 8120901705) (lf 8120901705)) (node (lf 3375413) (lf 1126034055449444390) (lf 3375413) (lf 3375413))) (node (node (lf 846764701413228684) (lf 6862900449926877265948) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5637767237) (lf 945863684692525124) (lf 5637767237) (lf 5637767237)) (node (lf 1925315) (lf 108856349065238) (lf 1925315) (lf 1925315)) (lf 734172510832263184)) (node (node (lf 103365905588364) (lf 8043591150937750011934) (lf 103365905588364) (lf 103365905588364)) (node (lf 5167947789) (lf 1071933684510408716) (lf 5167947789) (lf 5167947789)) (node (lf 132506722107568) (lf 945840589646364698) (lf 132506722107568) (lf 132506722107568)) (lf 819744752982736926))) (node (node (node (lf 43432789811215) (lf 963877534855512118) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 76968230133772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400518164) (lf 7748515294555805351950) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980590836) (lf 1108000964973576228) (lf 16980590836) (lf 16980590836))) (node (node (lf 5838921751) (lf 6641539514444890226704) (lf 5838921751) (lf 5838921751)) (node (lf 12685058205) (lf 137449758998550) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978123) (lf 882786895388885012) (lf 67626206978123) (lf 67626206978123)) (node (lf 3424585) (lf 1071967769371164722) (lf 3424585) (lf 3424585))) (node (node (lf 104464343359642) (lf 6715398554930970476572) (lf 104464343359642) (lf 104464343359642)) (node (lf 118211393167559) (lf 5460875833932270125068) (lf 118211393167559) (lf 118211393167559)) (node (lf 65978214719528) (lf 135247849373718) (lf 65978214719528) (lf 65978214719528)) (lf 981874338628845584)) (node (node (lf 130854635831471) (lf 8043618172535514284062) (lf 130854635831471) (lf 130854635831471)) (node (lf 61028197556239) (lf 666610812726706190) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664576213) (lf 882790193923768346) (lf 139104664576213) (lf 139104664576213)) (lf 1135014319085289502)))) (node (node (node (node (lf 188431) (lf 900814494413422636) (lf 188431) (lf 188431)) (node (lf 11879686289) (lf 9297933724652820332584) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 1107963581577740302) (lf 5436465229) (lf 5436465229)) (node (lf 7986659382) (lf 9002920919765170602010) (lf 7986659382) (lf 7986659382))) (node (node (lf 9731956877) (lf 981894680869027912) (lf 9731956877) (lf 9731956877)) (node (lf 12416622761) (lf 882794047180668942) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907539) (lf 9224317870850037137422) (lf 65427317907539) (lf 65427317907539)) (node (lf 3375377) (lf 1044942872669356070) (lf 3375377) (lf 3375377))) (node (node (lf 120407194837147) (lf 7822257235954015617040) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564847) (lf 8657453092) (lf 1564847) (lf 1564847)) (node (lf 137453651968154) (lf 9224263830953043476500) (lf 137453651968154) (lf 137453651968154)) (node (lf 3440993) (lf 8560235113882099269700) (lf 3440993) (lf 3440993))) (node (node (lf 29689901285415) (lf 9298077833243826683932) (lf 29689901285415) (lf 29689901285415)) (node (lf 14027399365) (lf 76968364261388) (lf 14027399365) (lf 14027399365)) (node (lf 8322416684) (lf 945864778902454294) (lf 8322416684) (lf 8322416684)) (lf 981874339165716504))) (node (node (node (lf 9597722763) (lf 954858789453594670) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 8043618181331607306286) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027399313) (lf 882783596853886990) (lf 14027399313) (lf 14027399313)) (node (lf 136905775554793) (lf 108856349179940) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46731190542357) (lf 963886879429279828) (lf 46731190542357) (lf 46731190542357)) (node (lf 8254873651) (lf 909808493555621908) (lf 8254873651) (lf 8254873651)) (node (lf 135254427492562) (lf 1098959680723664916) (lf 135254427492562) (lf 135254427492562)) (node (lf 3490077) (lf 1126010965704917030) (lf 3490077) (lf 3490077))) (node (node (lf 51129237069837) (lf 6641602569237720039448) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 130849265991713) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 882790193923571734) (lf 6376054815) (lf 6376054815)) (node (lf 3473785) (lf 9224480056511715786868) (lf 3473785) (lf 3473785))) (node (node (lf 3288703013) (lf 9297933719155262193694) (lf 3288703013) (lf 3288703013)) (node (lf 8634058124478226456770) (lf 891789696731217932) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974385) (lf 1099005860212703254) (lf 1974385) (lf 1974385)) (lf 927831143905607708))) (node (node (node (lf 95118293082253) (lf 963869287243235380) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772796951) (lf 9150566947541339553850) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929206032956583854226) (lf 1107963581577871374) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980599003) (lf 1098987168514752548) (lf 16980599003) (lf 16980599003))) (node (node (lf 954848893111279762) (lf 6346364587667236257808) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8389107771) (lf 107756703195158) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 1098959680723779604) (lf 14564384969) (lf 14564384969)) (node (lf 3424567) (lf 945863679390810162) (lf 3424567) (lf 3424567))) (node (node (lf 34636696870935) (lf 7822131141761518780444) (lf 34636696870935) (lf 34636696870935)) (node (lf 125908377247941) (lf 945864784204152902) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 130849265975318) (lf 1597603) (lf 1597603)) (lf 774708755769425936)) (node (node (lf 3288719399) (lf 6863008537417445982238) (lf 3288719399) (lf 3288719399)) (node (lf 114362968260804) (lf 882782497342373900) (lf 114362968260804) (lf 114362968260804)) (node (lf 16846348531) (lf 1107970178647621658) (lf 16846348531) (lf 16846348531)) (lf 918823944785068062))) (node (node (node (lf 96217938927759) (lf 1135007172595253302) (lf 96217938927759) (lf 96217938927759)) (node (lf 16510337207) (lf 891801246301208588) (lf 16510337207) (lf 16510337207)) (node (lf 134704470319301) (lf 9224254820455253835790) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846348527) (lf 1126027458379579428) (lf 16846348527) (lf 16846348527))) (node (node (lf 84628054252200188107210772) (lf 8043492064049366286352) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 88521021210650) (lf 16980091037) (lf 16980091037)) (node (lf 52232909905947) (lf 1044916484390141972) (lf 52232909905947) (lf 52232909905947)) (node (lf 3359055) (lf 1044950569250865202) (lf 3359055) (lf 3359055))) (node (node (lf 270365) (lf 8043564128240474112028) (lf 270365) (lf 270365)) (node (lf 117661570228418) (lf 639588115450806284) (lf 117661570228418) (lf 117661570228418)) (node (lf 136905372803241) (lf 111055640870934) (lf 136905372803241) (lf 136905372803241)) (lf 734172511369134104)) (node (node (lf 1450033) (lf 8043681222930297585694) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 7748299121773691174926) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028021) (lf 1044919782925025306) (lf 139104933028021) (lf 139104933028021)) (lf 819747502097350696)))) (node (node (node (node (lf 581655) (lf 963864889196724268) (lf 581655) (lf 581655)) (node (lf 16174686353) (lf 7379508371979579588652) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 693632411296284686) (lf 5436448841) (lf 5436448841)) (node (lf 16577880279) (lf 8781695098869074690074) (lf 16577880279) (lf 16577880279))) (node (node (lf 14026940559) (lf 927853684363739212) (lf 14026940559) (lf 14026940559)) (node (lf 16711622825) (lf 1098966829294845966) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003799) (lf 9003083042754686468110) (lf 65426781003799) (lf 65426781003799)) (node (lf 3490065) (lf 1126007667169984550) (lf 3490065) (lf 3490065))) (node (node (lf 120409073901723) (lf 6346382606463792283672) (lf 120409073901723) (lf 120409073901723)) (node (lf 1056831) (lf 111061479538724) (lf 1056831) (lf 1056831)) (node (lf 8389369947) (lf 9076707892761608142868) (lf 8389369947) (lf 8389369947)) (node (lf 3539297) (lf 9076707920249398837318) (lf 3539297) (lf 3539297))) (node (node (lf 57727112241189) (lf 8043744272225569259548) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077641) (lf 945832893064855564) (lf 15638077641) (lf 15638077641)) (node (lf 62129856700463) (lf 1107994367903711254) (lf 62129856700463) (lf 62129856700463)) (lf 734173611149213724))) (node (node (node (lf 13624270987) (lf 981891932828155950) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 8043618184630142189620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 50033618231379) (lf 1044913185855143950) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641238713) (lf 130849266090020) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46182978224149) (lf 1117009266760155220) (lf 46182978224149) (lf 46182978224149)) (node (lf 138001394393243) (lf 1044923634168954900) (lf 138001394393243) (lf 138001394393243)) (node (lf 1777753) (lf 693635709025861652) (lf 1777753) (lf 1777753)) (node (lf 3440927) (lf 1108000964973576230) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280076) (lf 6862999526919656341528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 107762944606258) (lf 1630403) (lf 1630403)) (node (lf 1777825) (lf 1044919782924828694) (lf 1777825) (lf 1777825)) (lf 3391869)) (node (node (lf 3020201997) (lf 8043564129339985739806) (lf 3020201997) (lf 3020201997)) (node (lf 8634058124478159274122) (lf 1071933684510392332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584161841) (lf 1126030756914511894) (lf 7584161841) (lf 7584161841)) (lf 981891931620196380))) (node (node (node (lf 774704907479523466) (lf 1135006073083625524) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 34638307680295) (lf 88520216551438) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369429) (lf 909805195020877838) (lf 48933972369429) (lf 48933972369429)) (node (lf 2072701) (lf 1044946171204288548) (lf 2072701) (lf 2072701))) (node (node (lf 2080579607) (lf 6346382602065745772560) (lf 2080579607) (lf 2080579607)) (node (lf 4094009373) (lf 111061479538710) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 891794094777745428) (lf 16711885013) (lf 16711885013)) (node (lf 3375425) (lf 945864778902454322) (lf 3375425) (lf 3375425))) (node (node (lf 52231030431771) (lf 9150296715071022415900) (lf 52231030431771) (lf 52231030431771)) (node (lf 1026937276696404162) (lf 945866983227408458) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 3355754518) (lf 16443547845) (lf 16443547845)) (lf 819744752043212816)) (node (node (lf 7449468967) (lf 8855256897381701435422) (lf 7449468967) (lf 7449468967)) (node (lf 114362968211596) (lf 1107962482066341900) (lf 114362968211596) (lf 114362968211596)) (node (lf 68727597867093) (lf 891797393312628762) (lf 68727597867093) (lf 68727597867093)) (lf 963859941058854942))) (node (node (node (lf 783713206245908618) (lf 954865386523361338) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655833) (lf 666610812391161870) (lf 3825655833) (lf 3825655833)) (node (lf 119311307415701) (lf 8781541969884674048014) (lf 119311307415701) (lf 119311307415701)) (node (lf 16779231470) (lf 107756703334438) (lf 16779231470) (lf 16779231470))) (node (node (lf 14563877013) (lf 6420241635954756255760) (lf 14563877013) (lf 14563877013)) (node (lf 4228341791) (lf 891797397272313882) (lf 4228341791) (lf 4228341791)) (node (lf 50033349713947) (lf 7305793440084505690132) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375445) (lf 1126015363751493682) (lf 3375445) (lf 3375445))) (node (node (lf 1319069) (lf 8043600157037493141532) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039095364) (lf 8559928838321111941132) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1117024664621449384) (lf 134148203626518) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 878296495538143256)) (node (node (lf 7583703087) (lf 8043708244528061857822) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 9076464695083194810382) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664330421) (lf 7453367395972985421850) (lf 139104664330421) (lf 139104664330421)) (lf 927833893154439208)))) (node (node (node (node (lf 13490135185) (lf 1135001675037114412) (lf 13490135185) (lf 13490135185)) (node (lf 3892756531) (lf 7379517379178834346028) (lf 3892756531) (lf 3892756531)) (node (lf 14027448525) (lf 7748326143371455447054) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393833) (lf 111055640772644) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14027202705) (lf 1117004868713644108) (lf 14027202705) (lf 14027202705)) (node (lf 4094124083) (lf 725164212334313492) (lf 4094124083) (lf 4094124083)) (node (lf 103366625961301253300994070) (lf 81366410772500) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3424537) (lf 1071965570347876390) (lf 3424537) (lf 3424537))) (node (node (lf 8043618172539944263818) (lf 6420178589958019465240) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564861) (lf 107756703236129) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 9224317874148572020756) (lf 6241820701) (lf 6241820701)) (node (lf 3457393) (lf 8781695123058330501190) (lf 3457393) (lf 3457393))) (node (node (lf 15637815465) (lf 6862945487022662680606) (lf 15637815465) (lf 15637815465)) (node (lf 50033081294923) (lf 693631311784656908) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 1098989367538040854) (lf 16175194347) (lf 16175194347)) (lf 783715955829489692))) (node (node (node (lf 24740957921293) (lf 1135002774548742190) (lf 24740957921293) (lf 24740957921293)) (node (lf 103366442524820) (lf 8043618185729653817398) (lf 103366442524820) (lf 103366442524820)) (node (lf 6040502355) (lf 78068681326606) (lf 6040502355) (lf 6040502355)) (node (lf 1121531562716496056) (lf 891820483057057828) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 99516339626131) (lf 1117010366271782998) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004373065261210) (lf 1098959681596850196) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401625) (lf 81366410887188) (lf 5973401625) (lf 5973401625)) (node (lf 3522857) (lf 1108013059601661990) (lf 3522857) (lf 3522857))) (node (node (lf 103914386186381) (lf 6346391615862070296604) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 127554154201138) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1125984577425457174) (lf 1990885) (lf 1990885)) (lf 3506557)) (node (node (lf 3020201997) (lf 6862999530218191224862) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 891789696731234316) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124957392) (lf 84664945770522) (lf 132507124957392) (lf 132507124957392)) (lf 774708756708950046))) (node (node (node (lf 918828892453732493) (lf 927841589735833654) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65424633258007) (lf 725157614727577612) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158293) (lf 1098956382189010958) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566557) (lf 1126010965704917028) (lf 8389566557) (lf 8389566557))) (node (node (lf 47832447000599) (lf 7822122127965194256400) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107373) (lf 130852689133590) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 1071938082556919828) (lf 16711884953) (lf 16711884953)) (node (lf 3506497) (lf 1107994367903711282) (lf 3506497) (lf 3506497))) (node (node (lf 86441664369572614550765582) (lf 7379472334386467536924) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5302198343) (lf 1098993765584617505) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642281) (lf 115454224154646) (lf 66528037642281) (lf 66528037642281)) (lf 927831143100301328)) (node (node (lf 91277957943850287122137102) (lf 7527109338470707314718) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104534087) (lf 8781596011980690964492) (lf 52232104534087) (lf 52232104534087)) (node (lf 68177774944340) (lf 1071941381091803162) (lf 68177774944340) (lf 68177774944340)) (lf 1080953531370700830))) (node (node (node (lf 927837191354310794) (lf 1080966176089964602) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639541) (lf 725164211931660302) (lf 8120639541) (lf 8120639541)) (node (lf 972894631594852500) (lf 7748542316153569624078) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1056893) (lf 127550328553510) (lf 1056893) (lf 1056893))) (node (node (lf 32437673631771) (lf 7600833256674315042832) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 1071945232335880218) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 9002893894868871446548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3424599) (lf 1099009158747635762) (lf 3424599) (lf 3424599))) (node (node (lf 28590255439909) (lf 7896044218846057807900) (lf 28590255439909) (lf 28590255439909)) (node (lf 119310502125765) (lf 666609712141336588) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 909834881834975254) (lf 16040943819) (lf 16040943819)) (lf 819744752580083736)) (node (node (lf 3288670225) (lf 8043735266125826129950) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 78068681195534) (lf 131405532717199) (lf 131405532717199)) (node (lf 9150688575524852891828) (lf 7453376403172240179226) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 981877088682983464))))) (node (node (node (node (node (lf 1335443) (lf 810742501865848876) (lf 1335443) (lf 1335443)) (node (lf 11879702673) (lf 9150666011339979096094) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074416623758) (lf 1044913185855029262) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8054038614) (lf 9224263834251578359834) (lf 8054038614) (lf 8054038614))) (node (node (lf 82209907429036952849072140) (lf 927851485340483656) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 78068681285646) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587207) (lf 8560235084195285319694) (lf 48934106587207) (lf 48934106587207)) (node (lf 3514795) (lf 891820483057057830) (lf 3514795) (lf 3514795))) (node (node (lf 49481915809819) (lf 7527055287578597376016) (lf 49481915809819) (lf 49481915809819)) (node (lf 12819292319) (lf 10804838436) (lf 12819292319) (lf 12819292319)) (node (lf 137453652033738) (lf 8781541973183208931348) (lf 137453652033738) (lf 137453652033738)) (node (lf 3539291) (lf 9002902928456405270596) (lf 3539291) (lf 3539291))) (node (node (lf 3154452519) (lf 8043681221830785957916) (lf 3154452519) (lf 3154452519)) (node (lf 14564270279) (lf 9002677717688710758412) (lf 14564270279) (lf 14564270279)) (node (lf 7583932461) (lf 1107993268392067094) (lf 7583932461) (lf 7583932461)) (lf 927831143637172248))) (node (node (node (lf 13423149200) (lf 918829992434565166) (lf 13423149200) (lf 13423149200)) (node (lf 29140480991253) (lf 9150539918246993887276) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948557) (lf 9224065669270903930894) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950812216) (lf 135247849373732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 115459056894099) (lf 1080977171206242382) (lf 115459056894099) (lf 115459056894099)) (node (lf 8254906427) (lf 88520618557460) (lf 8254906427) (lf 8254906427)) (node (lf 135804250415303) (lf 945837291111366676) (lf 135804250415303) (lf 135804250415303)) (node (lf 3391773) (lf 1071967769371164710) (lf 3391773) (lf 3391773))) (node (node (lf 33537051025429) (lf 8855148807692109463576) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548465) (lf 108860308766758) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 84664811470870) (lf 6376087631) (lf 6376087631)) (node (lf 3408249) (lf 8781695129655400267858) (lf 3408249) (lf 3408249))) (node (node (lf 475180) (lf 7527046288075924013086) (lf 475180) (lf 475180)) (node (lf 120410416455883) (lf 76968364376076) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 1108000964973576214) (lf 16040943791) (lf 16040943791)) (lf 878304192388087836))) (node (node (node (lf 41784394874893) (lf 918833290969448500) (lf 41784394874893) (lf 41784394874893)) (node (lf 1098981675520925844) (lf 8043735281518988918842) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 133605092909203) (lf 1044913185855160334) (lf 133605092909203) (lf 133605092909203)) (node (lf 68177976049722) (lf 945864778902454308) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 117110136316053) (lf 1135043456478969976) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124085) (lf 10804838422) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 945837291111481364) (lf 5973286937) (lf 5973286937)) (node (lf 3391797) (lf 1126035154961088550) (lf 3391797) (lf 3391797))) (node (node (lf 846764701413179532) (lf 7379409283991684235292) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 117111747322053) (lf 1098986069003108385) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 111055640756246) (lf 1925283) (lf 1925283)) (lf 734173610343907344)) (node (node (lf 12617883788) (lf 8855247890182446678046) (lf 12617883788) (lf 12617883788)) (node (lf 114912724082829) (lf 1098955282677284876) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577896691) (lf 1044919782924910618) (lf 16577896691) (lf 16577896691)) (lf 837759151492251678))) (node (node (node (lf 43433863553039) (lf 981884785264377910) (lf 43433863553039) (lf 43433863553039)) (node (lf 12752191671) (lf 88520081588236) (lf 12752191671) (lf 12752191671)) (node (lf 119311307530437) (lf 8560172033800502018062) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105000128700) (lf 1126015363751493668) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1253401) (lf 6862900443329807499280) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 84664811528218) (lf 16980091061) (lf 16980091061)) (node (lf 51133398212635) (lf 891794094777843732) (lf 51133398212635) (lf 51133398212635)) (node (lf 3457353) (lf 1098989367538040882) (lf 3457353) (lf 3457353))) (node (node (lf 104464343359630) (lf 6862972507520915324956) (lf 104464343359630) (lf 104464343359630)) (node (lf 963883583378350274) (lf 639588114377064460) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 61579698176040) (lf 137447141064726) (lf 61579698176040) (lf 61579698176040)) (lf 1080953530431176720)) (node (node (lf 130853696299150) (lf 8855274911780210950174) (lf 130853696299150) (lf 130853696299150)) (node (lf 61028197523471) (lf 666610813532012558) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576181) (lf 891797393312727066) (lf 139104664576181) (lf 139104664576181)) (lf 774711505823563816)))) (node (node (node (node (lf 319503) (lf 918828892922937388) (lf 319503) (lf 319503)) (node (lf 16174686381) (lf 8043618178033072422952) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 1125977980355657742) (lf 5436465225) (lf 5436465225)) (node (lf 16712130775) (lf 9076707896060143026202) (lf 16712130775) (lf 16712130775))) (node (node (lf 97316511015053) (lf 1080973872671359048) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622745) (lf 891801246435426318) (lf 12416622745) (lf 12416622745)) (node (lf 52232641470487) (lf 8781695092272004923406) (lf 52232641470487) (lf 52232641470487)) (node (lf 3408145) (lf 1071964470836232230) (lf 3408145) (lf 3408145))) (node (node (lf 120407060603027) (lf 8043618164838932889616) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564831) (lf 107756703219745) (lf 1564831) (lf 1564831)) (node (lf 1126020317460381850) (lf 7748542319452104507412) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3473761) (lf 9224317900536851087428) (lf 3473761) (lf 3473761))) (node (node (lf 1384489) (lf 8043708243428550230044) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 76969169567756) (lf 128107668906181) (lf 128107668906181)) (node (lf 7516815404) (lf 1044943972181000214) (lf 7516815404) (lf 7516815404)) (lf 1080953530968047640))) (node (node (node (lf 10403029131) (lf 963865988708352046) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299813) (lf 9150404814656219037748) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948497) (lf 891790796242845710) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554777) (lf 111055640870948) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46732801155093) (lf 963886881576763476) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924949019) (lf 909808497246945300) (lf 67623924949019) (lf 67623924949019)) (node (lf 1108004270019068102) (lf 1107966880112623636) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3522845) (lf 1044950569250865190) (lf 3522845) (lf 3522845))) (node (node (lf 85835946946058649289785356) (lf 6862963498122637312024) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1450145) (lf 134148203528225) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 891797393312530454) (lf 6375989279) (lf 6375989279)) (lf 3506553)) (node (node (lf 3288702989) (lf 6641611579735509680158) (lf 3288702989) (lf 3288702989)) (node (lf 8043708269824413548682) (lf 909804095509135372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211049) (lf 1108013059601661974) (lf 7584211049) (lf 7584211049)) (lf 954852741669879836))) (node (node (node (lf 112710479126669) (lf 981883685752750132) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424767508531) (lf 9298140900131284402234) (lf 65424767508531) (lf 65424767508531)) (node (lf 8929206034056095482002) (lf 1125977980355788814) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 1107994367903711268) (lf 16980598971) (lf 16980598971))) (node (node (lf 954862087250813074) (lf 7526956208386795044880) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4094074925) (lf 107762944606230) (lf 4094074925) (lf 4094074925)) (node (lf 16711885015) (lf 1125981278890655764) (lf 16711885015) (lf 16711885015)) (node (lf 3359035) (lf 1071964470836232242) (lf 3359035) (lf 3359035))) (node (node (lf 52228882915351) (lf 7895918118056491204636) (lf 52228882915351) (lf 52228882915351)) (node (lf 8412670172896167502018) (lf 1044943972181000225) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1089999767986520226) (lf 134148203511830) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 783715955024183312)) (node (node (lf 3288719375) (lf 7379517371482252951582) (lf 3288719375) (lf 3288719375)) (node (lf 936861435992506508) (lf 891789696731332620) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577880275) (lf 1125984577425539098) (lf 16577880275) (lf 16577880275)) (lf 927831144039825438))) (node (node (node (lf 113810124972175) (lf 900822190994817082) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515577) (lf 909815644810723340) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 7453376396575170412558) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846348479) (lf 1099009158747635748) (lf 16846348479) (lf 16846348479))) (node (node (lf 10330573028833030774806) (lf 8855148803294062952464) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 9298010295745849426076) (lf 882794047985975322) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 52232909840411) (lf 1071938082557018132) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440975) (lf 1071972167417741362) (lf 3440975) (lf 3440975))) (node (node (lf 270361) (lf 6862999529118679597084) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 639588116256112652) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 115454224252950) (lf 132506789159081) (lf 132506789159081)) (lf 734173610880778264)) (node (node (lf 3288719405) (lf 7600977379558972555294) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967755) (lf 8559955861018387841038) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905641074869) (lf 1071941381091901466) (lf 136905641074869) (lf 136905641074869)) (lf 837761900606865448)))) (node (node (node (node (lf 581671) (lf 981879287706239020) (lf 581671) (lf 581671)) (node (lf 32439284441139) (lf 7822230229749414133804) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 7231817309306648477710) (lf 7583965257) (lf 7583965257)) (node (lf 16577650871) (lf 3355754532) (lf 16577650871) (lf 16577650871))) (node (node (lf 114910844559503) (lf 954875282128011340) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622809) (lf 1107974028549603342) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907527) (lf 9224480000436622770190) (lf 65427317907527) (lf 65427317907527)) (node (lf 3522833) (lf 909835981346619430) (lf 3522833) (lf 3522833))) (node (node (lf 6862900449933387776138) (lf 6862891440528599253016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 499769) (lf 127550328438817) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 9224281845351552991252) (lf 6241869853) (lf 6241869853)) (node (lf 3375473) (lf 9224281872839343685702) (lf 3375473) (lf 3375473))) (node (node (lf 57727649128485) (lf 8855419025868775440412) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638143177) (lf 1107962482066112524) (lf 15638143177) (lf 15638143177)) (node (lf 7517102158) (lf 1126008766681628694) (lf 7517102158) (lf 7517102158)) (lf 878288799225069596))) (node (node (node (lf 13624369291) (lf 1080959579020197934) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593222676) (lf 7896161325630509187124) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 49483795300435) (lf 1071934784022020110) (lf 49483795300435) (lf 49483795300435)) (node (lf 136905641107641) (lf 134148203626532) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 46182978256917) (lf 1135023665269669972) (lf 46182978256917) (lf 46182978256917)) (node (lf 138001528610971) (lf 1071945231933227028) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401685) (lf 693635709831168020) (lf 5973401685) (lf 5973401685)) (node (lf 3473695) (lf 1126015363751493670) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663781805736230924) (lf 7527109335172172431384) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 108862456250418) (lf 1663171) (lf 1663171)) (node (lf 1712289) (lf 1071941381091704854) (lf 1712289) (lf 1712289)) (lf 3416479)) (node (node (lf 368677) (lf 8855220868584682405918) (lf 368677) (lf 368677)) (node (lf 1679437) (lf 1098955282677268492) (lf 1679437) (lf 1679437)) (node (lf 111225898279995991730552880) (lf 1108019656671526934) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 1080953531236483100))) (node (node (node (lf 918820095555379338) (lf 837769597188259894) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 34638307680279) (lf 88520619204628) (lf 34638307680279) (lf 34638307680279)) (node (lf 51132995625029) (lf 945833992576712718) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615733) (lf 1071967769371164708) (lf 8389615733) (lf 8389615733))) (node (node (lf 30238650343447) (lf 6420169578360718196752) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 115459526115350) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 909808493555662868) (lf 14564368537) (lf 14564368537)) (node (lf 3408193) (lf 1044943972181000242) (lf 3408193) (lf 3408193))) (node (node (lf 86440483642843358226989070) (lf 9297870667660967264284) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1026937276964839618) (lf 1044946175029739594) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 134155989721284) (lf 107756703236118) (lf 134155989721284) (lf 134155989721284)) (lf 837759150552727568)) (node (node (lf 7449600047) (lf 9150404802561591132190) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 1125976880844259340) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 909811792090546202) (lf 68727597867061) (lf 68727597867061)) (lf 963877533244899358))) (node (node (node (lf 927828394321764490) (lf 963872585778118714) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639543) (lf 725160913396727822) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771093) (lf 9002902898769591320590) (lf 134704738771093) (lf 134704738771093)) (node (lf 16779231422) (lf 108856349179942) (lf 16779231422) (lf 16779231422))) (node (node (lf 14564139161) (lf 6641602564839673528336) (lf 14564139161) (lf 14564139161)) (node (lf 4228309039) (lf 909815645750247450) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694811) (lf 7748515297854340235284) (lf 67626072694811) (lf 67626072694811)) (node (lf 3391829) (lf 1071984262045827122) (lf 3391829) (lf 3391829))) (node (node (lf 1319065) (lf 7527109337371195686940) (lf 1319065) (lf 1319065)) (node (lf 12101532535098593321030) (lf 8781289767206029213708) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1080992018976014504) (lf 135247849472022) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 783715955561054232)) (node (node (lf 3288703017) (lf 8855364983772758523934) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967695) (lf 693632409685639182) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298276040563618513108) (lf 7748515301152875118618) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 927848736896958504)))) (node (node (node (node (lf 13490266257) (lf 810743601377476654) (lf 13490266257) (lf 13490266257)) (node (lf 1482805) (lf 7527109346167288709164) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 8559982882616152113166) (lf 14027448521) (lf 14027448521)) (node (lf 66528440393817) (lf 115454224154660) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7674638256168252850316) (lf 1135019267223158860) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8254890043) (lf 81366276644884) (lf 8254890043) (lf 8254890043)) (node (lf 103367511432038939215151126) (lf 81367216078868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3473689) (lf 1098987168514752550) (lf 3473689) (lf 3473689))) (node (node (lf 8043618171440365453450) (lf 6862900447727854010392) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564857) (lf 107762944606246) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 8781695095570539806740) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 9076843028238220197958) (lf 3482023) (lf 3482023))) (node (node (lf 15637881001) (lf 8043537107742221467678) (lf 15637881001) (lf 15637881001)) (node (lf 49483258363979) (lf 7231817308207136849932) (lf 49483258363979) (lf 49483258363979)) (node (lf 16175194319) (lf 1107996566926999574) (lf 16175194319) (lf 16175194319)) (lf 878297595318222876))) (node (node (node (lf 42333143965709) (lf 1135014320159031342) (lf 42333143965709) (lf 42333143965709)) (node (lf 134153036562613) (lf 8043681238323460374586) (lf 134153036562613) (lf 134153036562613)) (node (lf 120410953392339) (lf 882783596853903374) (lf 120410953392339) (lf 120410953392339)) (node (lf 1121530463204868280) (lf 945863679390810148) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 117108525670547) (lf 1135024764781297750) (lf 117108525670547) (lf 117108525670547)) (node (lf 1126004373065261210) (lf 1125988427461771284) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385289) (lf 81367216193556) (lf 5973385289) (lf 5973385289)) (node (lf 3359023) (lf 1099009158747635750) (lf 3359023) (lf 3359023))) (node (node (lf 103914386137229) (lf 6420178592157042720796) (lf 103914386137229) (lf 103914386137229)) (node (lf 46184589230149) (lf 134151224066098) (lf 46184589230149) (lf 46184589230149)) (node (lf 1876163) (lf 2550431766) (lf 1876163) (lf 1876163)) (lf 3539325)) (node (node (lf 103365905588364) (lf 7527082316872943042590) (lf 103365905588364) (lf 103365905588364)) (node (lf 6241755211) (lf 909804095509151756) (lf 6241755211) (lf 6241755211)) (node (lf 132507124957360) (lf 84665751076890) (lf 132507124957360) (lf 132507124957360)) (lf 783715955963707422))) (node (node (node (lf 1171471) (lf 927848737836482614) (lf 1171471) (lf 1171471)) (node (lf 65425170161703) (lf 725160913262510092) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135043605) (lf 1125977980355887118) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566525) (lf 1044950569250865188) (lf 8389566525) (lf 8389566525))) (node (node (lf 3691241495) (lf 8043483056850111528976) (lf 3691241495) (lf 3691241495)) (node (lf 12685107357) (lf 134148203487254) (lf 12685107357) (lf 12685107357)) (node (lf 9150562459341049888920) (lf 1098959680723795988) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3522881) (lf 1126008766681628722) (lf 3522881) (lf 3522881))) (node (node (lf 105014032031887) (lf 7527046286976412385308) (lf 105014032031887) (lf 105014032031887)) (node (lf 5839069255) (lf 1098993768604794962) (lf 5839069255) (lf 5839069255)) (node (lf 62129453998121) (lf 127550328455190) (lf 62129453998121) (lf 62129453998121)) (lf 927848735286345744)) (node (node (lf 131403519221903) (lf 7600896314765679738910) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197556295) (lf 666610811652964366) (lf 61028197556295) (lf 61028197556295)) (node (lf 68177774944308) (lf 1098962979258679322) (lf 68177774944308) (lf 68177774944308)) (lf 1080971123556745246))) (node (node (node (lf 1187857) (lf 1116994973108994106) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 693632416597884942) (lf 3825541145) (lf 3825541145)) (node (lf 1098997070630109332) (lf 8560199055398266290190) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1056889) (lf 130849266090022) (lf 1056889) (lf 1056889))) (node (node (lf 50029859676187) (lf 7822194185559232315408) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 1098966830100152346) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855819) (lf 9224254823753788719124) (lf 138003407855819) (lf 138003407855819)) (node (lf 3539287) (lf 1108019656671526962) (lf 3539287) (lf 3539287))) (node (node (lf 2953117733) (lf 8043618171436002656284) (lf 2953117733) (lf 2953117733)) (node (lf 128106595147973) (lf 666609713080860684) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250187) (lf 945863679390810134) (lf 16846250187) (lf 16846250187)) (lf 837759151089598488)) (node (node (lf 7583703081) (lf 8043744273325080887326) (lf 7583703081) (lf 7583703081)) (node (lf 131405532684431) (lf 882783596853772302) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298262528114529304756) (lf 8560181047596826542106) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 1080956280485314600))))))
set_option maxRecDepth 524288 in
private def p33779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a7c59185c90636194c36f86550dc2164438a83b91f550db62bd8c4b150a31042e4833506d6194c1b686551f1616441dd8c3e80d30e9403486f48ddb41646ac46e39c2e1b8c12e8d3e8dc71834367c4951a7d061e0c386cf1dc6413c71746cf84b61b8c82e825b1cae394c00b800f00261bb461886cf08791b8e82881d304b6395c7298c310c1a1b3e242849120b239120c3c1870d9e3bb48278e308d9f418c36786d5836e0692367ce331c6a2c2c58681a5035206c40dc86e304be094418d86d50dbe1d0437086cf0e2a0acc27a843d08760e8c24684890a320ee429846e3834a005c00780130dda1b8a831d05120c5419e0c2817ea0a306dc828506383a638d461590630c1a09846a050658daa0c6a831c48509224164716505d831a06940bd8218a0af0c6c37086dea02306547a481a302fd061e82a9057030e2a060098d48830f096c82a8187002e003c00986e31a9a1bb682e860c8dc706ec0d5843d08760e8c1d2848d09120edc1dc83bf0776161c1f586f10dda1c7c3a0870f0dc60dd42b1901114ca2a04830c02d011a01620c3c25b20aa061c82fc0131a99061e0d281d30af6061c3068491092a4176242843520ba30bc19a836b06de0e041a18c2ca0bb351482cc33520b1061e0e9843d07460e942468491091210341dd83d707d61bb43a086e30396061c1ba856720b716b42d54e49802e06340078e49031e30d47f4c08d1fd141661ff836ca0af41540098d4aa0ab06dc829c1a520a3061c0bf46f5874610f41d29051081a123424883eb1ec61bd2828c3a3087a10ec1df83bb09121192827c195036e05fa826c4f30749412e0ea8c4683d716bc74d41e783ce0c840f550498e2e1afe3a086bea08f0abc10e504589c20e92821c22902f9410630e860aa07f195c2ee503d836e069a81dc227030540e6270843ca06f195c323503589ee10f2819c1b5034d40c627b8493087940be12c821ca05b015c0848074a0570ac40d4491186e20d02483c907122201ac474502980ca019c4da502789f20e8a375c16d015a09fc07846a38dd61a8a2f2c5e50be2153a812c20d013d408e07980cea0430bb43344f93883a3e4a80fc4250a7116de34085b6a03b10b404f414782ea051a80dc20d0389406635886989f87154c7e15017899a107c29c50158ad615b4013501382d610340358fcb8a623f2c0ae50118cfe1304298500f82da0b2c0808132a01b12f406c80ec85ab05b416a803d026d402e114823119cd40262e58339014611c4226500789a203e2802c0a90481400e1e88350a0030f2401880568d2f1a5c375c6e10dd53f26056851d1f913ffe39086958e261a527fec2010836021a7fdc5c71ff315442a74ff7866a0e041a94ff582de0a0c26480ed1fa618aa7f9c73d0d5b1c4c3564ff1870200a27f7c5550a9d3fb619a854e9fd70d1c1ea4fe98702009a7f3c2b1034d3f961c080248d4f13040b68283015a1a9c0994fb985b2148c3308fb90c4d3f8e0e0805c9f9305bc7e44fe1863603bc36c869d8e561a727efc0a100153f7636c831a9fb7154c2b94fa79f4e0c6a7ecc16f01e2022c7ebc69d0e561a42365c7410d953e0e7c181349fab0a0c31380f11fa71cbc350c7130d413f4601a800a9f5b02847d64fcf8146112a7e6c531010e1a143874fcb8d621c22349c08d08051a1634286928d631d043584fc981e21a6c09b4fc7890a10e2364c6c904693f1606485f69f870e4c1a946898d121a5a12ac2551ed11a9e078869b8d4e1cdc34d471d8d0a1c72373c72d0c031c7c37345fb8c0214f42fd471b8dca1cac38d4fc18152120a35ec6890d793efe2aa83569f7b00c40054fbb806e002a7dcc7270e6b1cdc39a473988c61bdc39346c98d921cac39c4fb78d121a8a7dac03302413ece1de83a29f63052c4f24faf814a3eb6019800a92c708c40c1495b92b60b34164896292b7256c16b89849f5719fc25d85250a613ea618d86291f4f1a0c36c4fa5866a0db27d1c1d317753e862a983569f3f00bc02c47118a621c4423240bd85ca05d405e810f02853e760ba85389f370c141334f9986560c7c0f14f978b92153a08ec02f0015046e08e800102353e5621585c49f270e9c2014f918142032a36bc6d706353e3e2d7859a9f17107c7c585389f1b0e9c1e8435586660d527c5c37d08053e2619a800a9f0f09646704f85805e0152394c6890e291a0e34187289f0714c435387370e153e062888525096e10d429884610e231c2c37bc7370ded1a1e34387110a613dfe72784931cc9397673384f51cb91b1e39b86c6846f08dc18d86c70e6e1b5a7bec55306a93dee2b8863e9ef3082c17181be9eef0d1c23d4f758b9a153a7b9c2e3047d05860b981609ee30aac73a4f6f8e821b3a7b6c57b0a9d0d9e19a83669ed71cdc3534f698d0216dc18d871d0e3e1b6a7b3c67d0d02163237dc7410df53d9638b8f638e821bb27b0c3d707493d7e1f083a49ebb08a40c14f5b866e0f241ab40c18182002a7acc12502093d5e242843c8acb063c2b24f558bb610ea7a9c2ab1e913d460ea81a49e9f11641a24f4d87820e8a05bc125016d3d2e051800a9e93096c10e4f478452086a7a2c22b04353d0e01680789e830edc1d14f3f87760e8a79ec2ab04393cee016808d00f13ce61ef859a9e6f151c2a28f35805a002a799c08d07a13cc60ea81a89e5f105c0ff855f0b6d) (ReplayFast.packedGroup 6 0x180c1db843908a20d5c1a8855506de0e341c890dd0b7a12bc31c8e9b03d63a7c30e8a52a1bb0f7c1b1507fa18241fc855c55306fe0da41eb90aaa0ff06dc0d2806920fe43361d085950b1d41fe1db843908a241fa85ac1b72169430624a8491217a356221bd0c1086e433400990dd001e438c87290eb87120da2874cb13161e4192873c6b9063543961eb83ff20da30b2866d0c1086e004c86690dd21c7005c6a250e184b63502866d0dd06fe2c341b483f307fe003c54190cca1bf097c12886dea1bb06dc0d290dd20cf419c30650dd890a124424a900d21b235ec86dc38906d543662bd81b71546435e1db86d8964f1bc43854b0d86fe0daa21bd0c1161a2c9c21b90d59c36434600a8d3e886f15ec0db843721aa416e8369050886f43440db857b0aa642ac1eb905b076e0e7421b834ea1a306dc2bd836f0726434486ac3d720b6434e1ce843ca1a30d8c8368e86a19f11441ab4b27961a430459390cf06d20f5c8368e19219e0da41eb85532155433e1b7837f0da63862593c1b71f36069c0d28f670c1a181c13b82f30c82060c0bf82c7042e07c458cc2b316322c9a866c7292197132c29c50c9899e18ea855c3a1076e42741a74b278da21b5a591c6ed0cc21cd438c4b0da18215ec2488489092a12348648e1b036e40347438b0d0b9239dc7ae8e9e961b154c0db81a7073639dc5938b0d06aa0d4c22883b7087613848554b0d96462c32864c48506d63e941bf90c787ae431c0db83a5074240340d381a51ece060c0bf84e307722c7416382f303e209e436f4b0da0ee3354050838b0432087c1148e9f08f22c34068813907a1431e8368e18a18b35541558d28a1873e7408f50c18b2601a42c9839b086642fe3208186a17b121485dc38106d542e600b8dfea16f06ec1e090b5a15642ce27083a2a163087c857c1b7030542b60468026886f114421b50ab834e164414d8220a153124424a8d90a14f0eec852c3a107ae428e1b4836f0da542861c08368a13f18742f05095856e42527a7c3bb1e9d42762288438a1371c742db50998776425e27a83a2856f0ad415b50958b9215ec32986710cc60cc2849c22b04310ade15b8330a123137406747278e4e1cd4330508f860e059a846c21f0bf93cfe2708f3ea117124424a8d44a1133fd41b45087801a30e2842c3bb2107116c1a2500d877640341a25081831e05f2807cf9b074a12148074f6189ea3d841b4507f87020d4283ec36920f70dbc1a0507987fe0da2551c1a50742163c0e58aa2a0ef089c10c507588ba10e282dc1a50b1e072c82d5073876e11441a8507188b610e2837c229043141b61dd83a0a0d70ccc0054fef866617247f7506988b210e2593cdd5164e13d415583a3074a041c0d483bf05f6404a831ce77002a355282ec36f06d1414674380151aad409632a85ad0b15407612e9040a01f0f5c7d2500d886a0e8a803c3bb0689400e0dd83c10b211b8e30e85dd0b06158a034c0690dc53ff67d28ff587ae0e827efc36307420dbc7eac3b706a53f3e01780a10272047a7e4c3c107413efe0068c468da70eec1a0406980d219040db8fbf034a069c7b382f70da63e6c73e8b1903060bdc13882c705663dbc832819702fd1b4e2488489092a12346ac84850da53efe0348fbf0c193f0e2708f609f7f124424a8d59091a122424281b7034a069c1798f670da7060c32082c70da53ee627a83a48da72c647d283d7074a0e8427a84e307720acc36985309f57087c0c14f9b89ea10f2034c069036e069c591c217030501a60db839b00d206923a0c47916451cde19990028e5719f47dc471f8cfe3f5238ac2871f351c4e2618fc88d4f147435346eb89861baa387c67f1fe91c360b7900c8dc300bc7ef462b8cfe18aa314c67f0c5104d60b68134826705b4099412f82da04ba098c16d026104de0b68136810b05c404246278cfe189a045c1710115021e0b8808681e305bc07840ed82de03b2075c16f01d503be0b780ee8cc319f433046d38dc21b4a361c6e10d851abe37086ae8dd31c4c37446b98e261ae2378c71f0de11b0638f86c08dfb1cac37e46f98e561be2372c72b0dc91b3639586cc8e071cdc38146d18e6e1b4200cc74100311c063a087008a631c54298470b8e1e14c2384c70d0a611b7638585308db71c24298431b8dba0c6a345c6db0635006634580189f430ccc79a415982d605620adc16b02b5055e0b58156811305c4044415d82d605727bec17920493dce0bc901c9e5f05dc8034e5782e23ff2597c517201d2c8e1998fbe961b0ccc7d04b0b86723f3a394c3331ef91bd61468f72828705d40a1435386660d4a04fc179013d05060ba8140828b05d40a243b1866e0ec20b3c17302cd05960b9816486a30ccc1a8435786660d5a225c3390895112619c84488ddb1a04797434f86660d3a1b5c33506d50da619a8368889b0ce4226444f8672113a1d6c33707590ed619b83b481f305dc07c43af866e0eba1d9c3370765058e0b981628db30ccc7e146bb83360c6c36c836d8e561aea110c6550ca501a610e829d054608641108229044e01a430684951ac101a614d81cb036e15ec3068485091a124424484950dda01a427084e30c1219fc1b681cf0dea0cd4394858f07422a8e2d683d70b551ca61db83b907762a8c36fc31b0a621ca436f4aa3963a2cbc551855508f20d5a37ac67f09c2)) (q (ReplayFast.packedGroup 6 0xe6c55183b707820efc1dc8bc1011e2b9c1a983510a7a15042aa84511d6617744b1865519b2194c3708508811f2ca40e5836f011e0d8c24b848b08c21b0c298408f87ae0f842d58c451f2a023c7a14461802205fc0f881dc830f061c230806916562d6c52990551d1d2d6e5ad85d10af606dc0d38ecf216a0edc306826104b61b646b44ecf8536128c2bd8ecf06d20fcc7888b1e9ee33dc46e94f1189461744394843f08da194c33583290a713b3e251838306fe2c7a5adc1b7034a181c30d838906d20ffc2cf8fdb16b537e67458c878aa60dfc1a94b2b96562c342e881b70c06069c14d8b3107020da41eb83a1074a0edc2708ff70a7615545edc65316eb19ac18e867a96e33afc4b18cdc9657061c2308b2b06d213342bd81b7034a072c2d58f9508560cbc29c4b2d8c0612b2595c3ff07e60d941eb857b165a128c2e881b7034e0a6c0d283a509c2194c32a858d0c1a181c59581d304c2413c6034b2b82fe15745958538965b06dc0d2806916b60e841db860717b62b9e757861d1d6615541a9418786d60e241b58fa508c206dc0d28b2d07ae0e9427081b7034a069c14d83350af6181c0c385d10e0a112432980070146134c2f2854f0696120a0c3c3ff07ae0e94270829b083e01a41cd8b5b06fa061c573861d190e074c7574187853619040018007030e39ec86182ab1bb1118624290db08c12c7e58f853896b73a2c0e98c6488c312142308ffc96633a3c8278f108dc711b41ab4461873601a42428fa507ae0e94270836b036e069c32084610dc6001c38281871bb20aac73d46e387ae0e94270836f077206dc7b3848500d22cc44b18b7516b61744224844f014611443718d1e96b73c9c5ad8b7096eb174c270836f090a0cd42bd83ff16ea1744224854f0696155a5bac1b712c60ee40d2806916ea2f6e0e9904f190d2dd67578b2916e33e043714b31836e069c14d81a500d22b9c596c3811d9e3a3c8088f10961b01a4758904f1e4d2b9e1eb83a509c20cd41cd857b07fe2c340e98ae7070231aa573c5c91fde194c5738c64961b2c345988f8b1d212c362e48fef0ca63a2c573c5e508911c162e8844e88c30e6c03484851f4a0f5c1d284e106d6107c0db81a7053619042308003000e152c227818721860df474544618c820e6c03484851f4a0f5c1d28525036e069c0d283bf01f613ec38286f909c20dac20f836f07820a6c59683ff15ce19c44b18b0d16e21b8c25b846096e32dd40e98bc2961b059c5864b2d80d20e6c3018b2d080a3ed40af867a965b190405281871d612b9e1cd8069090a3e941eb83a509c20dac0db81a5034e0a6c2bd83ff0ce2059c5868ae71fde3e8c5b84b0d823605d4320802f02423e2c05281871d152b9e5e381d316f12a7e0478054847308e42fe4a6584ba0872367c1bb1751162e2bd82508acf00546a144e387be0e82246c573091310842e04437802a352a12fc20b00b1094e2d7856684a317247fc422d87261ca20f5c4f5087501a612981eb00d208b4320843720be07542448f9b074606940d484e1036206ec0dc829b0b321a04306825b04be09441598f6f21d241948388ae714ca3f3c54f4489890a3ff486e425380d210dc0f5822d20be2c341dd8b0f162612142488489091a38f430090db1c8108b603481b7034a419c034822d074206dc1eb81a503aa07ac21b8485092240347d28f04845b06dc03481a7053606940ea81d3039607ac21b8433076e0f041dd8bdb18d200b4046807900b2015c1eb82e9074a070427084f50656082c6fc86cf004e008c7e7839701f101a60f584370c8201a47118b05161238641dd906d07c60f6c1d18d3f09c6125421c845308b21c2434386830e7a08b42d7860d0c0e094c315422d8b1e162c0dc866080d307ac21b81b700d2069486683bb045a16c674383df20b508b60db81a507762c741e08bbb07720efc0d3829b03a2075c7b390490b623e6c6e9822d19a640e47e7422d8872060c22a822d058e1b7a2d8d049090a12248638fa480d306dc0348b2d1d1e15641dd903d034a0bcc0c1817f0682163c163827903e2105c7b441eb886e07ac816907f0b62433c58690dd87420f7c869c0131a89433e2d8908aa18316bc2cc50bf87020d52855c2830dbd42a61bd83688b6316c40ea8b0d07420f5c2cc85af0c1a09846a58b1786fe0da2586c1d5034a161c869859a8b6312140ea81a5036206ec0dc8b0d091a122485486810b5e16c42c38bb3162e0e8c72484e321bd42a6242859b07ae0e041b3507fa05a41fc00b8e4aa0ff10cc312ca530c4940b6219902d0d9e0e4c84e8728a05b06dc81681a503aa42a2816c4330d9e294e2a9837f06d20f5c25783a08d9f06dc0d281d50c4b0e6c85f437583b206920f5c43703d6435421b81eb0d9e0d6419d8375215638821bac4371c4641245848b050b5e294c81686250c0206c40dc83a107460f6c2718374a09313ac1f183a4a05b188c2b184bf087118062d7862514a606c40dc83bf0c01294e0eb85988c4b16bc0d381a50b1a163c17981d10a3e0b34300c3b906eb1b7c38586250c020dd42b14639988237545de8033011a40b47d044af876e3fda0f5d0c1036e41fc0d381a505e607ac2ac8553095e43341db90cf087112be74e843d095e0e842c7801107b207d42db904903b912be7ea839d06de0d8a0f5c1b7034a01a486680690866) (ReplayFast.packedGroup 6 0x7540d281bb1762003c619802d03560e040468a1500b1061e0478565030e0d9c0db81a5219a0eec0ea85b086cf06dc0d290cd077607540d3848b036e069486683bb078207640ea81cb034e0a6c2e88c3f1776163474683891e760d9c1fa84a3163d16360db85af0b1a195457341878aca023c0db81a5219a0f041db81d903aa072c0d38aa5030e001c05290c5002a18e41558e7696eb17442268b750ca5061e0db81a5034e0a6c0db90cd076e1b642e881b7219a0f041db81d903aa072c0c385af0b1a19545e183df0b2d2f0e6208bbd15cf3cec79b83d7208a194a0c3ce9b1786412c1ef8fa11e6e15040c38352954b1594552808e941b0e04506844106d52a960db81a5219a0f040ec81d5039606dc506846f08ce11b4552896302fe312c5e3818f1fd12a965c08be5154a14e41fa8f3a8acb023c0db81a5219a0eec03481d51d16023c0db81a503aa01a45cf808f036e069486683bb07820edc0ec81d500d231146fc8bc11d5e16bc1c0808d15ce15940134b9f9d322dc600a8d5c96a30eec3124b31889a2cae228900696533514591cdc106c638b2586c5d10896128c29c4aa387e642a2529c28b0c7505f60be8056943b0fcc1c1c38306d11b4e1b886d2942b0edc8444a0d87020da41eb83a1076e0d42371c5d1000e0d541ab844b04db133480f426b84da0c7c135408f8dc6005c047495d9a4e3d4c6a0493189c23d020bec2e90381023e371817d011e434a374c2ab1e891b8e0be808f21a918961d184e1089a11441a24461814a36f469f8e1706c7097479e418786de0d8c1d2848508c105f68538187011e05f224bc46d06a90d9e1b38fc30e0905f624b905f02fa0d260098d4282fb17442bd90b7066a05f41d083a307ae13841b4837d06f61b8c3128349068e153c003844c8dc7004c5c54625961a14e20bec3b70702003c1b483ff150605f2230c4e108c1125e03486251c7d061e0478e23030e429c70c418780d2387c58381871c42125c37183a107ae0ee41b446e3960e0edc2c3817d06de158c30e8e250bbb1554371449780d2387c583857b15460edc0be83b986fa0d2e1bd853882fb05f41a841878aa60dfc1aa817d86d2119c1f98538811f19040db808f07760e8c2c8858f06820d140c1817f0a220b4c2ed8b22811f01a40c3808f02fa180c1a584970772005c78243b9836e069c0d282f3039a341c0e981cb053617442bd90b50772177437484e10a060e941eb8b9e8dd315ec2e883390ab2180c32986710caa16342db87210d421ba47868705000e028c128826d090619ac25a84d309ae0b9c17682eb06f224c44ae8a15143a09d4361c0ab01e117760db81a503a6072c0d385d10bba138428183a507ae19c4788800102ca01f47c045dd8ba2294a24bc1b70ba2154c36c83b70746163c27085ad092e0d1c233846d0aee15cc14a863a869701a40c3808f02fa17442ac81b706963a3c58e857b034e069485a829b05e60ee424585dd0e0a194c24286550c0e18342c6827703ea3da414e8e748bbb06dc0d385031ee1122e0528f70869717440db855306962dc40d38b2b089a13841d183b706ad0d2e2a985d10af642d485b83b706a60e2c1c78539161a299a0bec17d1d16005c781417d836e069c0d282f30396436475881d3039a32246838bdd21ae3fd479d408f830e06dc04783390ba21b0c0d381a51ece0bcc2ee8b31179a13841d183a5076e0efc506846f08da2f641ee817d0a762ca20bec60302fa126c2458b5120260d2c2a7867b063a0c8418781c10f792d46301835b0936122c809867b063a0c8418781c1134928361a883570aaa28345858c66941b133400b8b51071a14e20bec6030c9a19ec303860d063a0c7c190818504b607040d0817d141a175c77e4d07836e0f040238045200605fc1d0858f02da0b64209819503263da25e6c1b70ba2180c5e6853b1a0e125e224849706a9341e237846d18cf005c5eccd0712c63c825e6c1b7034e0a6c2e890b50ca60edc5e68b7588da2dd25e6c449092e0d422eec1b7034a074c0e581a7053617442bd90b5216e0edc2ee8ecf09c20e941eb904f18ce3cec5ec4b9f9f023cec5cf82ab17993e0660b82ab18a13c4622584850c1a096c7884ecf836e06940d3829b1d9d3c465e68f3b18a13b3e2e88a530af6194c19c8f0d0e0a001c2a785e50aad294e22484850c1a098412d8d688bbb15ec0e585dd09c20e941eb8a530b552ca61a9835709a60e3429c8177065e05e419681a10045294e529835108ce3b3a2eec57b0ba2194c30185dd16523c36242818b0c192ca62e887050892028c233846d16511b0e04785d1030e06dc0d381a503961b0c74e8b3116562dc422684e107460e947af83c107ae312479d8bc496e311bc2368b70965702946ee82ab1cfd1b0e0c3808f20a206dc2bd85d1216a0edc0d281cb034e1b0c1a983510aaa11bc2338b2b08ce15ec27083a507ae16ac767cecf0a720cbc2e24ecf885e16ec0138b5b804a0a4c0d04b2b853617443298b298cd60c9c19281a101f200a2586c32f065205d40bc8fe28d8715ec0db81a503961b0c2d58a539f2a10ac19783910a711b0e2bd860307ae0e9427085dd88c2125e26684b088c3174419c87050892001c1a5854e811f061c034808f1e1a413c745408f80d22c34047904f1e3200546d1408f9d320ccc0db81a7034a0bcc14d8f670af6))) (q (q (ReplayFast.packedGroup 6 0xca4320866902e605d48c5865b1335462e07e8523140924960b9817502ee249407e891aa0bb19fc14184c920ba18a28c4c59302f205cc0b4817502ee27944878a4f12fe24e4526867d0a460a0c26486290e5a1cbc38e91411496167c522852f08261a1a8c3c537065e15b42e251858e161a14044518381124606342868a84cb41943658264a2ff035c13a90e702b9438687089eaa2fb0ca419781c0a2f72bdc1e08a62a2f344cc29c500d865e0ca40ba8179201945de7e38fa4838f071c64d5175a2ea333422d8e42a2eb116422e8cc08b3707642cd5173821a05128b8c6770b1619ea8b7c4b90a5614c28b6c053028d45ae2398538a2d30dac20f8fa4a2cf134426b8448a2cb0b8c11e5163876610741da51618386203a8afc41d0ba21c14865844ca2bb116c21d515b89523e928acc57d0769455e29b83cd22ab05e40ba8056a2a705e40bb8024a2a305e40b98076a29f05e40b9914d87f601da8a5c2270435452634e8fdca28f0b64330514587ae01da893c423224d071e5f1814b1965070e0e18327038d450e0148023099a10b429c51418402106c2db513f8616168433d4fd7850613240778fd7011144f603182fb02b944ee19a8337083e100a89cc333066e0f3289bc2830c4d44d627b843aa267134c265836aa2630c2430b867aa25f00d41fd83b0a25b445c2e1842f004d44a62be83fd07613b9624984388b7b10842de4ed9a2523b641f283e71da53b6677283e11db144ae2eb8d74a253316c62983df18a9449e1038071013d44963288676a2470c347885121861219da88fc36904da3e9288ec28904cd446e32b85e2a23313cc21d51178856170a88ac41d0809444e1b88342a22313fc382510f87ca0e92886c30102cd442e10582dd0661442615d8116a20f10ac2de510589fe0eca881c02d011a418402b910185d2050a87fc0350afe0eca87ec4cb087e12b27bdc2951ef543ee17882710dad43e613e85d70c4d04c601f8130a1ef0c2430b8676a1eb0bac33450f389ba03e2878c6690af60946128866a8d371a6c07650ef89ba18fa2f3c5e705ce153c2bd8668a1db0e3c2bc50e98a8215d2872c0f507220092161c4ff0ba20ecc000844c85830ab41588cb6848b0b0418e82c2848709141928242a1c700dc15c5043836e410a4e8c14b04ba2742870c0ff1309437e1db8590a1bb0ab410d4f5789c23d5a521c8030ffe16143f349f188ba10ea4c5c98b13e203f452150d9814a140c08c50d7927a26a408089a2a19f269c06a8932a18f01941d050c5811a0092861c1bd030543060468056a16f04d472b86ab8d0a1aaa85ac283099218a4851c5b721131c743965071a0e20e7a83fc3a520e30f5c7ab8fa4a0cf096410c505f949e03f44cd46978d2e0dda82ec6830e11416e82e8342a0a300bc09c805aa09f157c0bf504b82720284068504987f640b601a807ca027125421e501183b206a24e6c9e3139a037448f500f80620f241d84569804615a4012500d8382015232fc65f0dbd400e24884389ff309743054fe9828e045a7efc0c304793f6e15681a89fab17342564fc3846206027d7c1b512c53e8e30e86069f2b063c0d5817e9f170edc1a04f818e3a1aaa7b8c45106853d9e30e86089ecb0e9c2834f43836a05fa79cc49320e13cde156821c9e2316a433d4f0d8282051417280ce9e0b0ba40e24efd86160582767c5af0b1d3b262e88503014a113274dc36f06d52b6e56d83309c930b3433087350dad38f624a843888c30f940ec8461034937e60dd81a69a0f004c6b94c679ae62f760098e7e97b3140c0528704979b09845fe4bc3802e3b225d9c00d1aad2e9e19c8fae96eb0da426684ac96630f848364b2995f20cc2591c3eb1eca16da58fc5c10ae92c5e2e485f50ca52c4e12d8218961f11647e34ae784b60632552c3cd00ad28560dd81a492bb116466f46e387820eec5dd463989ae03e2311c20f0b81180632f85150dbd16c60098d7a8b1b13d4807448b890a3e92233c5ab042a01e21f1cdd5014233521b3c4e108750d2e66f80a11bbd061e22f9006811f10e41b7848506d501a61a58069030e023c1b38467034a122c1d083a307be138471e83e30ba22cc2245c3bb0b0e3ce471e446786ce023c1a580690ba2061c23383a107460f7c2708e3d200e11441f1844c88cf023c0ea8367030e0eec70c44618742161c2cd43e3814a2ca21b3c08f069601a40c385930c060d9c0d281a903760a6c1f183a107460f7c1f284e1185e2eb470d8461014a2c8c4ae44619f42151c5ba43e383560edc2c3859b07be0f94617906117590d9e047834b00d2061c0ea81d91c3630a423083df07420e941e084e1174e1c147d084850a823f7a1a5c069030e0d2c1f183a107460f5c270846706ce1c14242860d04c24382233d0a31c310f8e1a5808f030e0eec70c81d5034a161c2cd83d707c6119c8758e4088cf0eec5878b1306b2122a1a5c08f030e0d2c0d281bb08ce0e8486083d7162e38845d98e4904c2352a233c08f069606942c3859886cf0294009895c8697023c03485d1030e072c0ea81d918522c1c230834b07420e8c86683d709c206ec2268ba708ce3d0c048853886972c1c1e08ba71f4215043718fd508ce0d2a034c18700d20d9c7238565802a3522245c3690c020dbc311856286cf061c0348e1f030e01a41b390a71c7d0d9e0c38069011e) (ReplayFast.packedGroup 6 0xc440bb893902ea25fc0bc890f02e627941508535065a05a4194832f06361b5c34a86a111be1cd451f84c3141e1bac52386590cd618fc82f856b1496106c2c2808b144200ec0e444c3848e2564168831102f2243c15091870986106c525495990f221ec0b989e505f224963658a3c85a305d4123897f02e6279419482d105b228d43d9905e898705dc49c817512fe05e4487817313ca14d40b4831b0dae1a8439a88df147e3dec32c8a470a3a130c05686df029e03b246fc6a10d2a131c32e46598ba617ac82f85230cc10c460bc890f03fa080450791871495091e0b98925062203f43ed87d9048e12f426489ff140613c629a832d0646183c274c63d22e218ea123c173062203f43ec817911da1f6c1658925065a05a419484e9133e07f413f88df14021a0420d84f105e2274c3658a030aba19647ec808b015202ac34889c50d0618ac2e982468cb305cc0ba8329065e00ec01e81c921ad13c613f81fd0636196434a84f091bf05e40b988ed02d214dc19785c10b3e17d44fa807b136a104c81482f314aa460a274c173062203f43ec87db124a13a413a828313a61b2c50147b38bda19aa365c535065a0c8c308863d22e2294a274c2a509d11b0e196832304d117d629b832f0be913a618880fd02f205cc4768537065e13a40f98201136a28042fac5a10b8113a618880fd02e61b0c4e2892502f223b40b484e905963f7434e831b0d2a19744f686cb14020ca43d9866b0bea1ed44fe46c382d20c4407e84e905963f7434e86c312491ed605680f08f670c4407e817302ea0ca41978a050de716140e090d68d9714dc197856f0b89197620c865b81e213c6092808a89d305cc340867f1402461c5014311924a05e40b9816902ea0ca40bb895111be0bd4188899b0cd613a42f685eb12e2034c4c882c704f602bc2618a570cb225648c38997040213c232cc1fd09e3452407844e9865205d4188899b0cd219ac2e4817312a20bd43da87b3124a14dc19789990506132427485c5132e192c27882c712e217cc2a744f182ea05e446f841b04021324141867f0ba605a482b906506361cc435886bf0d2a44dc278817502f2237c0b9895102a60222278c3230c0619ec2c9817502f2237c100817312a213c44b681a51e2206ec4c780651cad13c689e806300260772274c175133219fc19486690cd6174c0b9895105ea05e446f87b50f6605a429b832f0ab2162c31585c10e62265c1009057059207044b043478646192c7fd9170862305cc0ba895105ea05e446f89250a6e0b341888999068e156427484c9050619f40ba817911be05cc4a881690646415c83287310de61c8c35f86290c0619ec2c9918b1ed2265c2cf85a1131e25b4297806507d6005c0ee43478506132433e817502f2237c0b48537065e0c8c2e289970402106c82b831b0e621a5435083470c523da430185930cf50d1e0ba832f0a6e17144cb855b130e1cfc398817911be106c26482830cfa05cc4a882a102d2160c4c583470cc214c42ea85d702a6053c72b80b701d90d1e264853502ea14dc191865d0a3644dc4c88603068e19ec1e683d5073200c41fc915889d307e40f9820112c225b44cb85a10c450c4632a8535065a0c8c188867b0cee18ec2bd85c90ca50c46166867d02e605d44a882f502f2237c49282a102d214dc19786030c2225d406b827515ca19b42e0899704020aac83286cb04c50a8619186410cee0a84308860f06220ac40b9817706521904334817902d205d429b832f13ca243c527897f1272292451e867d0a460b6407184bd0a5a09d417c865715c218b42e28a4b0402106c36f43118c820c8c33b86030cf20ca4334817302d205dc27484f709e20c4418a89650cfa196407f865b139a278c25e86ff8e121bf424f465982e605d44a2897312fa035c13a84bd093e1bfc7db80ee862305cc0ba865885430ca4320866902e605d415083110cb3040c080864312ad0c4632083230cee180c33c817902ea260c18886590cb603fc46c841b082626042cf89788cb30c5426482830652190433489650cfa13c4274817902d205d429b832f20ba1a1c2ac872f0b8a189c32c86df123603fc46c82011301246e0bc817311ce08044f34311865219043348965062a0c8c33c86770c06246c188498382e605d44f480ff130525960b9817521c1246e0bc81750cb603fc17d88d912ce106c2d089808cb705e40b988e70836104c4f3859f13bd0c560b9817502ee245c07f891e86230c4418a84f109d205a426486870e5e2592150c641064619dc30183290cd205e40b981690a6e0cbc0bb865b0b8a246c15089e5121e293c49c8a4d149619f416c8283099208044ca86891f6e415c0a8814d0553395c09280ec854305e40b9816905420aa449280fd1406281447691891401246e0bc816902ea05dc4bf899b1332237c48d899705420aa48c4c67d050613241009057132b1cc44b2c6570c4d196e32083230cee180c33c83290cd205cc0ba855923120abc15082a90cb625944cc80fd14052596492860302f205a40ba867f0506132431487250e5a1cc4365871d20ae463482e918f01fa14bc296814f11be263c4ca826303e616a430b8964a31f164c0bc817311da45040f98a010b4226d28c6c59302f205cc8c580fd11da45042098a010b3e27d28c5c59302f205d446f91410826265c2cf898e8cb7)) (q (ReplayFast.packedGroup 6 0xca433485c902f2234c20d879702ee244c3ca8169064619ec32586030a9e17942f4894d01a6255428880af20ba16bc55b40f1824e0534081817502e604043cb817712261e5419483230a4a13bc2768527129e252c078867b0cf2185c30a84c3128615fc2a786530cd617c42f9894d1282034c0578217154d03c60ba8127029a040408181730f2e1e5419480f1059a0b1c4ab89410cd6053e2f985e681e305340938103020205cc0ba8527129616a449f82f30b2605dc48987970f2a14944a784f112aa0a0c0bc88d30056254c20d8201054205a47b4855b128e0d942b58b53002e2cca015c127029a0404081817302ea14dc19785c10056149c2cf894a8057049c0a681030202054c0a7817302ea1e5c3ca8537065e17042e2812912ae0b3428a867d0ab205e40bb82a102d21a1c29887090e7a3edc37286610392251c1bc833b01e225548c3802a81e3174c0b9817702ea244c29a82830baa03c47e0894c8393174c0a9817302ea1e5c3ca8537065e17042e2812912ae05dc489832d065207244aa82830bae250480280f082a705cc0bb81751226131c2648947039225520a7c14d02e6049c081810102ea05e4469841304fe252a0a6c17902e60534473814f0836104c4f3827f13bd053e0938315029e260c2648283062205cc0ba814d128a145c0bc88e702d214dc19781530a6209442e084e884a30c440938315029e260c264817302ea05344a2851702d2054c2988fb70d121a1c39782830f8e05e447387c90a6e0cbc2d389df0bda17142fa8559025226c4315896503e6019c2ea865d010e278412889da8bdb05cc0a68311024e0c540a78983099205d44a2851702d2054c298828302f213a447345a78622049c18a814f130613240b98175029a251428b816902a614c4141817911ce09fc274c91b1f6e1a2432d4153824e053c4c1817302ea05344a28517062a0ca4197852509de13b429389e313be09fc4f3815309d2169c2b586690de625922b5c66d0ad5169e0b9836507f2276c2ad8b568ad714d425844e9899205cc3e38175128a1f2419483230cf619e43018615098615fc329854f0cd617cc2e985f1137a44dc4f080ab0e71130e29b840109522d520a9c14d02e6049c29389df04fe246c29289e3062a053c4c184c905061f1c0bc88e702ea25143e483290a6e0c8c2ac81530cf619e430186150c521cbc46f89db06ca10042bf83139ff60aa6335865282a715640a6891b02e6279c09381750f8e05e447387c90b2604a48a089650e421a540a9427f8a6e0cbc123c59f0b81053e1888173029a1f1c3e48127048e0aa40a7852504fd0c460b9814d0f8e1f2415083290a6e0cbc340867d14b6279c4f585c505a30d1c33542a982e605343e387c9024e0c5425e827f89e2278a128c17302f2239c0ba89450a6e00ec01f8feb13b9072629b832f0391091e0b9817911ce14dc197841b0832279c4ed81c98ad617120a7c12702e605d40a689450a2e05e4473831502d214dc19786870a621cf43448fb7029e279c2e291870ad626744ed81fd04fe19720a7c12702e605d40a689450a2e05e4473831505420ca4100814f0ba619ac4b281538b0a435c0b9817911ce054c0aac03b0115054e194832f0391053e0b98175128a0ca48a389eb0cd617ac2f689e1137a09ec3da414d829a05e40ba812701fe23643d387a50a520a8429a832d02e605a429b832f029e26042e085c50bea167c2ce812912ce25e403d815312ca07cc0318413153219f4336858b152e18ec54a89830c3e188432f414f82ea049c07f87a70f4a0c541508535065a0c8c0a78155048e260c365897301ae2b9433684e8848f05e40ba80ff11b2259c20d86810a520c540b484c9048e1b6c35880d52279091e0ba83290a2a2614128866882ab049c07f8175029a0c8c0aa414f829a049c07f81750646053c0aac67b0cf2180c0aa8983048e14544c282518c96054a123c127062a1324141817902ea03fc46c841b04021a040a6852902d20ca419786df0d0e1cbc31385d30cd607044ad4155864619ec0bc817501fe236420d82010d021e9c3d28529062a0cb40b48329065e1b2c278897312fa035c13a84bd15ba16bc56d862d0cd62b843008964829f05e40ba80ff11b2106c34087a70f4a14a418a81690b4e16a44bc806502a6053c4c186cb09e225cc4be80d7097a3f2a0a7c4c9029d054e0ba87a70f4a0ca428a8511130a25ec0a8c5e50cd5053e0bc817511b2106c100868102d246120a6c17902ea049c07f88d90f4e1e9418a831302a2053417d82f912ce25cc2fa86cb1302260c20d8fd6824f05cc12389e5024e292c0a782fb0bea28b20a7c175048e25fc0b989e510f621e429b832f024e292c2e085c50252417c16c852302ee24e41688a4d09920a0c1288537065e17040bc890f02e627940b485f50b3e28b452281f30a5e104c36f412d8e4e18aa094c32921e1049e0bb824712720b4452684c9050609440ba897f02f2243c0b989e502d2080420d812d0252049c0958fd8825b05dc49c8179121e05cc4f28151029a3f5a094c14f0836080436f831b025204b434a86a11cae052c076414f840205540a9814f06361a5435082a885a30944123887910f605dc49c82d104ea2492128c24710f221ec0b989e5054205d41948537065e1a0433e8a5b1496417c32582510b890b46123895905a2) (q (ReplayFast.packedGroup 6 0x24ac4e5914101561c843568b2e829f14d40b985830bae17544df8f77138503c60a6807b0b5a05cc0ba811b005614d4196814f0cda15ec580815113d6194c2c2853d0b92268c31d8aff13d2175c30e80f1137905460a8814d029e15ec33681730f8e05e447387c900f6012c0158175023614d419683290cd604a457d863d13d2156c4ed825114c600fc0e489dc84a314d40bc81750a6e00c480083b507f20e620e4c1730f8e14dc01d8fef07a905460a6814f02e605d408d802b06522bdc0a8866b04a207244ee42518af605cc3e383bb1fde2bba0e4c57b02e61f1c0a9c5371fde0f320a8c02b02e605d408d8af7029a053c2bd866d00f605e4473841b0096279428b8177123e296429a832d02d20ca429b832f064627ac32982d90b0617442e489dd165218ec1e884eb13d200ec2648f82829f012c0b989e50a2e1f1c0bc88e70f92053403d8175023600ac29b832315fa19ec2d78afb029e15fc3258af713d60b642c189dd07420f441f2803b216d053e2e68329062505360b98175023600ac581814d00f61614194832f029e190c0e089a8829f05cc0a6807b0b0a0ca419781c1134505360b98175023600ac58183290cd201ec0258a59140a27ac28b82cb029a0a9c0b9817911e608040b4831b0d5a04d401e803f0b2105360bb817312561f8c3f28275050627643658a0a824f072c0bc817307ae054203dc02b02e605d408d8179065214dc197807b0cd22c0c09385c1029a23cc2fa859f039205444dd414d865e14dc0b9832900f619a4015817502362c0c09385c50b820c8c32b8aff029e1f243e3814c829f05cc19186430fb61f640a6c6770b3a3fea093c9e71402190c504407b82e605d408d802b00f605342fa89f70b52049a0a6c07b02e605344d9827f136d053603d804b005605cc0ba811b065205dc0a7857b02a6072449387dd0fbe28240a6866a839305cc29b832f0b8a167c3e887cf025227ea0a9c57b0cda05cc0ba811b14b214d4196817902d20ca40bb86550a460b6432985c90c762bfc0e4859f13be248447589f905e607cc14185d70636054c4e041c985b2148c196817902e605a41948177124e279c4778a0705e607cc14185d70636271c0a9c6ad02a5053e03d802b02e605d408d81278b2e2bf203dc04b005605cc0ba811b024e0f5c0bc81730a6e0cbc0a785c10b8a17d403d8a7d039223cc03389ba839305e40b983290cd6072403387470e9204a20e4c7c10f7e162a0a7c3d702f205cc4778a090c96053c4db815180f605420a7c32902e6282433587df0fba05dc49381750396166457e814d829e17944e380d301562a72093c3d7005605cc0ba811b0a6e0cbc1918655024e170457e867b14021734329857f15ee0e741f289f314fa0f440169150824f19541eb802b02e605d408d8535065a05e4336857b1602194c2e48aed0c76049c53e807b0bea2bac361825b13a9049e0b98175023600ac57f804b14b205e40a6812711ce279c03385f5136105360bc817311da28042fa9028824f0b64291832d02e605a419481770a4e049c0a6841304a217d448e89b90992175c36e81c9135d094616c8523065a05cc0b4832902ee249c50384c90bae1b744e381c99ed6054e12080a9026505360bc817311c617d4477412785b20cb40bc817302d20ca40bb82f300ce23c446582830bae239412080a9165e1ab40e7831a809700ac0b98175023605e429b832f11a6012c4a985c10bea167c0a9404b82e605d44a88945023600ac29b8323024e2bf40a689570c86160c2c28b03129224f433d85cd0ca615fc57b83d100960e841eb83e522a229f20aac1cb00e905360b98175023600ac0938afd0b5e2bec3cb879506520b44334412782ea05cc015811b024e05344ab4153927e01ec4a5815180ce29f20a6c3290cd215ec335817502e61e5c0bb89130f2a053c2f28941129a034c0578a9c824f16b40b9817512a2251408d802b0a6a0cb432a86430b0a2c0c49e866d0af6194c580853d0b9218ec57f89550bae18744a080f195f61bd42ba402b82a6164c0788175024e0534081817902e60404469802b12a6106c34087970f2a05a419481c902a2450439086870a2a14444ab894d0cd219ac32585e482a3049c0a68103020207240a980f102ea05e40b988d30056254c20d8681054214d41968169065215640a886030cda19a44ab8515059a161436e870921ae1cd434186610ba618fc4aa855d21f224ec37a894082a315640e4817502f205cc469841b04021a043cb817712261e5429a832d06520c8c33b863d0af62554141855b128e055412885150a22255c0a8894c84a307240ba817902e6234c20d82010d0205a43858685001a02220aac17502f205cc4698177122605a429b80ef0d3e1a7434287090116144c288803b12923fac4a6415382a605d4093814d020605cc08083290cd6255c28a80f102f2234c01589530836080434081690a6e0c8c33d867903921734329870b0afe1a142c1894902aa0f420e4c17502e61e5c0bb89130f2a07220a9c0f102ea049c0a6810302f205cc08088d30056254c20d86810f2e05dc4898795054205a42e9815312ae145416686610e7a1a1c0e4c4bd0992253c278895482a705d4093814d020605cc08087970f2a0ca433485c902a617cc325854e82a703c40ba8127029a040c0b981010056254c0ba81731282) (ReplayFast.packedGroup 6 0x1b5c62246178d861ed447b87c10f6a14f430b86c311ee237c47c88ef08a20cec22f801311ca239c22548f98f82197622c865c91bf114429e8c7708b2117c63888df17d523de4778451067614f46258c4108b2117c6228be51616239e2518539143a155a3dac8e70f6923ce8038c4291e3401c63e48ed8cbe3102473c6c30a7600c447388ed07f20ec488f88ef88a22a5422f870091db00c42a0853f18ee116422f8c711e962faa473c6c311cd23ae1fc8fa491cf239c29d8031068a0edc1d883f90cbd239e29d8031150a196462048e581462f7a471c4d1019d237e0518b0b019e134425848d98a8214fc00548d59f8e1e9a465c4ff0b66457c1da487b80262ff23f2d00719051f7e614873980262fe230bc6c30c2e1ed43ef87d108a214f422f87390a7a197c0098c0509522c2c5ef47399882311439c8be48fbf11643e8cc4b0f83004c60547b5a00e1d223d3ce9b06851e5e0098d3c8e93310c0098c028e7312a4585471f868a178c2c481828e270eec228845f17c6028c859844c8dbf005c62546178dbe1c4c38f866d0c2d196e12c906e8c2f196c39c86170e4e323239ccc7b0e4f0ab481e471f98ae185c6294713802e30a46258c3d0cda313c383c2ad1e8d1c060bb817501a629da37ac5e1090a0924379c61b0c311bae7a58be48dbf1b0c19d86d708b231dc1fc90eb0aad1b5e018864a8d9708a485746c3802e1a7a355c50b00551a7e00a8bfa8d130abc10d465f8026300232ec0131809196e6178617186519661fc83691f4a09b41d8464b8a761822310c01517f10d9e1b383b48c3f116422d8bf28c2f0fe48ad460988760d1427083b70765020e0b780828c0305bc8bf425182de09420e4c16f03910d96178836484ff05c413f45f5881e45ba2f9c2c721f517c60b7871e89db1074276434783ea0d1a2f6c57b1ee904c629081308bd3154c87642a189920a822f3c523228d11e62aa847906a9179626491368b6b00d48a645b38afe4412161c57f05850b4618182d08b4f0ba48b6459d806a453a2ccc30f0ced162e18781668ad70a5c8774531852e43ca27dc303224913c614980f889df108c04f44ed8a66107c1a983510aaa11fa274c02f0792400408783b289870c84195826686ff13142ad862886f3080c0f14365858e09c434543478b2a16da18acc73191e0f7c63f4313860a078a188c32b064e08f2168c6510cf10a86141862884ff0b240fc905684f71a74077425189920a0c7f041698ba2153a0aac0fd12e1053e01883b2829b0054579411b8b9e12a422740e987fa4562041c4c92155020615681a6809700f44bb402b82e605d408d802b05420ca419781c101d200ec040802b02e605d408d804b0a6a05e40bb805d119a23e448188d5076e0bd429480830a2e0b2c09a86410d4a1ac4380815b02b213f427d82a701b210cc57e8901024f19b425640e9810200ac0b98175023605e41948537065e298c0e281bb01d20f448bd88fa81d305cc0ba811b005602041978329038a298c0dd817911f2240c041864111aa0b2c28b804b0a5205dc466832d073615fc27e87070d5e04cc05480ab015a23dc47f8b170481020e0bc83290cd22c0c3218904810300ac0b981750236012c040808315ee049c01a80e8824f0edc19183b30afe15f433c4083876e05e40ba839b22f601740d58057005a29f403181a4810305cc0ba811b0056012c0bc8081035606ec531814d00a90206015817302ea046c02585370102020c57b83d1218e0c4453e408b8d56022a041c17302ea046c015804b01d2020c0d240e980c229f2041c03502f205cc0aa4081805605cc0ba811b009629640b48329065e05dc0a78a63038a257c4998a23143e145c29482f50596049c57b82510c8243fc27e8a7d0e0e1c0c04080830d5e415c36e80e90265094619486691606190c51241278742049c0d2414fa2aa0536016803114fa431c57b41298aa218b42b940f189e60e8a03dc27b0e25012e015817302ea046c025807b029a03c40a7833705a2192c194866b02f205d40948251035606ec531803100a9094629a866d065a18f413f8afb02f205cc194832f038223844d5855b134a0944531803f1fde0d04577427f82e60ca4197827e82530ca40b9832f04fe04a2168c3290cd605cc1978afd0b5e2bec1a3827f95d207040db87bc829f05cc0ba811b005601ec0a680f115ee053c33680691601053e194866b0b5a0c8c57e867b0b5e2bec2a8862d0ae609fc0a782a1836e2ba213fc17902ea0ca419783b71fc645ea0a7cafd15ee14dc15382d114fa00b48a8915706fe1002078c04b01e20b2c0a6807b02e605d408d802b0646053c57e867b0b9a194c2bf8af704fe0a842c182a714fa0b44188c02d1fea4542168c173065214dc19783d1038a269a153c3e507410a860bc8173065214dc1978a0511e626b428b81c5007642dc02f83e5080a27ea13fc2cb02f205cc19783230b0a068c0dd8a0511e626ec28b90b700be07a20e4c28309923ea20a7c04b01e20b2c0a6807b02e605d408d802b14b214d4196816902ee164c336857b1602194c29e85d10b9218ec57f814f15f618742da85b3140624a428b86091f460bc413a8525097a1b7a0a7caff059616b40bc817302ee15642b98151029e280c49489c911e2145c05591411f0204ca0a8c32d065208fa0a7c17902e605dc0a78a0511e6))))) (q (q (q (ReplayFast.packedGroup 6 0x300429f85410dc21884203865d087a12543368c788cbb10cc285456989d215544b884e90ad20edc48885511241196e11386888ad315a405186eb000214ec1d8814f0ad21884203853f0a821b8405184e10a16005421e84910cda3032310c0010136196c05c80568ad315a431081b7121e197481d88e48cbb243c81d8bec8ad314ec0a784e90aaa154421985690cba24ec47b8c5112fb2fa44bac1b7207524ee00084d701ee13740538505021e016c8b290f50bf523de0db817f031e00a41b7834308b62fbc0ca8be48cbb13a42a885550a7600041d8893911ee197249cc00112ea24e247bc177000214ec1d884230a7119762b480010cb63e741cc805b1f2a00a22b4cbe3185a30d422d911289d3000429d848109d2023432e808d132215a40bb80f5127d19761d8805707e202e47ce856921ca155a274c4810a7613a454780bd18c2403c1e4865d11ee196c29c44e989d20f244db44e9890226dc27488f7817202ec800801d06a113a6240853b00020ec44db865d0cb613a232ec4751369196e04d841f004913a64dd8538890314ec49d80a50cba02342748975076e26442b480e702ee24fc1cb84d1004e063c240865b1c8e340c78d89ab1e05196e32d88f71e0e420c68448f792fe33d44c783448cb738b47268cc31a8a262c70d4481890225f44dc865b1a36369477888f71d65196e7e18ca719d6196c66c49b99c62331c6a48e631c3e262e115906692fb090c4be89b91316270422d8d851d2223dc76849c1868a36147688493044e28da4dcc97f137211644decca119ca196c66949b9868a32846728493045228da4bfc23108ba02d24bed175048625fc4be8d4f1e72390a4bec3451c56350c1158493146d044e00083a7022601da4bac001029e043c02b465d9276029429d865d18ee2fac638897d017a0f24630465d9276029432e87a7000214ec4ba900f09d20f242768179029e043c29c805b072206ac1a884d7210200a24bac9b9017a31ac4ba8be8927714ec4e089bd18ee2a3c5f580bd18c20f2449d897d18e1270629e808d22062644053856902ee26fc8b3893e937f0e9c4c249bd8a7626dc4dd80a712770f2449d814e9377000480649b98c2e31924dbc0bd12e124ee221893b0a7226d61c883509367116c1a149af863a0c844d6c1c112cd13c62788026935708c422f80b4935325b401149a5846242ba4ced0172189261600089849337413c2c7499983963cea4cbc1b71d9d26564888ca893230f242ab498f88b2116c684498b802a32b24c3c45b11d9261604689839e7601dc4c0c30b02c925fe00a8c9a86cf000429d836692fb053c27089f092f3116c32548ed8002192a361c6c311d925de19281c092eb2ffc249907492e708340e04971802a2ffa4b6c0f909b6009a4b3c14300a9185e30b90b10fbd259609c80cc92c300c449f853907da0ec24afc41d0799256e107821500b1256628583b492af08fc17280cc929f05d40bc805491b3132c24146df85b608fa05ec6170dbe1ed405e845111b21b0c637853d1e7e113246cc7b5006223623dac0a304851b7e05e894f0dd6116436f40bd8f6a185c01888d90cba00c410f853b03060d140d583b7029e02f402d4955813601624a9c2ab01ca0872472c01511c925461c48f60929f31dc22c8c70929b315c22c8c5c928f0aac81e4945872a009a4a1c4250049250617e8330927f0f1c29c493b80620f1c1d884231273015c8808058923b1114252891c925314f44944155927205544a08101138905560818154927325bc51a80ff137924d61c3836a92570b7c0a14929894644cc225492784ba0862492c2ab1e8d248600a8c0689c70eec271491f8776409a48ec0311237458c29c491381ba02d2487c01517f924161ad8c00920728cc4de80d9126924065fe82ab17ed23e6185816691e705dc0ba80ca8f4f1e9c5f9822718b923be18686788fcb108c203471f84521c7a3d3c22904622f9a389c439090a436a375c01518091b5e155821a8cbb188461746178c2e1b5c375865d0e261f4447c87a708be23bc228853d11e6128c47d80a3089a138429c80130fca300a47dc01317bd23e63d3845f11de114429e8c4317ca028c585844d0946138429c87e5874a0f5c3e0c38506d11e9e22f84510f8214f46248c4317ca310405183df208a1132389c65d0dd614f461c87131861197637584510cba312c6458c830c3e412c61184f51f360e9400b848507ae3e9463b465d88b2197462246eb8f4e1bac3f288fb1202240c47c8bf29207114429e845f11e612142548bf517be098430649018062150429f8f4a91f71f0437548f998ba302c47bc22720cd23ce585844b11ca196c5f347e591f21bae01885410a7e312c22c845f0dd631123d3c0310a8214fc61c845908be30cc7a58be28daf1b5c3ef87a70fc9239e4738c488f6b1f0447947a7a00e1c7c1148c548daf1b5c3d387b511f600c429d8345076e0d0c1d8836f07da240454a88f6920300c429d8345076e053c27085b30e3e08a462f86570c8923ee47d801718ed23fe1588f3091f71c7c114801718a51ed63da8c4a91ef14e4478c4a306d51ed638f822918791e9e01886d70a7630a454187b5068a0edc1d883ed0a72128c3d347b5802e30ba36bc7b50dae23c446a87c091cf004c60447c1802e23b236bc7c10dae301246fc2310e3d1f0600987b591e6) (ReplayFast.packedGroup 6 0x34aa488c9bf07760efc6ba8551122235c24f8cd6f0146327a4dfc3bf017e35b24dec0a5014632da4c8cced0aa233c23f2cdf10aa237b237bcde9014233a21dfc6f7077e264400a89e1015227dc07d87e493731ba44ca497f876e418237bc3bf017e005437b89e71a8d1bde00a83bf017e351c1df8991132a349c0508c9b13e2121c2798d52890f08ac22e853d0a7627c44bf8f4488cb02946bf43dd9afe028c65043bf8d960efa1eccc9d014234a21dfc975002a264405f89b9137e15546ce89bd09ea0e941d1843b07b20f741df8f9b090e119437b8adf15c61b724dfc991002a26e44fa80bf1afa34b427a83a5074610ec1ec83dd077e3e6c24384650dee2b4456686dc937326fc05189b8937b26f44fac0a1137d276e5f880a1184127266258555187d26ee4dd80a3014237624ddccd9014a32d24c8c991002a26ec05f86d31a8d26464ed82ab13223d1400a89bb1a9615446a74991937600544ed8991017e351c4ec89e09323276c4dd80bf139242644c849db802a26ec05f89db13ea117c8038d4693eb276c00a89bb13ea0dc44d989f79a4e02946a449f593b600544dd80bf139227d405290851a91276e00a89bb017e1be44f186d313b527d64fb8dc6936b394c0528dc28d7f1afc0ee4991936a028c4c88ccc93b73d3c4fa80a113b627de2a88dca93eb276c2a88ccc869b0d34050814e937725d44dd49f39b46029469a49bb937600544dbc9470df31be405189b693db0d741a049eb93d6028c0508e0893d7343c0528cb893d332a40508d34937725d400a89ba93cf13d41d283611f3526ee05f89e70e3e26ea4f3c6d3128e278e65280a11a6126ee4f180a1128e26ea4f1cca90aa232b24f0cc9b014635224efccc90146397a4eec0a50142331a4edccc90142371a37ccc9901f602944db44638df2118a4ecc45903d5273600a8d5a8333066431349cb998a028c72949c99cb2154472a434d9c1a1544705414f9a26154468840bf869a159405f814f014602941a680150fcb265464d86e91a4d02fe05f834d0acb00546a040bf829e028c052834d017e00545c58c9b1a4e0aac2b287e51a9515962a88f451a9d053e1a6814f0ac9271e73185551c7d26d673185511cbd0d3600a899b0d96005405f834d171e35d42a885551ae21f946b4434d802a0d344da80a5014626f44df89c18556452a4dac34d002a053c4dc434d802a053c4e081b5136a028c0c18227195a15441a649b58fca26d24e0c015017e270405289471711270605f814f002a2e524dfcca10aaa32b24decd390aaa34b24ddcd390aa234d24dccda50aaa35fa4dbcca7014234ca4dacda50aa2368a4cecceb014237aa0a7c015029e266e00b8d54932b350c49cc5551a9d15a622d855786860d7c21c434d878a26520a7c14f127215a400a834d0142349c1558df8869b00544cd8c9b0486350c2a98015017e00040e185570a76353c115845d03760d344f8499b8aaa350a0a7c9390ad200543f28d4b0aa2053c1e283449323154466449398ad202fc00a8b8a923b008c7b980288ad3005448e80a1127215442a989470ad124e600a8939036e251c7ae8d38927302fc2aa8947171234d43f28d2c923b005448e8017036a060c1138c9c923b005405f897516f9243e1138b8691bf06f47ae47238dda066c35e87228fcb0f1448845699a5a1c7c69c434d942e13841a683b2817f247405f456789a6135c86244e98766195486f4437802a358a05fc0bf06b20044274411388be237a05fc551022615a405f87e5076e10dc2b38e40886f044c05f87e5076e15a4488843691ef14141da44378aa210da05fc569017e38fc2a880bf11ee397a2b4c1130002264405287e5201a266c2b447e581460d6429d80010762243c49c805f0fc926464c880bf0012001c47b8ecd12ea33dc37089471bed23de2b488f7076e24424cbc227030126461ac8991132e004405e890f000240344cdc53d0a7600044df83b5127e11a422484d11339265e4c88551017e384c4a38eec8ad30d642b449918aa202fc05280a11a3225d477645679222159a4c7c4e11ea925fe14d822189c208842f14569802215a205fc0bf123b0d641e48011121d02fe05f891d002a350c4ba8d68817f10cc1ac853b022625fc80783c9121e017c203841f084613b41a880bf200125fe089897f123a0d6400a8d431b06004448783b7132d044e1ac8011017a044c487497f802224741ac8009000e243c1e4897f131e1b8400a8d691a862494696498f937a33024bfc01106b2243c1e4891d131e154400a897e931f00546c0497f9b0a154c6d6497992f233f42a98d2092f315442aa8cf892e3023401146098002182249dc08d00a924761ac80111239248615581a6923b243c05e84e90aa20edc1a083b706de0dc48629153127e03d4841801519511c7e22c871e82270234000853b07fa0ed408989be86cf11641b3490f817a23de000853b011a418402b8939017204fc01188e5841607020a7c4591a9d02f62b48c2f18a6053c63888e50792318405e80a317d6089c60080a518322a3c29e853b0d1231ec27f893f20ee11a412e8449123a31e2472c56918a630bc0a78c7101462fac11380a5183200042d9868918f5053e2b48c2f09d2053c0db855118e60edc2aa865d18c11bae83d80248cbb266c1a0414f800214ec1d8814f09c21554630897917d6)) (q (ReplayFast.packedGroup 6 0x291e5fb89511a6d291605b8a23146a28fe64d80a11a4d28f633f8250946b25d451a4a37861a16a433c4a35811e288c05b89f6944727ac4a380b71a7d27ae155821d031606a24d5c9471a8d26160078bf883b7076c7c740b7802602da4bfca231f4902de05b80bf1c36429c00680b7017e30a470d833f1c3925460ec8f8e8dcf18a4373837686cf06ac49040bd85363d1205bc01306ce02dc0c380bc890306ac4bf40bd817a028c4d58cd0816f003405b89ab12a239e205bc367135602fc05e80a319ce117c80589eb01f6174c0068c53016e2f3c24089851da6288e1eb906c817b004c05e89ab1cf527ae00980bd135639ec0528dd093b741845c049ab80260d9c4d580a5124a00344ed89eb214e375a4f5c33f182526ae1b3892506ce276c4d590a7017a25d44f549ab86ce00344ed80bd07360cfc60e906f1446036c4d549db8026249405f8dd5017a02fc05280a112ea340a4c8c3bd21490d9e0098367214e26444ed8e7893230d9c00689db13210d9e4ed83669467004c73d49db928e276a512c3f50a71276e0098a251466377c2a889db1bb528ce05e80a51d6615444ed8eae944b02fc51280a51baa375c516c33f001a304a512c0bd017e3a9474c833f001a3112511c0a1014a343c19f8bec944336f40508cbc94170c840e046178a0a0eca05ac0b501b6086205ec0bd210a185a19fc53b0e0104ae21c843b090a13841b583b306de0edc19f40bd817a04ac30b83bb197e028484b8dbe825704ac4ed86168c43107431048ed91da379a502c0131c2d27660068c2a8c2f185c05e8a0f017a00344c8c01312a314ec58d89d9187923560098dd08fcb003461e46bb801a316a30bc0bd06cf02fc152c0131ced08be81c83b2829f004c668412b817a04ac1dd814f0142425c7a787e4829f04ac05e8f4f132104ae05e8951029e028405e822f141e02f429d833b021e0a9435d836707f600345438a8b0c2e30ac0958c5a8d7714ec59f800d13b23172152cdf106ce0fec0068c14845f14ec2a88ee3167a00344ec8c58829f02f44a88a21140a23548bb8a0b0dee053c6628aad155e06dc0bf8183034e069400981f104f208bc15286ba94170cec29d810f07f6288c0068a0b17e22f8c53a8a79025706dc1e28a15008e3d0c09581830026075c0e882790d75288e0068be091ab02f44a88a210a76116455d88d51a25281607d86f7132228141b34a218a76174c2a8814f156a235600689d911a9254605f853b12a23b6c22c86091da5283e0098e788c2f185c5b74a0b8c2e2d92504c00d18b928161fd800d17cd254605f85511dad23b60508ce6817b02f484280bd0776254450288ed0b2e02840d848ed817a23b44edc3bb0cb9254647680bd0776426405f865d090d23b605e8f4f002602f44768a0912a20eec4ed4a09817a3d3c00980bd11da028466d89518aa22542476c0bd0776425c47680bd017e37fc2a88a079e9e380a476c0bd017e02847a788ec940b13d4838495192a20d2a4edd0971bb523b668485511a0923565f9855117dd121e66180a11b8102f629d8001017a116446a8345076e457427083b3017e023c2438f45055a3c5a46ac8ed017a116446a80bf1a0202844ed8dfc8373004c0dc49fb894e24d24fcc1e30b55276e4a984389367187424a8ff891db02f422c88ec930f003461447018b3a2762325c0a11845166e0068c4a817b02fc05e89870b36023c722459b92ea02f2047c45b011e26ca2cbc0131b7906c60098cbc817b02f40d88257928e0aac8178e1c846f004c70e41b9801a310a0d8c0bd067614ec4a38597021e166c1558921043a086c79881b10372095c1268b05161208da2cdce23055640ba2cbc0bf055640bc70d45638026386a247c3b71d9d115e0268022869b0f140de8ece84a7004c712410f80020fe432c83b10a6e40341ea40bd869a02f408741999b860284662410f821e02840098dd6821f004c66b40bd886602fc00080bd021e37040cc8dc90b5e115c2d7853b076a0f5c1fd859b1821043e05f853b000202846618aa10cb2332c2d784570b5e14ec1da83d707f6166c5f140bd821e02f412985af13f6115e270843d090a0f0e7d283d70b2d094e21981990a7619741db912f001a276a0ccc53b00020fe432c81991f4a14d459641998a7600041fc8659160219b44ac40bd817e00045788af513f6138405e8e010b5e192c2298457087a1254247865d07860cf434382530ac61cbc0cc40bd817e14ec000865d076e0f141d88ba107fa003405e410f867610cc050810f13f227ec5028329065a167411e800d0e012816270843d090a0dac8b483870a7127fe1848678821f028405f800113f6043c32e83b7078a2e1402b800d011a02f24fdc53b00020ecc1db865d836e19721a6c0bf0a760d344fd855113fe2bfc701800d13b2308a4ffc551017e14ec00080a11a122aec325800d13b2187a4fdc0bf0a7627ec57d8dff001a276460f49fb817e14ec0508d05156a00344ec8bee93f344cc23e49d9a25e0fec88f45659dc2028c67443bf93b2327a05fc0bf077e15922dfc5bf220e244610a8213004d02fe4888015017e15541df89f1134a35d205fc9110aaa005405f83bf13f2279c6b649f9877e35d44ec89a5193d27660508d2a937f37b40528eec92230efc00a8d69122226fc4fc89d9077e061c4f849f9877e3d3c4facd6f014a) (ReplayFast.packedGroup 6 0x191a52dc0171acd295e1ef8fb894ab005c6ca4a33802a3a82507cced014237b24dbc28704d126d6187867a92b300a401282110341254e284802a929b0ab4279864886db0db40cd48d5936a2be23f2c14b020d1aae4a990348cb30ab48a544a18df61282223c32306520af4355423789ea3ab2095cfa70c4d043e22d8608811f08dc047812b016e00240038659021e05a42238c670fca06dc0d3801305623a123f2c9b71aa9197652d80131b49196611b90a70acb283c6b6410f811e1964087408f811e029411b843311aa27d2047c08f046e28cc4fa43bf84ba295a11bc12b12ea043a047c08f021f08dc08780a300020efc21989f1001a2f9c1fd83691f4a0dbc2228acc877f08dc08784330ac9043e11b865d12b229543808007016e00242a78237077e043c3f28609001e25323f2c7010fc9295608783bf213208dc5074959821e0efc84c8237025602dc07d8009000e0004507895914a9122e1fd848a94ab2f74006857f036e3d447428c3d07f6122c81a410f877e426411b8d551ada04ac11b8a650676043c52a4a658afa29566b989b7836e3d422b2d0a70ac92536070894d0b92317a38fc2b10c91038627b82b1206a038408343bf846e2b6c11b8013077d187e5f380a1182908de11b80130c3d08de11b812b128e26ea325c3fb1f49187e11b89b7025518560078c0e846f2b4411b8013025608dc21980b7214e278c0db8f510c2913a60698a9a846f29940958237214e192c38f861f0c1108de09581b7000e02dc0048a650a9e08dc00085c907b2097424a8219043e429c52c8e3d1ff22a5c228861b087a17ec27084e8846f2b4411b4a21801a313211bcaeb152a429c52a8a210e02003411b4af5989e00346b34af1801a358a54ac12b128e04ac00380b70012153c2e385cd214e2a543048007016e00242a785c708b2187e380861f001a254254aca970e0e2a52575caeb0256251c5784af39a7a02846584af1a14e10cc578812b036e3d4405b80130c292bc600989e295d72994568c9470255299609590a70c9615fc3938de30142338a325ccd70142375a30fc4590c96187a244c62d025215e41098488944334ec0508cae940b33bc0508dee846f2fd40508c248333186c846412b8256385c69f8a21055606645328e26833304ac70b8a21055634fc05b8237033203ec00480070c062adc714824509ee2b44502854f206a12147d283fb0756058c7d88c28944304ac11b808f14412ba62bf83b495c7312456fc00d1ac12b6e66880a11ba1281671385c71c49066656d8a05214e066255ac5c715692b6e11b90990256387230ac009000e000430a8ab295a3116489a4acd9f160eba30ac3f90afa0f0c7d2854f0a6a18542564ab78afe3dd255ac62d0bf925661fc857d07863e942a789590a6a3f52559ccab014234da557c00f18052ab600d8056952f38440508d16952b38340508d1294ab383c0508d14825728140098a3f0026350411b8a550256354c545c4f7055e1922095c0b70012001c000857f0a9e17246a78459025529565028237002629546a34a87999602846e44a55877641c427a8a3e949b36fc0508cbe940b023c11b49b581422aca11bc9b5046e35224e5c00d152526d65298237846e278411b80a5014632cc4da8237000e002405b8169014632fc6678a87197926d685382371395111e004800707f215f42238fa48b033cdc69e4447888e153a224c2ad1bc508de4da8237089238cc2c083fb21d516064ec8d408893001c00480b7136a05a42248580936b29540528dbf14aa26d41dd80a5016e27dc5028a4d04ba424c10c8dcb043e401c1a085cb08a20dbc2fe836b0c3612143034a0589522812543c259208d2a16184826693ff27fc30c4a55a14e29544f58e1c8cbb28cc4f842378cba08dc52989e095070c0c33d4a799956004c66e465d814608dc0d889e0846f197411b8a5313ed29de00989f494eb003c62b49618afe258252dcc45001a3572529c0131c3d1aee0098d988cbb08dc32cc0fb0152029a1e1c57d0cb108de11b83c30cba1aec2be8e348d7702dc00480070a9e111c7d283f907f61aec6b9465d94aa08de11b8449000e002405b865c8893001c00480b70b9e12a42a7836b1f4a0dbc1d58f71089108de11b90a71369281683d836a8b4b12a44bf4237846e16948538d468b4b0d8c5024237878602dc00480070b9e12a42a78fa514a608dc2d28d9a846f08dc529c3bb14a5295e69d82591bc1195632a8a5a940b004c71343c3878628146a04a55a14e38ba1e1c5af14aa02dc0048007078619760b485818b02295c4fb865d14b3097479b4a57855629947a48d3e82d315fc0b44581949a27ac71343c38b5e295400380b700120f0c2a7859314ae29642c04a5b843e17fa52cc069136a0d8c6a34a57a14e396a1e1c4470785295625483c294a702a407d8ffd0952029a526ce65014a373232ecdcf014a399a05bc0bf0cba02dc5268ca31ad602845228d2e949f36340518ca2949b293405f80b70cba25d46b54a4d817e02dc32e8d44949734bc0528d8c949335640078c00948f08ac7264a45928e351232ec65d016e429c6b6833f17fa28d60078d549447003c6ad465d948a02dc5118a350cba27a42a886cb12a334e40508cac8cbb291405b8a23146a14ec000833b0cba0edc1dd89e3067e043c1d883d7148e02845ef89511955))) (q (q (ReplayFast.packedGroup 6 0x16460db859091af05e40b9817511ae241c4f78a11007a25a24f7c06300ce27ba641c5010a0a23f263fc4e102f205cc0ba8329064600bc08b82bb0a0a45f459c8f4100b931c60da8fe692a70ca419184ff00560ae44a98c7098fb00cc6384c7b847e23ca4a9c3290646438a4a5c17502ee11bc06648db91b6111a47ec44702e605d4194832318e60aec01b811691b73fbc2bf895291af05e40b988db11fa235c02188e100d623d246bc17902e605d446b806b11a523f60b981750082019401f893c91b7236c01f894a91b705e40ba88fd0086236a153c2a715a931de15f8c7118e52c965928015158d25ae00b801315a5252e0b9817512d6018c4a542bf86520c8c15f4c7386520c8c15d85070055254e194832312a531c60b9817506520c8c05290d922110afe15f850d005531ae0bc81750002015a4a9c2b912a52b7629b83cc9363052c4d842a795ba0a9c53d46eb82f205dc375447588ea14e2633c2931e5d318626a909098bf13542254c5d89a2135c2254c5388e20342063c4d7018d30966218c4907be3102075c16b01ae09d48a480ea98470ac41568dbe983f00bc018850c97eb0c7c18e823c97e7186433b4bf1851e030c07c4bef8c9e166211ac271042e08d25f6c0c51e5d1a5e26285610d2e02223bcc3371f751b761ce85130dba1c0c27e437786b60dda1f5c35b07d51dd603680228d7b1e043ba87790015066e0cd86bd0e611de63b981a30eed1dd63ba81a30ef11e063bf878100152fae10581be97d310a41e74b5d85d2013480d4b5385ca2d4a3e4c7c70f92002a5acc20703c52d3e16f82b8968f01347be4b43809e051259ec429009e0f4255cc33d17152ac62178b3c95532aa45a18ab108be2d72554cab9155211745a34ab988b2116c55c4ad9969e2b642498b5897c3013c1ea4bdf85d20cc4105820d00452f76018894f0a712f3e17d815a92830a144a04ba1828a032a063c0c701f12e3e60e8c7d09f232325c5cb8b171e13d427b8f0a971f3c3c27c8f08971737ec6fb84f31be92e1e5c38dcf1b8a13cc6e14b879cba13e427b8e52846f08dc75b8dd909f23a9211bc23709ee13cc6eb4237846e378a5c2c3a70a192dd66ee814b1ac125764ae8e8b1d221174669495d96ea257466c4b7588be116c7594b6596ea12ca5abc16500e92d5621785c296a7030c0a14b3d842a027a599c5cb08992cbe265891a965b160c42a4b298bee0b9c11e4af995f20d5258dc41f162f108c0124b09913e45842c2889a960f42442fe4b05860e09a2322c4f30c892c061228afd85760c0408c4afb8272046257cc26d06ad2bde2a0828d052215e2579c84510920d6c4264ab7a1960d52559c1bd10192a2e2c2889e94b7074c0ec8eb0948b20dc40285851079278e1fd82a49357458c1ea460185f21802304c5510c1105a619b816893070cdc55b446588ca34b2465c57f1195171e2a885c6868f10441a34487806e121a152c0370549244e09c811691ef0a3c11f48ed84d6208212bc01504ad1f6e19a8f348d57023401683ff130515a601883c284af15a484c82568c8f0b7415c45698ad2004c4a383631c4d15a64a38647002615a429d8701130d15a60098647128e0cdc2b48ab70fb600343558c4e8fb7192c24290351c51191e4a385628c2f13dc1578647226915a607d854700061c040b18013160e30a41e1814b03ce15a47114609a1d60e24244456983b21efa271c14b0fb507ae19b8fd0821f0a1454240e18c2e07ac08788ed01c2116c84290031b3d038605b8009000e03842f681eb0c12043c476856913c6138c55948ed811e18240f58a8b021e42146c5410f821e185e30481eb07b207ac304808f002e2a2a304c617011e07ac3048d6a8c2f18240f5899a8c1307ac30480e10c2e15fc4f389aa8c2f1824476894703d6038405b8009000e185c7cb8d4e91db251c0f580e1016e00240038f751aa1185e24890688c13023c52281eb802a07aa243c57f0c2d0a962bf88f683d7023c0f582a5090e3b4c84288ec890f18241528487011e42147224487890e182604781eb00260f8a152c2a503d6023c476810f81c215fc08742a581c215fc08780e10afe07ac04780b7054a296c24a860c83d7005407081eb0afe023c00990991d2d07ae00a891301c2023c05b8009000e07ac22c8f971db507ae0038009016e03847ba8e3d011e07ac3048f149227251c047891306c6393a489c0e1016e0a9600480071ee9038607082a512262bcc04785691b2d244e1528913011e005476f4913802a0a940478e51011e0a940708e0701423434243c45b044e10e44898218854b023c1528af71ad6121c22d80b7000242146b6810f0a8615f421c843b090a12442708345068635dc1db836f06e20ebc6b889ff0912186c81f8d7495ef2bdc2b4848695ef0a9404787271a892a562658618854b2a54243845b1dca023c1524a97872e15e254ac48708b62a5421c4487890e038454b801707b12bae2138acc95b72e6c0508b808c1b09743064a97802a121e04780e1152e121a568c579159b084c2e04a9781c2023c39388ec952b039479b4a8b9a5e02846514a5b9c0a028468540e194b6023c0708d97002a038404780131d45296e00a8a5b01c303845459031133529960d58fe681c3023c53280e11ad5299604789eb0d5635622e3c5c70c5a17da32ac0131ad5191e228821b0caa) (ReplayFast.packedGroup 6 0xca601590ca864700ac4a042c380562f7a15fc02b14490af60159178856f00ac4b042a78056232a136c02b127d09060158568845f00ac1e141e9805645aa0e2c02b228505e6015826c82ef00ac885417580560ee20b9c02b2129054e0158b0c829b00ac15b41258056407a074c02b202d0356015853881a700ac1984061806a03a2015c969005605e40bb8fe4809712a485d402b809600ac29b82a707a9012e56e802b805601840bc817502ee45f402e804b14d603540a980d3007e010c46640d382f205d40bb8153122a0104464404b805605e40ba805d01a629aa015c061001a00ac025848700c2049453e859d02990496015804b00c2049401a89531526095c544412580c200ac02585b3024a2a4c2ce83aa824b012c0308257024a1674544412580c2095c0928493166d0496025802b0afe08ba069c0d30249054e0ba8177123205e40bb8933007a233a069c17902e605d40698949007a23a2069c17902e605d4021804111a5012e069817902ea45f402e806102ee29bc58a81b5024a035402540d382f205d48be805d00c2004c53383bd0376034a0a8c0352251012e02588cc824b05e40b98175134e24f401f88e0820b13847d940d380c205cc0bb90ce809705d40bb8915007e24ca015c535065a0ca419182bb038a07a415e8241090600ac02580d302ea05dc0a9810515fe2aec092897b122e02bc4b7410582a604141ab8a9c820b05d40828abf024a117c4bd40d382ea2d245778aab0456054c092896e809700ac0f4817902ea012c535836715dd012e01582bf038a14d415e848306520cb412081e906460aec069804b006a40342218a7081a705e40ba8a9d14be2afc532805c80970afc15382c28057071429a82bd09060ca4196824103d2034c47e8323057600ac0b98175022e054463e8c1f0096297c5388a6b088713a453942bd81a6071415e432f836a248215ec32d065231ea082c061005613840bb8fe7020a041c06a8043126d07a6069832906460aec0308b3503d20af415f41e9805613840a88c7f16723ecc53440d3838a0ca419182bb00560cb463581e901460294222844304820cbc2238b3f168229a45768aa708be0ac40698a40888f01840b9817702a6111c4818abb04522a82223c02b09c201840b9817702a6240c1158aff1eb229c2197c329065a07a4051824106460aec0158445014a01840b98177166a2d2455581530456240a0f4c32906460aec29a832d088e11ec0f480fb014209043758b4916962d1455582ad08ba0cba375c0e116be2d8446a84e9855a0d5e22f832f845628c20e2c1c511fa31cc000817902e60cbc191835700ea01dc1fe81e4875700545a6435780c20d5c0068a8c86af018407089ca83d3241c59a41c586520c8c15d802b00c205cc0ba81e9038a045c0a88c7d183e0b0c4b5804ba2fa0184025800d1531012e0bc8175055a0d5c5468a91077a287c025890a86af003403042c380c2003452e41c586520c8c15d82bf038a0b0c0a98357054e298a1b3c36700b90d5e1ab82a714e50d5e015817902ea3f9c0d5805d0352072c270806102f205cc3f28a5d006a01d2161c2bf054e29a20e2c2bf06520c8c15d8061038a0af60068a890b3a005459b41c582a60af40e28aee857b054c1618b4b14ca0af2161c153038b00ec194832f038a0f140dd8a1e857b01840b98177037608744d180d7125d07a605281e9016e2cd45778947162107a60008c7706520c8c15d802b088a31ac00385cb06720184197854f0afa0eac0e291511f4a07a415e88d7002a2a3a15ec061002a29b20a9c2ab055a2c0a069c17902ea243401f897a80c3054c1db80d318d62984375806115c2054c1db80d30bba2b5c2aa835708a20af46358a6106520c8c053843b09c200ac15d848707822b5215ec0d302a60edc0308ae101462b5c0708741159d034e0698ad502a60edc0bc817522fa01741e08a6081a723441538a6102a60edc0308ae1065a0ca41918acb11b613a423680d305862a6c56082bd158608f4092822715a5236e565806115c223441538a6102a605e40ba83290646054456088db05720aac3ab803f0f4923461538a6102a61bae1e28ace8af7074c402415382a615ec53d40d3814a034a2bdc8dd0dd62b3a0a9c57b14c2054c56a817902e600d403a81cb158606d40d2457b82a62b54153c0312019054e0308ae102f205d41cd917d11a223cc02e88f502a615ec4a7802d054d23d6001894e91e724244798a7b22fa05e40b9832f06462b1c0f181d311ea431c4d04909921242cc015490982f205cc194832305720e84019914491e706ec53048d186520c8c85982bb005513a6051894a82a305cc0ba803719060462030c0610ba60542069c17302ea2422030c9ef0ba614d40ba817701a62a6c27485d30a6a27bc24188d111e629ec0b9806113862b0a479c9ef159e13a41a289ef159e0f1457240d381a611ec05188f289d327bc567817502ee114422f84e893df237453d89ef15cb2984016900c95a705d4015896f09fe2b2c1578ae493df27bc54d8faf158509ee13d815c9213140401b811891bb05dc0bc8fe500222b4a468c17902ea05dc48488dd01562342508c22d0c7d055e80c815684f709ec35a49ef82ea0ca4191817701a63e44228846f15ae10ec27082b90055270e11889c292d70034544496992d62c92483c0e11675)) (q (ReplayFast.packedGroup 6 0x24c60ec8fda818f0a3c0634557867235741998d57066a35642ab83391aba0ccc6ab83371ab624c484c8d2892630ccc6ab83351ab20cdc6ad893119472e344f6c3bd13da0e82498c3391aba0ccc6ab845b193a114419b8d5b2096087c6aa8d3f0436060c14d81ab1f9e24c482847238abe1c8a64dc02d011a2d5a554c1391f09260603b898100f12946731822b1c611476651851d195d28ee51d8cad1b0a116c6d24a3b931a329c22f8d7e9327353c6a0822b1935263622e845919410b5e16b8a29059e28ea16bc2d705a6285a4c4c35b00ca31e228ec491194d146628c89890a3614744c649898a3226242918a508a33146428f85211325248e0b5816f1552248a673c11f02c9338e19a833700de100a666c227046235d23d9c2e70f65332e0b58710815702ac056884a9993084c0d04cc794da327a388c4150a321c4265cc0151d0d32de0098e8899673cac68f845d1e4d2f4e6758cf108b233925dbccc71a3608a4675490f976e243c5e948cb919604d2658c533095532ae118909e995315fc1d64b3388da2cca652c3ed2151326609c80ca9917107c216807683d30d54094842703d1320e1f883b098ff12b41b54c7d80e623e263dcf5b079200c429d83b096bf2d7c1b44c778946035254fc02d153d31ce2e883391ed931ae299840298a3080c0e043a986a20ea41b44c238952307e2258bf5a2d20af25efc2271de2116c76846d1858e085c2f986d10565022e0fc852301152f5e33c867b080e101425382b686470b6c1914baf883a03521c5c55321b608b487584cb0716035254ac4d515292eae27690a8962708ac5894ba5863a0c9c0f142398b9218dc23b82389733173c22584a501a92d861428269063a08fa5afc35306aa10741ab4b4d8052008c216839892af255c0674b4b8232443408f4b49962a16aa5a2c327065608fa59dc53d0a022cec2274b419b3e12a46c54b3f9e1a033259dc53d0a76140401b8b398662113259bc4d101992cd604a8076965f13fc226469b861e059216ac70d05ea14b406c86990d620562099c0ad0a3a1a6c099408b85aa00f40454b298cfa0bd4724441988322bba1f5c40f07d509f62ec827c964b01bc2c5419b8aba066c2b44b2388222c8a09ac52305b204d255dca6d1576327258ac30d0ced13a6274822e9623133406a4b0da2823ffc29c4b0b8b9611c45854b03842615bc88b4711897e0cf4388472982da145c343438f871e1ca213ec27d0c552c0631880d495ff0bd40ad4af9836e06ec5cc4aef80c607cc0444aed81ae09d40774ae58a5e3f2a2fdc21f0c3611442ec85fb067a02c467e4ae1805a4184174805695bb137414b863a87d714ac1f54ad78c1e432229cc41b0a712b560db81bb17592b4e26880d4959f10747c64acb81b203ba563c22910992b0e26c8ac1883e0352549c295052e2a4c55380d4957f061440f4abb84ba3e1a55bcab7032a3cac1148ef6956f3afc1148e7e8d7b001c00186bc955b21740c2882894bf297c3be4aab8b420792553c023085a00a2550c5410b7215da54ecc291e8e312a54dc06718492a662a385b90b552a4e14a829709b200a2548c25b151f35ac2488d6e951b35dc6a882291b6d2a26443842d0eb929f642d8a7b90da160c4344a7390061fcc2c187fe892f150424b4a7181fa34aa537c7e902f62012536c25904b632ba535c7ed01ba1fea534c81106b62052533ca6710c6035c3ea4a6781b203743e24a658f521ec41ad87ac94c702bc05587ae94c335646b284911ab9297e3b881850eed2976404804d0f4527be14389ee9483084c268829301aa16e40d04a318d0207fc832497392e63652512c2591041268e2a580071345287e2a5800708d6112a188c31117ea07924f7c30904d1272e2658ec902c9270e431835b10b1269e10281e29347134c266844a93430da44bdc3f301a925ae6b2896b14a925ce00b8d6492d725ac4b7c38501a925ae6b28017070e36523b6c0b1015e1db2481c903100d25a646388b70bb221524b0c54b0a82090c1478b2892a7001c001887901fe1f224a7c541084a109c2b9494b800e03d406649498ffe20042ad87f0928322a41ad8890927f0b8415d45b38b661e6a49ec1bb16fd24ce6118932926f45d471f8e6308be331a499ce3b0556373a497c2ab055a373a48dc589100d24667f98132922f167c33c4915836e201a486c00f18a1242e1188b82921306f41e09160920f13e447e4903902602c43cd48fd856221e247ac2dd037d23ce0018aac91d323a411382311df123a6690822919d92386175820f841e070246eccf30452349246dc00305ba070c4b9805691af015c0e1440d881a0e741f448d584060792469c0131959234616e811e919f152c00385410bfe034466f48cd83a62912465cff30bcd2326003800305b62c02442c88517ae0aac5d2488585620ab45ce4883836e2eac1dd8bae8fcb0c6c384c6ad02651bae3d7833d0f551b764098043112d12de01e803f101d118e2928435096e118c38445278a4e103436e45b38f7216243d5459d995a337c12c8cf08ad30a042ae86288a7308040444537814611bc1dc4535a2d20352274c00500063db223ac2ed02850e2e20e838b06a5111e1a9841d06cd110e286844e878715fc38043b98056112a1d5c883110a153a015c02b15f10d9e0158ab686af00ac23a433180562cba196c02b1235) (q (ReplayFast.packedGroup 6 0x37c06441cd812a01d20acc1d518b503fe04e800303ce081464580268193031c337866d019235046aa8d7303aa20bc46a81b71029032607f8877055603fc43b854b018e072433782670c32218c10b884d0f6622fc166867d0a8e194c33687d505ea05ac00380030c82056412580c9022e1ec4150852303aa20bc0f2831103da02a43f240c982d60b9411e823f01a603242e981ed115a146c594415989c234a45ec843d1ab9031e0e480ff10ee1f540b58007000619041358863018e22f40ac864d117e07341318217109a0aac0e7811705ca3f7c11e823f0f1604e406485d304ea22b468f851b0386096c5948815035a34fa131c64101fe031c45e81590c9a07346cd899a839b21dc45f82cd04d6218c3ea854b0a82035c3c58add09ba14c42e980a9039a1b2445685ff0a362fc433087b10e7a03f438441cd8faa09ac43180d70f1621dc003800304b2097410b8d211bc221345f8811682b309ac43188770faa001c00188b9024205640e682ca818f09ac43181c901fe21dc3ea80070006098c063864d117204840ac81cd82060efa063c61b04d6218c43b854b0a8222fc063884d0bf2085c2eb81cc818f22fc3ea826b10c6035c3c5861b10ee152c00385410006031c19188ad0bee045c3d885d501fa0efc6f842638c36072407f88770faa001c00182cb0c9a0f2c1318323022e29c43d84263917e186c2a5854104c621321e5c26b10c621dc3ea80070006085c4268323022e1ec407e81ce8647152c2a082e5047a3f1411f42cb84d6218c43b87d5000e000c45c812102b2040c0e7cd2904b634ea0e4c7d501fe21dc17a831f06560c9454988bd039e1e2c0e4884d050a0a3453387fb062e28f416582c90f62205422b81be862f07c40ff882f155622ea0e4c1cf0f162a4c45e867f06560c7c3ea80ff10ee0bd4163831704d60a1c301866d0ff6079441781f1039215642ae85611176445c4454317843e073c3c58a93117a03fc43b854b0a82218c5338619042e056432688bf04c717e489541cf952622f407f88770a961504144828f10c61864426821702b2193445f85f90bae35d40e6ce8104c23bfa0acc8770faa001c00188b90242040c6f98d2b04c2374207fc64f117e05640e7826314ce1e2c07f8a93051e073207fc1590c9e22fc0e7826314ce1e2c2e987d50606194445c80ff000e152c22780030dbe21342ed85d7115a22f426a847b0c7215ac36c80c50232035432383cb15f220520e7c1590faa0c0c32888b901fe14a432788bf0a2a190418b88bd1526099c4318a6705f21e2c191884d05a609c40e74323800e000c16d8fdf02320ae218bc1590faa0c0c32888b901fe14a432788bf0a2a190418b886314ce0be413b878b0646073c16282d305b221347ef87b0839f19f40b586610e661cfc358905702b607b402f81cf1a290c8e33e816b051e0a4c42687fb05a61984399873f0d62415c0ad81f103ee017c417837910290c5e32788bf0cfa0c0c0b5826b0986099c14386030cda0c8c0f2826f05121fec426882f0f160b4c17d81f11f4e1792131c26b0986184419181cd917a175c42641598faa0c0c32888b901fe193c45f8ac71986218c2e981cd02b103fe07d80ff05720b7c3d8415985f214a428a864102b21acc35a87350e061b3433084fd062e01a41314cc38faa2b1c43181cd0c9e22fc3288303000e000c6ba8cc3109a1b7c16d824315260ae445e81190baa03244564cc39a8235d40038d550c9e22fc14d821f199a175c64f88bd18c22a4c31d866d1e6235ca563c6511172193c45f8515060605ac2a585410c8209ac26182670c2219b419181e504de22f442685f9105e175c16982fb1b9e358a0e6c2f90492194445c864f117e1454003854b089e0c0c0b5864119862b1c12581cd1b9a213454682d30cda373c11485db087235226e7c67d0cc236c439f81d520ae20bc0f681e49b9b152c36f824315260a3c14680a90c3222f43c587fb1aa2065407641cd8a5222fc28a829b0436174c45f867d02d6152c2a0821f05a617e43308a930e661cfc358905702ba07b40e6805f1a2b034c5d2882e958f001c2a58651089e193c14d85411aca357430c8a93158e086c10f909d0bfd2b1e69f8d630dbe2b1a661c2f90536096c69f8cc31e8e358a661c54b0ca222e4294864f117e145414d85410c82174c10d821f05a617fc2fc866109aa1ccc29a86b11a2a3562523ca47044e08a46844a47948e330a6e5cbb714a2089c5db4dc5802e39ea6e0c0691ad9367e6b582611ced366e1b584d90a691b2605485d30bd617bc06288bf109a1ec413882d30d92179a5e6cbcd1879360e14686de9aa7317406a4d2181c60aac43b4d1f92d6359468cc36b14a9345e6f080131a753456008815c9a270fbc1f881e685fb0bf41334b4f82222d3a250c4b906b6103c25086da9a23161c2c488c49a1f108c013495396ee0f1463447b987ee0352290c51f0a421ee2080c953020203f43ec4d0d913e203c04587aa9a0b1a0433f88c29a0706142ca8c489a030c3c03e47ad8f6e29943d4879d0f5a16542af8f1c99f305242428a6701c61df267bc49504c2218a67acc13187a2fec12b8c3e9337266c6b545c7802e3632150cd3d0cda34da076c2a109923f4c07641298b8e40940944cf38afe13fc1d64cef83762daa676c90f045608a45bf4caf8c224482653c035045d) (ReplayFast.packedGroup 6 0x1c240138859084612e42af885d06ee1c6c1a347098006151c216841f084a1d5442e83b100c616545868c25032a30da381c0030a8e1f143df81850e0610b420f84250e8e1f3c1d88a9a8e071f742a087cb0aee157c0e48c4683e310bc2158026833703b42a587030e121ccc0c980ed22d2031c13582cb03360a4c010801b03e2038c42c87550f3210844c4885c8f33216443585410ae621a40d0855b040a3af4359cc9303a620820f8c6b30a821f143f087cb04ee07c42b987dd0ab61eb475e41f18816108466487cf0ab20d6c373419b84d6098c39f87990f8a1f8413b84bb120a1efc0c281f103363af43ee856108561f2a482c277061a079c0f185a103da1f742ae819b0f5b096477d479984c6038c43584bb0f321eb4410830d03ce078c89185930b42081c42e88690eaa1f562ae806516191eb614081cb03e21eb416287d50cf60c8489688690aba066c0e98c928fab151c33880d30b7602742d5841f004d1eb60f882fb050219fc0b5840b0d16415c342873115de15a43aa842f10d11e661958325051e3e644108841038220240bd8e2703a630ea384c0ed00061c2239fc7ed01c61eea384c0ff061a1c241fb8b348e67064c076916912e603b42a587038cde1c0a387cd6503a63032384c54b0cf6079426186188e07186437ec2670d9b0a1c1448aa68d93145c28987aa8d6712ec25c88908a371eb43cc449d8cfa214c42587c3108a175466543118a5a14ac3e742f58a36147c44b41938c0603b48b480c70a96001c135819308662f6488887050896194417a82cb09360c4424e8d9f1bce1f1442b80fd0f45127612e87c510ae1e8c07e80691bf90c460628143064a18e217ac60305ea0c4412d8dc085eb09ac00187c510ae0bd442e9123084620843aa80750797018c48042f58f8a0bd41e5890100d61aca1e5c7c50a5a000c02f8c8b02ba216435a84b906b61bf424e41938c0609ac0769169018e000c29a84bd0f8a004c0c9849107962174364807701222b540e188088d9330040e986b380ca20843aa86a1861a2d621e5c26b0006448c211882100ea074c60041938a6a09ac0018d8d032621641ad885d2246108c410807503a630120c9c7c50006322c216841f180a1d54032885c81db031c2a5800701da064c1e5836b01aa137462e86190a6a147400985c78a96001c62e8535097a150426b835509ba171c430854b0a82124421a8d7b10ce116432685f71b2514762a584dd0c32001c62e836b0a6a150426b8355002635dc6a88da71b0e03d428e896108b6089c42546478bfa03d44b0453594c214d475084931d6914d624a849b1d3112f612d8261151d0f2e0c984db01a909ee5308a9112d5064e0c990db01da064c16680c7059609ec25e827b079615040c985350ae603b416680c70596001c359864714c21a846ac46b3879615040c985350ae603b416680c70596001c6bb8d6b151e1a864a091110d33167c200464784b636544a091230b3e20ec0ea8db2897b18144b9427b81da1df41e5886b0506031c25e87c50a5a14d442c81930a8215e42b9818f059a1564165864710ba448c2cf8821080e0bec02f827a8c8f0d6c6b58d452086265c38745e59aea096c6db45358a6a064a2b5cda704b635ba29ac39701a914560ea8c0889fb000c27e43cb81da064c16680c705960f2c06a44fd83ca079c103807687972a4c2a5800709b213541c7863306d6112c4ab851d048628ec4258ccd13250b362a58b010c31064e0c98a9301aa13644ac41938a9603b430c80c70596001c0c98d65059a0dac5309111062301a46ad41938a9603b430c80c70596064c68c854b01da186406382cb032613f452a41938326152c0768619018e0b2c1e5845709fa2a3c12d87c50efa21ac3f6852d097a0a0c565801f20320c4227ec3870a69115e4d180d4879703b40c983cb018e0b2c003854b0a820dac01480250422068414684571ad635c42488d6f0e0a112c32680d508a217e450f8d751956327a22bc00304b61f143be886b10b2210411382290e1e156c4348b550b42167c410807d10ba01ac48243cb8a96186406382cb000e15046a88d411a96096c3e2877d10d61fb429684bd05062b2c30e86991a9e1ac41888211003e06841b5828d211617e46a4864d0e090c463e280030eaa44f4410830d2246081403b81e28327152c0768619018e0b2c001818f004600a416681931aa235046a5825b10d615744348215225a167c2d0882100fa074c5fc4193831e0b2c014854b0c3206540c98daf1ae2096c3e2877d10d612f456586a10e5e18ac2e982291082090c1e5838713460c446c743cb831e152c2a08535169a363c29b83118922368a166c0c701aa0e1c4d18a60859733e4533876e81db031c1848a85065609bc5498287050a0a2413586030cda03540f280ed134600a2076c541152e152c00385410b8603b4014839109a6033c2fe82cb05420b344ae81d51966065449b42cd8fa603643c442cb8a82152c2fe8a3b109622d445989930aba23a2150c7bf01b21dda076c7bb0ee21fa406c80ed1a9a075469f40ed8ee21fac400854b000e1504076894909a6033c2fe87f9199a176465640ed9ae2089c07642638a8215e421590e8839b000c04b80748393074c0ec8eb882b307240ac8c3c8393074c0ec8e7e81ff000c0e640c981fe0792063c7d50392031c337826710c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21f440c8851042e18140bd8e38846712ec2ae862b211245020c8c17115263414137840b117621dc40a820105920644426819b0d9a218a0cdc2c9040205c410b85f30d8e06dc1194191952622f41378285051a218c3fd82f10aba3da209ac08b1526152c2a085f901db0a3c1468aa68117008434d8021136a03b40c985d3061e16e424f855904d2164c8b485410a8e190407d8bd9026a1074212894f0b5615dc10280d3029a05cc0f18025058a198c086805f033614d40458531097a02a41594135804226d4076830f0b72127c00181350322034c1a3c2e911ad0646101820b1532107c5504135804226d40768193026a04340b989b50322162a11ac7550ea61d5c1638234835f06bc40a431990b6226c4388347108d06be40c8817101e204c340851308c504d601089b501da064c2e9830f093204d20c9c5330c76064a09ac5b901f6008424f85590b26102c3208419026a16cc46585e7096e1cec84d8766826b03ec2dc85590b2614cc32081ed0632034c0a6819305de18ec2f785190cc21cec39e871d0d5a15a409a84b7035e1d322b4c7b722821d1224fc547084609fc03685aa8933001c0018bef0c9a047a20cc8c5113e161c40e42b38f46031c436423585e208d410b86c51ede0aca206c8551236211a1e5c85d114e21cc42483478d020bc436840ed804203b42c5427f8a8e108c5ac85aa84ab0bc413f40ed8a6618f40768021061e09a44da859322d2017c1fb81910342034c162823b039644fc03683cb068e341420c825510d622a446187690a562c340b881ff04e622a4205855f1122109444e83170d160bc40d443178d0a1bc404383c107d109562058255081a0c5c453425585021d543b386050aba07fc5b18ebd04aa3bea206c40b081a109424c8317111d12660fe835b0d2d103600185470762103418b889a881b05c429584bb0816103424c864d0a1210cc24f860514f5127e25d86ff093e147c37d88c50e4a15a224cc31711811066682840b0fda20043fa87ff0e9612ec302852b02e2106421287f30b06200c206864d0ff910362068513164d10663f8894906b63c7a1e5c05f0a6618f48b48bd9068e14d41e587ed04f612f44a48dae879714cc3998aa7004e03e4212896b04f604ec570885b09221d543d1803f17290d1e45e87fb11761d8418bc55d161908ee1fb80030a8e01e421785aa83230fdc001823a81db00844da830f22d214cc00181650b160fdc076863d0322034c11dc1df012e01e20c8c02117b203ec18782690c820c9c16282b5034206444318877117a1fec13b82f10cfe0c5c11d826104ba2c6211dca3304b238e40ca8efa832314d411d8f7f0622096443588570fda19fc25d8281054606540c8862915b23e9a188cedd09263bca11dccf7093612f47238f19032a1fb2076c3f700be00840b28bd904d2164c8b485330c8215642dc8a9900da077c06981930c76174c0b98663021a066c29a80ed097a126c24c88690eaa21741008b22833722ec3b088bf22821ec438c87350bcd064e2dc8541072a15ca076d169029a16e407d85930a660084320863b02e6198c08683950117174c1628559004a14c4054823b0116031c4628b0d0ed5031e2f385231231022e3d287a10f46299410b8edc8043150406380ed0a6645a40c9819b15260084135863d0c7625cc1658531068e0e542bb801b033a022c18691230191022e054840b0a96150400180ff083219c454c80d3083a198c11d85ff018a015c0e183110e8e1f8c3ca808b0f790c460718a7c8193000c1028b3503c500860cd8a9301da45a4063866f0cda1844010834701920c441e5851b840a07921e5c423083a000c2a380ff0812458c243864d0ca20f2c3ee87090f990f2e28d83cb0e361a8c411471b9202018c381c8270b0620f21e5c87d079620da28dc75b0ed6160c3b3431189fa03fc18887cf1052229c34081f50a361d74351c0630a2b14545fd451b90ba20a417b816b00fe084454480d30972006c162878715da09d48a4431189fa03fc2058311094210b410881a101a6006c2ac82c50a3601ac41088250eee12e41bb86a315d9146e3e287bf0fba1dbc17b81f50b2a05bc13a8f6889431cfc3df80670e8d0c46001854718022fec604835b07be07546018825084a0ec2064c0ed22d2066c337866d0c2200841a380030a8e032407f8311004e107c21283950e360ec438187330942146c39f8bf9032a301a39fc06b00ca1d3a28dcd5b07c22fea250c75d10522ab40318bfa8623066c07680c722d219b430880210cde0d1c553853101922a4c0c985330a96150421684290846027404d85770622034c31f8663047617fc0e180c50a3605b4250873315e61cfc1ad8a69155a05ec69f473f8a9615042a388930756162440647339ab235140ca8d8e89431fc43ff87f50fe61a0429084a08e37079c3dd874b0ffe1fd43f4859500ca30222b6ca930ad90d1e2178a9303e24054664402183361844336866f152603b48b480c70596032407f83470042006c20c856d8ada332220cc4190f7e1f2c3a387dd0e361f3c2ca835b00ce31d238dc0030a8e107420487cd22c61934384c5830fc5106620580030a8e05ac29680e3104221a442c87550d0212e403184190d1a1a147b1870b0e12217420e840910b6458c28f864d10d91c262ca83ea868f03fc205873f03e21c0c071882110d2) (ReplayFast.packedGroup 6 0xc7c010816500c22a4c14c854b0c3215040668243093217da290c061063e00840b3806f00450186010803f00c2148418f808d02cd16ce6668c9e8ac3264c2b08e1719ee38c22b0c9931b96158467b8cbc8ad3213442084bd0a6915865288993045633dc71245218a962a4c143861906560c7c2a3809f033e01b403785c50b5619ea030c007051a032c143854b15261864192832b03820c7c01f8021000601542b081670a420c7c56783d100c219ea2b0c003064a0cac0e08055063e00fc010856107a20a940b2456180060c9419581c100aa152c54986190042148601e854b0a821a6c24c840d0bf233b4487890b175104ae09587868a370c9c0f244c1863a282a25cc1b7176902462c38894807b00f4048880e896f22a42ae88a687a70c6401343cb844e2bca18cc30b0a3508d611a88c30abe224211ac55d0ac2223a01fc03f00420c3c37e42338aba42d2095c78b0f0604ac3b941af800e000c326864f023d024601e84b70f3500fe010830f000e000c048864d0c9e00fc673403d835e00f426041af8e8a01043d54097836e24f201fc1fd0a9600fc30c8a9300420c3c04882ed01a6025c0d781470a62250c04b8a9300060b0c02c41af8466152c01f86190122001c1768a9300420c3c06983190f6614cc2a080cf035e174c11a43198bd619aa0d7c54b007e18645498021061e024417680d3012e02a434d80fb027207b406281ae846b18fc1ca819d0aed06be320854b007e186404887b30c9e08d40b88547000619348b18233081615040e1831906aa0f4c0d74319838605c42a3800322c6102c212838d035f06bc0cd831881230084187809102ca08262a58547021a15a2048c0210006082429083cb0386015c048858a879708241e5841f084612e2260c4b70eb512e60c78026879708cc1048521079610b400184c100b612e225bc4b700861d321e5c0210466082429083cb086114860c7851f884a10a401342558386095445544bb96120b1e68882c6841308cc0018209085a109425d44c18006015c58442098466000c104841d084612ee02b8b090006015c25cc1c30972344440e44b9838634442c18818893f12dc85b44199a1a1d6a104c02104120f2e04a858a841300840019169061e00fc336820901110dde25c837687571e6c5328ad4841307940f388d5040a2a7c1044255917e20740958892846700fc3368021061e000c210842f01da0222104c7fb0fce1fd409587f081db08240f2408b861e000c19581e5011301e42c5403f80420c3c4da808b046600fc215846303e100fe0458a93007e0c9419580890382206a044c08b152600fc461825500420c3c4da82330b26161c44e849f084a450444884630dda252201fc25502e2022c5498d0500420c3c4da8233064a0cac205800700060eac390871d0d2a02241db81fd00be0fdc260803f09762f64382864d038201640a285210b6500fe045825507561c8434a808903fa017c2608021136a0fdc1db871d15263414187823301da0c9419585330816000c01f84190076016472b81ab079510661db8171037e19ac20c851f0b671c2c2958811114e010472b44c1864a0cac45d8e57007601040df8814807f12ec26484c111761e2c4568e5708fe00ec01f8041018a06fc3cd41fd8b160082044c3ab04aa022c010830f136a08cc192832b093e02240e0880e81131c8434a87171ec6164c2058547083a10942d58f9900be022423185b70ff502260fe8088893f1c8434a825500420c3c4da823301da022c19291690816151c0fc849f083a10942d58f9900be021c01d803d0b6516de3fa83eb0fe116ce010854b0a8e19ac56a8a65028a45cc2b4c10b0ca5127e44d866b15150eae12a8021061e26d411980ed01160c941958593075622ec8a0855b111607043358425102a344444c43ab84aa008418789b5046603b404583250656164c1d5849f038220644079141084a156c406449f864a164c0fc849f228216142ad866b113e1094449449f8816151c44d841d084a16ac453888f1f320d6c02f86970ffe118e14980248757022c010830f136a08cc076832507560c9419583cb0b060704335881c87970c9419581c110310eae3358d10858f20642c1881c84ab022c010830f136a08cc0768325065609540e0874c84ab1d9c19285850cd61daa119c42f093d03b60458325004245a42a080030a8e03b42108427085644fc10783b100b20d4c03c8135046620540cd88988467151c00183b104662034408880514d2019c63c806918dd08ce2a083530a8e000c1d8854b15aa066c1d5835b1129066e0208882826b1d843a6875d0eb204ae1ad8ad481db174c0458a9304de0c941958021136a164c8b4840b0a96001c09a864d089e070407687610ece1da43a684bb03f604ac2ae855b0e961d6414382930eaa1d0c0c8c0dd04f504ae851862a81db04d4326802117de174c0458021136a0c3c07686410b260c9419581c1032205c45498d0504de00841358463097608cc0cd886910fa20644288605058e0bc40fc812a833706441378a9308c612ec0b88d05081608041e586050c4e1cb4398871d0b6e156c0cd880704aa210a0cdc20102e2066c40582c705e2415a0cdc19b0b0e21c4212886e87972a4c68288670fda0a4c0b2802501f6107c21283cb0a4e216a231cd0510d6230c43f881b0336214a119c23310d2)) (q (ReplayFast.packedGroup 6 0x38b201fc00705720b7c16d80ca8043008434d8021007e0c3c030807305d2034c105820d038604e44b682c2807f00842c5803f01aa02c426984d900c201cc0038083019a4594010815f032208e482c867a8163020c1b5812b004204b4166408380e600fc06a806109ae020c4a59164810700fc06a84db06d6135c26e8bd9000e03440c880b080e700fc06a8935010600fc06a80610a96150413d84db09b2134c0398239048608f433185f68473018401082cd02be099c5ec803f01aa152c2a085fd047109ee095802101060b34037827a859b04ac01f80070006100c2828b4a84f70b8c0124073810604ac5ec80fb007e03540308021000e000c32080cb019a135423b8191047e1b7c582831d058a0b9c08f81670a0a01bc039805508ae2b3c13d82f1007a0b32171c08317b200fc06a84dd09ae06444a580b0832301842a5866f04ce1862058c03f01aa135c2a0854b09ba25842fe835500c2008458280b10a6a14740c885c6816315042a585fd117a218c3d888ad109a02c40fec5d90b39020e01f80d500c200842a585410412095404184dd09ae3f7c2fe866a832315a42b0826119ee2edc1188bdf10c1020e010858b007e03540fe84d309b20084187806104aa034c0f6810b021a04ac5ec854b00de01cc13386190cf641642cf84571a0a1af40418191102a21dc0d1882e8107218c4048857104221a4433875510c20b2417985250a22106c04142cd862214d20fec021025607f4096c06f004904ae01f80d500c200840fe815f04ce04b426e84d90256034c233867b059a2562095c03f01aa04b426c84dd03fa04ac86281c282570084095825585da0822095c2a50a8200fc06a812d09b213541aa83cd056a0b1426e8fa501f6001c0018641035e033402d82ef04aa04ac1d582430ba6232c06380ad0db905ce31989588267000c106820300f104b617181330ba6152c01081fd02be018413386191f4a00fc06a84b50a82190433d8467029a034c0b982c50cc604342fb84d709a60f2c0d085590ae6431409583ab04aa44fc2918457050604b21e5c03f0266152c2a0802103fa057c03082670c3219ec23380d30cc617dc06a84d309ae00a2171c1330a9600840fe815f00c2099c30c85410cf6119c06982eb05c617e2099c54b004207f40af806104ce18641528fa517b203ec01f80030a8e190433d856f0412119c06982c507960b8c12181330b5601b402a83d1007a0bc429a831104f621aa188c4bd172e09645ea42f1917e20542c4889882670f2c12180a9004207f40af80610a96099c30c867b08ce034c17182c5029a15bc10480fb227e115c33f813310c61ec445f8877105e205413b816d0a460bc40f787e482672f647d2802103fa057c03082670a96186433d8467029a0f2c06982e3227e115c12185470ade194c27082c504120a9407d803f01aa190429a813304f61814159c259062109ee054886d10120acc2c485d510b621841ab83cc826704cc42b882103462022099cfa50a96186429a8457096a09dc302827b0ad6365428e8a650d7a04cc21d4457907621fc0d1881a87970f2c0fe802102be152c03082670c3219ec233856f041200fc06a80070a82151c2d5806d08ae136c26b857301a206844b6445783fa00840af854b00c2099c30c867b08ce15bc1048fa517b200fc06a85411f2208e42698573034217aa11cc54b0c3208e426f43cb804201840fe815f0a96099c30c867b0ade0824233814d01a60bbc89f8f3b038508e611c83cb08ad119e001854703be119a2b7c1af0a4f0bb433540ab811602ac3bd40f78ada00a2030c061007e03dc06a452192ba21d440981a31059126e874849b0ff222d441688b30aba23a471081d31869126e49b895d11d21e9c0ca81d30fd1115e45e8863115a21342ec876d0b390f2e0c8886b108221842ec80af1a1232b424d8d228473152c30c878b0f221dec3c4877d0a6a17643028f231e52124c2f240dd9b2a2a34579406195260c94195831f007e00842a080030c82070403085210b821714336913f0b3e115c06a8287051a15bc25a81650b1603ec5ec810d0216082415280790cd62cf411c86bd02de0f2c06e8584879721ac433885b0cfe149c42e40dd9f4a14d425e80dd1b2a35446bb83cb198d115e01f8a930a820cac29085c50af2115c2e0866d00c20c94010854b0c8244fc2cf80d51f4a12d426985e90d3603ec0868209054a19ac1e685fd050a17bc2f9878b14be14d22f9cfa502de17cc2c2c8bd1172228c2c288988be705bc29a8aad032221ac433885b0b0b19fc293452180c20c9401085210cd6082434d452180c214842a0854b15260a342fe8325007e00842c580d50472134c86281468a43008429082850b0917be3b887ed0ff629ac13d4585863e152c54986190cf6162c2c285eb8a8e1dd42d545e7917a157445d45b789a60352290c5410a962a4c2fe803f09320352030c52100c116165928022881b1e3c3b985850f25018618f802100c2059214cca9304de1ebc45b88b50a46175c096408b8eda298c3c44061800e0a6414280cb00c20c9419581c1152600fc010854b0a822f6415280d50b6e19b4045858b035e17042fc840d058e0234014839107a2134c49b8896881b3ccc874854b0a8217e420688e9058e227444d855d0fe516de135829980c200fc06a82990933134c0144299800e) (ReplayFast.packedGroup 6 0xa64003801b063e0da4106800300fa151c320867b011610a404d83b1174201ec0088a468117001c2a080d506ce0ca425a84a5019e050c29081af0116024c5e9412b8a8215cc106823502560a6447b80288323008404182d7041e0da4001807d00a2150418e8327064a0b6c17281910ae6068411a84830852127606a84d10051120e00185470762016c03d848303b2201441483e715a90b6e1928021007e020c16b820f041a014414c8ad7064a0c9c2a08573034208d4095c1c9104629bc10b8e32807f000c041807d00a200842a0803f02561274181864f03220ae4193832505b60b7c02d85191ee615cc0d082350942076452244a189420a0440f45198006016c03e8518893b000c03e849d00b62ac428cc2d7007a2dbc5bc8b6b124a2da224ec00700060b7c49582b9028a0c7c02c86df085e035426588e2825704ac0108541093a035426584cd09bf0d541e6449d8852109418181910572253c0138327064a0682095c0030a8e04aa13ec42701a900fe0018547007e04ae32883b4807f00fc09583690006020c03e8021000e150403d826305ae10a424e80d5079e132c268804f099e0bcc065827c893b000c03e836900f6098c26f82e105720c7c36f849d0531137e0088e4a893b08a40088f208533207c424806b0f85098e14c8c20807f000c041807d0256151c1d8849d00a20084001831d064e0c9416d82df00b60b0c01e809f156200fc13144839e5638544928e6884c7001c0688f2f04f900fe299854106a60084241803f15ae006c13182351e4a2424734412b80a2020c24e832705be137c095449d86060ae213ec0ab14f104ae001807d00b63dcc16b803d16ed0146010812b00a2083e266842d01a908363e2885d00d62082028c12b041a0144107897712b1053e55d814f193d083e0e1812b01362b4c0104051838604ac04d8541004201442b98137899e0352028c1c30256026c10680510b8101ee76c8159105101460e1812b011a14742a080210136238406a84cf09a2013426582f30156152c2fe80510a32252c25a85590076020c10788db058a167c03d88490f86211c42a852f093901ee2a0835300f604dc6608ce5045233f203dc7830f5201ec44441378dd604dc35286a90d621a0c13e87d3105a228443a806b0a5e03f457f427d867a09f22bdc57b19a509f613e889c8af7075467d456f83aa31022b0c88f0b2a221a095c0210256133426880248a4b17042b94235846a252228ec30d06f113060ea8c2885d7000c0e581d900ea09560ea8c4a8257095417588e5038609541758027004600842a580070006193410480d5084a015c0a1812b018a1132169c7b900ed0a0662381d5191d09560e1800301aa0954213895b02f9095606a80830042000c2a384c104aa137c20e807706f216ac0c8894f004e082c5ad42558386130406a840b0076020c010800300ae0ba40e081ed0656082c101851d03220c8c539800300ea152c2a090e90bf2095429282810ac22274423855d09410a0668287dd11861d9c42888c502d60bec140808705a646022b0c54b0a8217e459684a10aba160c46344a198b230d41148c9084ab152c2a085f9094209540ec85258e0620da12ad0e9004e03a412a451d8006070c02b82e90382080c06a80210a8e16ac336851187e612c226fc1790041106620e840707a7129c06a43cf86ce0f3a178c959004a0c9480d42d789421f3c3ae806310510b363e3875700c6208a14ccc95124a30da12ac849096e2adc73442098106001c001864f0c9a04820d7c88911660b5c42588b50ab60a6204bc0d509a2025a099c2c7112d020e041858a812f027c10881c48127096451d884b042e21d2041c02105e2134426690c50386008417884cb0a96133c2a080930bee1334299836709a204cc03780070006151c041832512ae090c12a80ab05de19441da8be9012e4584406881310361e6c2fd88068107008417884cb0a96133c2a080930bee0c3c4e584cd0a660d9c26884b50106001c3208209019a0bcc0d782cd0ee6202440e881310361e6c40382750bae257412d872a859b008417884cb099e024c00384d10412033417980ab012d08261048144835f152c2a085f7000e033417980ab0599024e1e98133061e06bc173809301a506be01082f109a2132c0d743d380420bc426884cb038a0a340d7c255035e1a6a166c2cd17a6204a188c2150b810bc6099809501a904ce010800302660c4426880d5081610642c58073095612c4336830f0d363b2417883d300f21074013829318ce06845f680a9041606bc13d42f18006108417844198832008418884d101aa04cc2a080030ae6098c21085b90632022220cc02106221344099830f0832106e30784b088330354039816687a32db45b7825b16f50f2e1b484aa87572afc420431182660092179c54b000e150406685f704850bc6076807885c7108421383b0859b2e0c0da8cbe84ab001c78680cf04aa051a161c1c316ee12e42bd8bc48157022c05587a08323183c33d41338006008426680d5084a0644074832102ce04cc215846700f20c640b2832b064e102c0e283851e5e12ac0548ec908e22fb4335827b858e10620c8c021099a03540c88239870a12c20c8c02101d2000c33680b1011104ae1c28cb081630c2c0f2408380420c1c1338289050e0712039c3f506d101865238edb2016))) (q (q (ReplayFast.packedGroup 6 0x68417785730c9a167c2268b648907084401244198a8e14cc18884138b76081428885aa862314cc175c0030a8e0b24172c9a10961064e0c981a085b719f433f88c6859303a4266820f01aa01dc21589f884ab008412a84cd01d2007402880830006151c06a8425191610ac2d58ba50cd60b1c4078a8b11350ad62ed8968854b3b240a1427f804e07c4131c09504fd0956014802109a2007401089a10cda12c2021ccdf007f005c684401d804244c40288021000e000c00e80e9007e010c02c805b0846035426584d104aa10142438263019e255c14cc28d0051098e0108143063a2f5a12ac021003a0144001803f0086016421180d509a203a486240938a820d4c4ae893717a62edc0fe8a6d04521f1442c843d157a14a4388408b8f862104425877b01ae28ea038c07103cd010e021808b168a024a045c02100a2007401f808b00860954074854106a6020c2a580070006151c06580d109a211ec21f90d904c6194c335830d0a35098e17f851b05710956893803d01d215041a9824304aa236405584d101aa098c68988471106240a131cced121e08c45d44255848600f45c18b7f19da2452021c08b00420074074803f00a2020c12a80d50996133c268894b004a090c04b80ab04c615041a982990af60a9436e81fd067a010c40641fd8486211c42d81fd11390a9637587a8853320143ce8043104d098e4ed801316f90956211842101fe00f416181b3046b201410ac83703f3161c41341b383b207545b6408b804206cc00e80e90a82001c0fc8423004a0a4c210808b15ae15ca0e6c1d31c45037e3de80630e99022e0d98021003a03a42a0800700a200fc0fc8423004a0a4c04584210a66102c041863f03420c841938205028a051c0e68487018a102433d83590c06085412a826302b2076417582350a2a08a43e180df1081098e412883b0ab620da12ac2c304c60954138c8050e9e01044134263858608d44848c8084ab074c56f4215894207244108825105a20ec25f82770dcd07e607480d50996133c2688025042214940d08325051a408c0a341b3804200740748027038a108c5694093861a0792043c0d5094e100201fc021003a03a42a0841d06ce0f5401f8021003a107406a84d101d201ee0278024807f008400e80e9083a035401f854106ce0f54010841d01aa133c07480510006015403d831f011a008420c867a80f708442a0848d034100fe26881c4803b020c00e830d09f900760288083000601f401f80fb003a01ec04988050f7e20a4410874f05f214bc20981f902b61adc3428087035b06d411a4093803a00fc041805101260a6c001807d04aa07da049c00300fa07dc0fd81ad000e045c049821501161af428a81b301ae068c3de4215908604ae0d1880681170b9447b407b803a00fc1528003010601f40288021000e022c090811709c2083c1b4807b042a04ac0fb42159042208c10b881f04860b9411f828d01860712095c20f06d207ec049812b184a0e94621419183aa31a2049c8090346215a045c003010601f401f801d01f60a6c15a809304de2a4c10a819111ee08d40458255835a06ce001807d1e8e0562045c003010601f411a8051100a1efc4148821011620ec3bb852f0cfe06cc3004235985230ac0fb8a2517f1085614d8003010601f400e821503ee06a210ac0931526007401f8003010601f402881fb100a1efc4148821011620ec53782cf0a5e19fc14986010eed07ee0ac822903590646001808300fa014440f88490f862104403885303ee05ac17c852f03de19fc5e786b103664192049c01d007e03ec001808300fa014436f814d042208540498191035a07dc11488511092210468187ea83ef130461b41ad84aa32520c8c8050f7e20a4410881f0fd220dc0b582f90a5e09c41678a310d62056a049cc2b02b229bc40f401d807e0a94001808300fa008416b801d01fa01ea00ec083041a00fc001807d000e007414d8217022e0a641218b4505ca23dc11f8139051a247200ec01d0351022e028880503da07dc0fd814d0fd220dc0cf8b54803b020c10682d7007e0a94028802103b20bdc045801d0f9e1ef40f780930f76061475383e11d3a03f610783688127014404187bd05ae08440a6826f15260a4c14687e10ede0a6433f816f09920b3c7ee86831506193c30190f90fc500760ec8083041a0b5c01f805100d6204400e88a70126053454980fd152622a400f801b033e221c3c3855b01ae36aa07ec5410fea15d40c284b71d71024e0ec82d704222d143fa8299030a05ec711401d8a8210bc10a85c3029a2a4c0cf85790fea00740c2878701ae3582045c0930f8d00fe041808b007e0b5c2178310812701ac439403f8006020c03e805101fa00fc001808300fa01441318093032220143df8829104214bc17c816b05920aac6098c1114fe056c12581ad21cd064615581d5182504ae0c281808127208c0ea8a9c8117022c0498003010601f402880fd985605640db8804812700fc04580930006020c03e805104c604ac07e8811034620a207ecd0501fa20640d1883681fb165440287bf1076208416481fb02d614bc17c8277042e0c6c300881f0d721ddc121815b018603f43ce412b90fa208c2ca88728127024c010408b8042022c049ca9315ad022e0c8866b01060084028803f05ae083c0c8812b042215042b981a1051a) (ReplayFast.packedGroup 6 0x841b484b08127004456a40418082008404980e90267343c06a4093812604cc048c0910082014404180d50a3e000c59a81e7046904ce049809100a2020c2a080030a8e0354217842b084e01dc1a983b103ce04ca049c09300820354338842504fd024e041802100060534169866d01aa083c049414d8082035402885470006164c041840b03e219b42d586711f322e945ac81e304d201640f681410f7a20443a6880f101214bc18b83d105f21adc01e815b01f605120a0c1b719dd04ce0018059100a209c0cd874e812301042a381cb01be02442d581f101a9024606a80030106072c06f807d01220104028851f0006151c1d889550a8204cc03140df808203540a080208123072c02080830042024406a80df028303a468740df8a8e16ac21782d681230244028808301aa06dc3de80df00d6108c40840eba07a07da020c0eb039607f40418021090a001c001854701aa03fc02082a7065a13840a0814d03aa10f4622414d887a32220a0c00700060a9c0108485087a296a048c1d90399010604180eb0396035407f805103fa00842a08003008203a4211841d00b20d4c03180df03b206ec25c4063839607dc0a081b3037a203c1e083c518c50106031808301d6072c06a80ff00a207f4010800301220dbc107842505ae01640fb8141036616544088a89008222520a0cc8112120b0a048c063010603ac0e580d501fe007402881fd004212140a680910b0e05040e582d700d610a43e64091804212140418051003a07f407580d500c605340e5814f05ae10a4048414f83fa020c07581cb01aa03fc0fb8021003a01440318485036e05361b481cb01fe15043de880d102201ac2ca8c8118ea0534214874d029e31a41aa849708a210e4644414f86e22c320a6c54106a6203c1dd8c6880c7020c07581cb01aa03fc02881fd004215040018063029a053c5818421085e0d4c1b482d700b207dc0db880f1022254c0ea8c24829f072c07f854100061f7440c889b029e03a4211835300b2066c3b3414f914e01ac0a0414d839603fc88a84270852206416b8141836e07da031c05101aa03ac0fe80830042001c00182a700c62ebc0a64063839603fc2a080030a8e0ec4074842308420d4c02c87dd10321d9c44d8063008206cc4a940eb80a2008400380030a8e03ac0a082a701aa053c1718836829f20140a78829175e07e20a7c0d50006151c1eb83b1029b10941e5414180a203ac40281fd010603540a08429085e08520a0c0ff100a050488a842510520b5c1b481b7186e30c41ef8c2e82831d3c402854100060164413819b02670e341a940eb83fa007404180210a82000c0f3820503ca0c7c0d080d5191601cc04a8077091212c2049c07309610076010801d04aa024c33680eb06560532075c093003a020c01086710cda0baa049c0930152090c12a801d0042132c26884cd015619c43368025042203ac89181e316ca0234764814081d7014404980a90486008426584d103de020c0a7801d0cda095433889b701561504266835501d604cc04582c5054907be4038773015e204a0a7c16b02de1dba099c01d0cda095433889b70042134426780930152090c04180eb0f862104429877b103e0be406b867f03de0942075c00701060084268801d0cda095433889b7012602a412184cb0156133426784b50a660144001802501d60a9c2518ec9028211d464d804f05b631ac09987930b121e12099c0af0fa6218444488a1105a22dc17c80d7081e01ac17a8ae481d708440548243015615045b284b30b3e0ffc2b9809f0342013c192866b081a0b1c05788968127053c12a801d00a2020c01080070a82000c2a386710cda04cc04980eb06560c94149828d0622035416484cb06ce033c0a182091d922d94259859f0b520ffc29088cd091903ae010801d0cda04cc049825513de19c40a780510106152c00385410a8e053426584d1099a255c121848312b2034c2b982c505da167c2d0865305b62d9428180eb032633c465d859d1e79064e15a89690baa214a075c8130fa621843c4882d05f207bc075414d8a8e0354209819282672a4c8644093803a19c40a782df0572193c12a8d83169e19b44f7802100a2020c242854b000e15040018547029a0cac149831101aa0b242658367089a033c491808b16ca12cc2cf84e9079a024c099414d803a19b401082550a8e05341028211042616ac074802509a20b920a7c255003a020c010854b000e1504001814f083219c4336865105de046426584cf099a0ae42268483064a2d940d084b78b3e15ca250c4cd0049106601084d105dd0bfe17f89a685df095400e81fd81060084338866d083203520d7c4cb166d053e00380030106095400e80510042150432086710cda26dc20c80d5096a132c26784d1099a0d54066824309060bbc0a78025094216a40d7848d03fa0a9c251840283fb003c29041af864a090c2a08355000e000c08b8c9b07fa2fa433581fd035d128612a80210106014400e86710cda106406a84cf0a8213340a784d1000e132c0668483048626dc01282ef06aa12d4001854b0a8e19045b285ab054e11340f1864d218a06bc5f481fd858e07f20a7c0210106007412a86710cda106406a84cb000e26dc26880cd0006167c2d0807d091a053c106448d91f62f92177c01d0cda19c412a80510042152c003854101a6)) (q (ReplayFast.packedGroup 6 0x143c5c38987063627f412c867313a6099c1458285050e280c4e2899f0aba176473542bd82c600040cb822f00e202cc15e850f170e261c12c89d30e2a0c1413382891fe10c6e135829d13a50af60cb80710b520b4a124c1630002065c11780b3049219b413589d5053b096412e8e268493143c5c38a00832f01c42a9819701661554124829d150e39bc6e480a5016a398214ec07106960a7419f8ca506360af400780b300e215542a98e251b7a388405080a50b5e090c65e8e1f0456117451c434b816601c42aa80131c4a36f405080a5197a387c1158f4508ba446414d82211c510c6e05980710aaa30e46088c29014209648498be2853b02cc03885551c3a39646e182590142424c662424980e2154c0598555001a004c7128e2118520cfc85d8e1d090a092480e84a91c4d0926059858d14a502ce12480b3017e0a7473b431780fe2d5a14ec249016602fc32a4249849202cc03885550aa60a745078ef9016a26fa14ec1b7049202cc18b807100020e0485d8485053a08bc19f8a0506ea187a14ec36907ae26f44ce829d0ded0c5e0db89a502fe01c40598555032a3a02126c21116ad092612480b300e2154c0008381049a028c0db831718b2315c7b08c55045e329415e8c5b091e0d4218bc071070209341b490bb067e0fd41ab82ef057d0c461888317144e176c51543178bb2175c5144311943628642ea8a1685df13448628736849b01c42aa8249036e09343d38182849b06dc038855501660cfc1268ce912c63b9a126c071070242ec1b480b30aaa09347b08ef105db128c15f424d816626942c682ec849309240db8963016601c42aa800d1ae90926059824d04910bb60388a0d19d50936176824d00e10bb605981b706ea00340008d73045e35b2175c00d14690b961638e7885c7004c6bc4021804230f2169cfa506d20df409342c780262aba15acaf118950a9685e843885471344862427d90f630f2124c00d13e108e611c8ef509f23b8211cc4f509ee3baa059c0b3047209f412440b3856a0a9405980a101520f6451682a2856b249411c42a58166028411c80bf124a3752151c0710166028405489bb07020da41eb8dd72176121414ec07104ab10e483983a0849301c42a98249047202cc05089251bb5092611c89250491094685d8070849308e40388553017e004c6c789e9016a27ca11cc0710aaa154c11c8ebb002636b211cc0710aaa02fc11c80b31d3e02a4051834b1d660924754824d87023d82124c0710aaa08e46b180bf1d3e0cfc2cd4239832a08e44cb80710aaa004c4a8423980e208e4009824d07020922126c0710aaa02fc6c9424980e215541b582491ea636da124c4a91b4908e600980710aaa02fc0008d930b1a3674117833f042636c460583d703b5088629e853b044210ea10ac4d11fc9065e88385bd06d102d685e9074816725d40598071017e3354000822f19ae0e0485d8369090a0f5c1d083b706a21144220843919b102ce038855512ea337c114855319b602fc66a8cdd07020da41eb8f8f03b22494861904317ca2b6c0c790ac80e301c4171800f00e20b8c05b8bb280e301c410a80b71c3101c61698239042a0bac05b80bf16422c7474382ed1ba602846ab825504a2089c10d8219053a0a8c156824d00e23a543368e8f21860bbc83f8bbb032e02d406d84eb058e0c6c22a80b307b61ca211cc215016e3a2c0518255044e029410a80b70dae374a10ac0b7054e085411c80b712ea0a9210ac239016e0ad410a80131329085605b821504b2424c10e825505560b9210ac4650556085211cc239016e02fc2d8423985d616341248239032a0bbc05b82f5802634b2177c0a104aa265c169423984720bd418882ef062e0952177c0b701420bbc696431788ba1c4a188c2390aa202dc1778d8485eb163417542ef84a20b4a176c94705a509261768013016e14f46b48d2d132a028412a898d212608ac5898439049217846c384850de50bb617580b7017e004c2c68d7a85d702dc175833f196e35f2175c0b7017e35ec0098e8685cb02840518df685c70b4c05b8c2d016e251c4ba8c170142095216dc1b706e90b4e05b82c9854e39d2163c18309020e8215ac0b7054f004c6b442a580260f7212ac0b704aa334a13ec195208509560098ca080e309640384251816e094412c8e1904a2096412a823884d3003461f42558aa202dc3658e9084a3094405b8255014241dc837897884ab02dc79e80131ba5094605b80131c3108e605b8d8100263a3211ac00d18c908566b48f4507b9084e1b4853b00023e940bc83b0841315e45758572840f2b442b94191840e064461f420783a6076474741298776401c1a0845106de04a20fec203040e259a0fdd0bb07022eac1b341f988ee2c1a0f4c1fb03ed073e1df81ce832711440c940c785b2031a0e6c20b034106ce1c08b5e8337028464c417d884e0f320a7c5d1165d05362a88ab481bf029459d409389a60492048c1c3041605f2041c1e906a501c612e8e9280a310a426f40418a8200944ac80710b4615ca010c00d1aa900760108041003a133c2a0854b099617f42fb8663099a14cc26880510ae615e457b8213159a19c40694051838a0a344ac404180a2020c001804101be02440a680d5085e10ac02c836901261ef440880650e99053613e809181aa037c01080910cda08e406f80910cda) (q (ReplayFast.packedGroup 6 0x1c2258bf5075a0ac4244448d883e16da1cfc01d04c2142c003854b08962fd41d6846500e60e9c049839f04da0cb444281c3037a29a21cfc01d000e152c2258bf5075a287c234824305822bca196c01d04da22140e18ab284c30b8c00e824504c221e4158801d048a098443c80730a8e000c1da8dd1065a28dc247883307fa074c60a4261803a01cc2a38003076a28dc24b80730472151c00183b505c60074122882304c213dc73d81d503a63bbc1fe8c5684c3125c00e8245073e21dc0398239091a09846f584931a55125e039854700060ed4171801d08ca190c1588dd1036e0cb451b848f07fa30540e9883d21ea2012247c39f00e608e400e854b000e150433a867913fe0c7418f8309061e136426a862f09ba08fc4ab83550582022a246c54700060ed421dc01d0a9623ac1b58ac3081f27fc33a439f80e6000c2a39163003a0e7c130822f07a619d21cfc07304720b8c00e8245091223f427b8dc484c301cc11c82e3003a09146f383ad1daa13dc43c42398a96001c00185471672113a039c2e3003a09142a58007081e123411c844100e6110c13089071bcd09862a58007089a132c00e811b12f619d2039c40f088208e424682e3003a091421d8879075a123c074839f00e60fcc130439f85c608e421d840f0882123c074888d003a091443c83d70a820d9c06a8235099622c419e839e891f123400e8245088221e41d68483a2d20dac1c380d484c305640f388328473123400e82390a1a0982207c01d081e143c11c8497002e123a11cc01d0a1e09146f48483047221e2247c2e3003a091421d8879075a0da47d284cd12dd103e20782e3003a09142a58007088211342468261091e21cc43c84f9073a379c438809306d1125e171801d048a241c6e8448f800e152c2268451003a416c1d64261803a09140038e791da6120c08d8d6d04d63ba41308856891b1104171801d048a122448380171cf1122600b8dd089070b8c1588de889030b8c1588dec88ff0074332440f881e0b8c00e82451bca3b2c2868906888b150401542c188ca0b8c15884450581119600e893288ab090c003800310861f2443b878101b2327c6668d40887713cc27c8dea881f103c220843b05c6007412289071ba2005c8508de6888b08c46f8443b85c60074122854b000e15046f482b110f208e429b8b3319d2090c21d8ee688830074286443b8462210a20cc243003a09141d6841380c2210a207c01d0a1a0b8c00e82451b7e241c71742e3803a0b8c742440d87e203521fcc1d903aa310a1eec42f00f10f6e2be83b107de03521e8c01d18e50d1e1a381c087971b9437743ad875a0aac1588ede875b379c1568e06873310941cc437b86f6128c1f680d486f742a463b434f8166065a07ec03501fa2602177c4cd09960bba1a5c37b06960d3a1bec37b06a20d2e20e90a8867f2a0c5ed4305806a320a0bac38108f1049e1828175024e0fe4653833f11d61214850834b1a5a003460b434ba06a31b40068d88867f00dc117430582ea0fe418288eb0afa3d5c1d6430587f20c1218dc00d17290b4e62b800d1add05d60ba82d3045e00c41fc803706d20dbc1a0831b078a2f441e281b712422e8a18dc3c517610c161db907c82eb0b4c1fc8175214235fa0bac17505a7049c1fc857d06d223ac26684a901aa10ac5a4423585620ab46f2417587f2329c1b48175046909061188a50824f0fe4120836911d61334679812684830fe41208369084a0e041ea414d9f560532132cac904c90af623f8354854b3a542798e8a853b13e481b429b80e215040f5428b803a17b2129c5410a7e3eb2126c4cf044310a406a421380361dec00541fb806601f20edc4cd095506ce190824c836300bc4894197866e3ef205fc1b303f502f62cc80b78a0e0482059c07107923fda038c0710aa602cc05e8d4b017a02cc6a08197016602f44fb80b7017d065e05f80a9017a02cc0388555132602fc0598197017a02cc49c8070832f086c14d845d213e065c2f182210cae39ca05bc0b7137102fe05e80b3017e00044f08a3f1a8a06c46a6822f0b1a351a0d8c0bd00e202cc4f080bf1a8a28fc2a98d4b0b1a34fc6a3833f04260f5c0ed8bf8817b02cc05e81b104a638bc19f89d884a702f40598253149a06c465f80a30b1a38c2129c0710166155405e8e3704a636fc0528e3108ba0a940d84253815206c403880fb014e09441c090bb06d211045d7835084a30df4478424987ae3f220d8c0bd016602fc71640bd817e02cc05e8562832f14f4115845d21261bd483a40bd80e2065c05e8155870241e205ec0b300e2155484382490146029405981b1017a262c6de40bd8492028c0d8822b014a058c03885550f6a02cc2a9853d0a760944242844509521a2412980bd02aa149c32942539cda407473942498166065c124828b014201c42aa81b1053a094a0d8c0b303610a76115845d2236262c22e8e3d1c4e19b4714428b816602dc70f89c713162772124c0b3049200040cb822f0516052c619858d18610a2e05985968493058c0008197045e01c405982490516167c169428b8a1e2e1c122892f13c9092612480a702c600040cb822f00e22a8c05985550aa614ec15e85ab06ae0a2c336829d04d602cc03880a7032e0f5c0548001045e154c182836b18fe273c26789d70ab6277c72a8fb91b8d0c161c080708517) (ReplayFast.packedGroup 6 0x40e03982ab003a09142a585410a1604d443c80d509a2135c26e887710ea21fc21a816302021e945a981030bfa176432e422181aa100c26884db06d504d600e80030a8e142c8b1410390861f0c081884e80cb01cc03282ab00ca0074064c073055a309c03dc00f1bc5019603d801d048a000c2a3887301920ec41da80651046088410683c7026a0cb2106c01d0a96001c6a9850a826b06ac7d280030a8e0ec41e38429084a083409a422195a60f1c21481c30eae202c106c067028101962a3800301920ed41d8801d048a21cc03d8ba518a2202c0038003003a091477e87c90a960c342858b5918ba1d5c13680650281032600e850d000e000c00e824502c61f24439807b10f2088426880d50192208c035820d0cea19e4307831f06420a7c1ce8871129e10a421281a1004d0a7e1fc8c80841b134406a85470b5629040f840c9800e000c3e48873003a079c2d08b15061a164c43e860f16b2032443f820d0ead088600381630a96113c14f420d8faa1fba03dc07b003a09140038003058208343c0822105c7143443c4221803a091443980070006058c3e48221104601ac2a584e1089e0e9c1dc885701ae0b8c1edc90718050ee600e80070a9643dc22743a790e6208c035801d181e035c87b8856844313840038003003a09140b187c90626215c06b82e3044218546b342e380e6001c69881cf17ee0f8408d8d2e844300741228907058e356a106c2c102c601ec171839f041a0c4c003854b09c2113c22684cb00e6007415582ad1c22309c6f1825910ba1f141ce806510b608843aa420d873e13840b18073003a001c15582ad1c22309c6f1825903a60834414826b02360f841d6439f80e60aac039801d055a34f2171c16300f60b8c4808441114a1f6403287650d4201ac419435b803a0ab46da42e380f6007428682e285430a84417431389860c4a171c2c102c600742a58007089e1e343ec80d721ee219a160c07b02c60a7e092801d0a1e09140038003027e21e43e481c704c213e427b86ba84c3098427a8c8d029636a2130cc85029636820e3c01d048a143c43c81250f2e071c11ac0131a65071e2798179802634c209fc12500e6007415582ad0f2d049600e850f00e6091411b887901270aac224407b803a000c2a383b50a16151c00183b100f603540928429004901ee2a380030762001c4d1807b143e06bc2358b3f027e2d0c012407b803a152c003854100f611a422584cf0bfa17dc173866880f7268c1b4801d01260eb4039824300f62bcc10b80ad0612099c0a8c287005102b64e1885c80f7090c2a38003076a058c4d183b1000e10fc25280ad015601ec78640ad84d6090c00e807315761f1442081c71e6e2372049c9a306d2151c00183b500e60074122800710de1e04439809304861064421835b10ee10fc252887504d602bc55d8856812714cc039801d048a152c003854108d2112c5cc8875099e09ac2fb885708ea2aec05687a480e70074122854b000e000c2a3807304c205e40e581510126056411a83b10b56109c0b180d50a160e7c62e8a1f089611a422a423582f2024c0ac815104c201cc00e82450a96001c0018b850a160f6c2258c5d143e11a40b1824308aa0b04426877b0f8603646aa81d317f9024e0a88261003a142c0398093081a001c2a5844b09aa0ff4207409382a2001c2a58261003a05e40e5850b089601cc2a38701048a000c1d88079073e024c214886f10e621dc06a835b143e11a420c415182f2072c1308073000605441d38235049b1a6c03e423580e609840a883a702f200742858235087e072c2a580070a82151c0ac85ab084e2b4c06a8b990cee0c7418f824d047e08f42fb9021035d09360bc800705c505462a58261003a142c21f800702f201cc0018547076203a412680d518ba0a7c0a883b9038a2564192828d05c7033c0a182e2877301cc1308179053e000c2a383b10a8203a411a84b683df07bc0e581a30d7a0c1643a80af10850b8e0558cd103a62f9a14fc07304c20074285843f000e05e41268b990ce90936001854707620c141f78158846b000c2a384cf01aa08d41ed830502b108d626780d50396000c2a383a7049a109c03c85ab02b105e6039801d048a000c2a38235053e0b8c1d88179099e09b42324179846a0074122829f000601cc2a382e3076205e4437887f077203541368427129e070c43e880b0ab606dc71943b984c20a7c00e850b048a08d441184a516290b8e00e8245046a098414f850b087e21d42a580070a820ee44118073170a03a4689887110de035419e84a3178639d214fc01d048a08d4411826100e6152c003829f05c6344c285836198be0352171c01d048a08d443b887306c20b8a232c1c3101606dc36742e3853e366c171902b1bcd0cb60e1880a853f0074122823510ee208c13080730a96001c2a080030a8e21fc51b88ef0b42142c1d88fa510e621f4225809310de15cc1ad855b1dad08d6232826100e60b8c00e854b000e150400185470a16122421f83b9046a123c1d8817906d20eb414f8b1517321294307832d129e0dc4240429f85c6152c130801d0a16001c2a08489087e0ee411a848f000601cc2a383b10d3640b441682b1053e305416b8429012e09340278ad310761e743538776891f0074285843f170a28dc0748827105a0cf4412448984c2007428582e30a96))))) (q (q (q (ReplayFast.packedGroup 6 0x35e29983f50961032607182fc818703ac412805f008203ec061812d0eee1efc26380c901ce2082064c2f901ae055c57640c381d6017c02080fb09a2032406a882301ce108420e8423104220dc413874f004e1a04100853902e2319c347868501523dac1b28131103e030c3ce40e3803a038a064c05f008203ec00e84d101aa0324210841d0846057c08a810b106e009c3a782bb10661e74364829302ee0b1424f40e3863e0c9415d4073803a35ac1568d96808301041cf8013008201cc155814280cb000c21083dc8083010400e82450006019407180ef10fa167c12640ef803a0914080854b0206019402080e30476035454a84b510ae208c03980070006151c2d681f50b560ff42208879089a049412c81350eae01bc3e4852901dd04d6032804101c604043398003062d038e34d801d048a01942d48873026a21dc29581010a96040c3398bf310ae164c020805f000e000c3e482f901c6057435b86f107d621bc26c8c8b01a904d600e824500ca16a443985a110fa104434081010206215c30185930082017c00380030c1e21fc13b869b0f9201dc0b5852f05f2083c437837f098a1c943978f630d621a1c1f4815b0736139c17141038206019400e8245026a28dc2cf882303ea21f209ac10100ca19cc0818041003a0914001869b04ce01f414385a10fde07fc43e41038d360404032867304ce001c001801d048a1f24080861110fe19fc87b88770c0601942c9804100be01cc1378289050a0a1c3c080d910861fbc08182fb104616a42d0887310fa104411941038a5a05ac0ae86b50d621a7483282250e19040600e8599003a2c5400e8245000e000c3e48065008201cc411807d00ea03fc1fe859f01aa1104890887d096a21e442b81f50a5203bc1df80d71a4213443bf40ef803a091442b882305f601942c9804100be01cc003800302ba1ad435b869d0d82077412581850fde006c077878080cb0194020801d000619e44778d0080cb0194020801d0a96040408189ff146e19e418780ff01aa13740e74103803a19d2080c01d00ca152c184826b13fe2a4c1334065803a091403288ef1045019603280e7803a43da032c1cb0082007412280650efe134434d80c981fe0352032c01d048a215c06d82f700e6062c6b081d1043634fc13a816f01ce01cc00380030a8e087c11482270446358c64e826500ca033c301812521fa0cc2032cd3f000e087c1138c9d08e2033a020c01d048a001c00180c902c6040c3c087c9027e215c06b804103ce208c28a81d903a62dd2020c0c9003a0914081813500ca03a408083ef01aa133c0a088231f3201020a0c01d048a040c09a806502020fbc06a84cb10ea133c2a080e906ce000c11780c9000e1e040b187c9027e215c06b886f00e60504259870f0472096c5c28d57067a21c20a0c87f0b26180c2cf887d03ea083209fc01d21ee04d2081c13502020194039801d00060e7c15581030286096400b83ad045e0fb41e981e711d904d60648065003a09142a5800702c604fc09a844b091a050443b80d9038e21ba110cd57001e2ffa0e3c35f1491050600e813f02820eb2081c073003a0aac0814141802a0e7a09ac13f0192058c00e8245026a036400a83ac81b3001c00180d90f0104d603280c902c604fc080813501aa071c0e784c30626151c001801d0a160ecc2038245073e208c11083c909de070c16681411015088600180070f02180c2c9854b0a82075443f859f0ce621f413381f5050a0834437848d204621d42fe8a3a841b105c2ad90b483ab001c54984d50c5e21d44ab8a3a839f152c30c8a93158618c44ac41c7803a142c09f80c902c601cc122826b028a0e7c43c885710ee073c29a856b04b613dc6dd414594ce0b2c3c5413f820210ec0324101803a019451b810081b321dc06c87c8820304040328441003a09142a58007000603540b18c6b22661134092813f073e1f244118879038e09840e983da827f152c0328441000e040406a8c6b226611340928073003a091412c848321ee04fc42b4103828a050a080c0c916360192064c16301920194075c01d146d032606480eb00ca040c080800f0285040600e824510460b340e98423041a08e443c80d51bb2134426b8100820703ac0328073003a09146138c13055a208c0ea8c2107de083406a823910f2134426b8c1d020321dc21a8874819303ac032801d048a152c00380030882040406487c910f2208c0b5852905f60a7c60d8c2702b6304c53f84f309ca1ac40ea8b8f1842110c081822101d230642058423084221bc36d875710fa0dcc586429f8202007412280c900ca0b3421182208193007407580c8828b0ab40e98c26820303ac032801d03ce040408183ad002e050e039801d0891040e1f982208203079c03285a3003a2e94122887d02020074122806510e210741104101803a160c334888081d70194039801d048a152c0038541055603ac220822110f2108c20f841d10de0d4c438816302021e9408182cd174a050c062844d157221d2081c01d048a01cc15580eb00ca110443c82210846108443e841f0a8210741a9887102c6001c00187c90a5204043d285130eae080434081710816152c2c3880b05d2050c0a280c50076113443a8fcd1716114c5c740eb82c601cc155801d048a01942a580070206317406a83ef1a26208c21182cd01d5) (ReplayFast.packedGroup 6 0xc077c4fb022d033606b801d0a96001c2a080cd01de17dc0678957050a0c7c5888bf281df16dc066c02900820334077810d0272035c032854b000e15040128211013e07ec09183290bee033c1468956824700742a587150c322c52077c0ef0082001c0018121061e059c00e8007008203bc0018121061e19e406a85990a8e01941da80cd027204ec06b854b0a82119c06981bf0246186454a84cd019e0f3c57b85c50975048e02080cd0276019400e800701de000c090830f0cf2119c06980d5050e0a1424c80ce821f134c01240ef8082033409d801d01d70c0c15d40cd81aa001c06680411f2206bc269847701d60a645b0801d0a9608fc18e8bf281d7152c0878a9481af03ac06a801d0cee152c06b8a95025a099a06bc0d701d60074001800701de010409181170cf201940b38467025604b61928668825700742a5854101a60b9c2fe86648247007481040ff80ca3e9442080ad1a163b741138e4e81df007449f40eb803a0c7433440e984ba089c42040e38a96150426b864681b3010400e800700060c0c05e40d788fe2a4c06a84d909ba05ca068c193016e212a062c8430256207a061c321064e0aea05bc19312d2175c45a406f803a3bfc1568f2c80cb01bc03280c90612099c192801d083e03542698285000e136c0678287146e02dc055814709a6136c0558023009a02ba05bc0b700de09ac2a5806501d20324561830904ce0c9400e8541083e035426982850bfa199c00384db019e0a1c51b84b50c0601040018023164a045c15080d9028e068c026831101fd02de037854b00ca03a40648ac30612099c2a0841f01aa134c14285fd000e136c067828704de268c02080fb0722008c51d8b2510ea1f4c42587891326333416a88ac80df0194074854b00de2b0c30c406f816e01940748041003a001c2a080030186063c03780c509b6268c26c867701d619d42cc8321060615d40a28117017a048c47583fd004614d4399891d097a124452e81b71a9101be06180b700ca01bc06289a301a235946a88195072e36ba062cac100c901be032841f01aa030c0c780b700ca136c4d18397070e008c29a8a55016e14d4061806501d20b2c7bf806f032a23e435940c380ca03143f6841f003a03540618676818b00742cc80c481a30e1c1598534818b02dc032841f01d2007456180d509b60b2c06286050cee030c40040c592d60192061c31f0642030a05bc065083e03a400e854b10c628dc06a8ac3105e136c30c8bf30f1603ac2cc831f0642299c05b87fb01870e5c0d040b78a82063c0c285e70aea357a032c0b700ca010400380030186031418e831f06420c241878303022e3f7c06884dd0a82135c1aa801d000e010400181210a9631742838f65146e186407586750bfa0ff433381c101ae06c425d40d78a82152c2fe849b14860eac29040d1818604ca062c01d0a9619e4062911d17e5031626e827f01a9030e05b8065003a152c14980c301aa1374062826717e5031600e854b0a820c8418481a10c3203ba061c0c3016e0a4c00e8041000e000c2998421083a03e40628321061e045c0d88f0501ad031605b82930a6603e4061801d146e0194020854b000e000c1338bf30cf208ec0b380d1018a045a061c0b70526006c00e80650082152c064830302ee2fcc48b82bb09ba14c417080d5155204b205bc0650052038c01284230422068405b8303026102de012842301aa038c01482110342030c032836b008200740038541000628dc5928121022e3d941a98131063a0c240e7814501d619d42b980b709aa18cc5a38957047e28ec290808b115a218425e8a8c826300742a5826717e62c0433b412d883a12ea05bc041003a001c001812d07fa02da071c065152600a4143801d063e152c5f940c38052030c071842308c5038e2a580650186001c22780410a020dac20180d5143e038c1928041000e000c862812d1fd1030e061800700ca152c22780410a020dac2a08959004a15cc21186988187019458b80c2824b0c9c081c059020319a425d40c38a96001c1b040978b160512032c065093a343c032c0650a82010400e80070006025c268829300360354210841d018603442b981a106420c9c10581670576016406b811681a30a4c20e842101f20104068813b02722fac00e80d7a04212ea068c41d0842102c054801b000e23cc06887b31ef209ea061c4d101aa010400e800700062fb45a5843f09560fb42834097812e2c5c06a40af83de1af441680af103d025e00e80970a82133c0808097003a0c7c33b40978996133c29980c300ca15042238041003a152c0038003094a129c203858b146e167c2b98959004a038c1468097022e17f4067804d0a42022c00b8060818701942a08447008200742a6854b000e000c189908f04d6130c30980c9050e048408b8603034215642b9842101aa0f4c19484b509a212947c98025012e2d1c81089650bee0c8c290801700c221141098853108e105414186e680cb030c0e580d700ca244412340ff8d7a17c422b40d781ae150407f80d5099e13442b9895881ff030c0e58041003a0fdc07f815f0cf104064ac80ef8ae603ae2cf867481cf007433b40d78186072c020800700060c7c19280e301ce035c06a84d1099604b401490c5022e0a34067814681cf010400e80070cf208ec1fe80d509a2129409685071f69)) (q (ReplayFast.packedGroup 6 0x6c217842703e20ec436c80911f3e01840ec80628037019402790eb00560e540e58a990a6600742a085770ae601ac00d841b195e025c28a81d9008501ae027854100560e542b9806521d6072c54c8533003a009403081d90ade19d433c841b0c5a0c7447b81e915e5018603281cb0056013c54c815900c20b5c886806d00d60d6a036c06510e6019c3ab406b801a018603281cb0056013c54c8515002a31d2027c1cb00ca151c02985ab009d014e015842b085e07c401282931991013e015801d009e10942148025004e0a4c0d083210cf1013e015801d0b16013c029842d0136256417883250201014e0158541009e10b41a98052809f01940e5802b08620b5c1c28515002a013a021c00f0085016e0128003005610940488aa680a7000c0328547076200ac21880950036014c2d5830d04fd014e2a0857700ca014c0c8805b114e221c3fa855f03920a0202dc0530a8215dc032836900a2016c3f887bb06e201ac027405b83ce01941b4805b0f9615840358c49032a01b202dc3710abe013c03587dc80a7079c2a0857700ca0da44148837104a1fa42af8051862a014479283e11e3901461f383e51e25013e2b78c74808731240088e9c807f00ac04e819d128900ae029806500a23e9401f802b008200742a580070a82000c2a3805b0a621864021858b01aa19dc62e84d709b6038c037831d060603644b083550ad2045c1d88061028e169c02780ad0a420b5c12d8bcc80df01442a580530056016c298861901ae135c26d80e312c2034404580ff1d86096477f404380a2152c029802b00b614c430c804280b700ac07a80d480a7014c015405195a600aa01fc02b15a600ac01f802b0a96014430c805385122a12028c0650082000c073804302be01f2021c30d01cd00fe26e80d48057035c0158a930086014c2b6806f034215c401f90c511ea035426a838f07aa12ea01fc05300562a4c021806f034215c401f8303008500fe021806f00562a4c0298025013e01942b6854705fe010400e854100060aec0bb82df00b601cc08a83b5007e0142039c0650a8e16ac020800700060b4408c406f803a030a029c02900de00aa021c02b0086035426c8a93003a25643188598808700ac09b8a930156099c0a28043003a035426a805300e619da057c01d0cf102ae01581370086019400e854706120c3406a814509b2135402980730cea03dc2d5407389b2150426a8355003a18bc0ea8db9055a35d2036c065186e07dc6188c2f07be20a2021c02b007e010c2e9802b1526035c00e800712ae014c121806d10aa01cc32b8d1c80e7174c12180d710aa212c22c8657152600742a08cff06aa1364508406d8056014c54985d3000e255c02180d70a8201b40558073198102ae2a0822919ca01ce1aa806f89b20352036c5d3003a2edc03280030a8e116445b806d045223741a283b7076201bc67484f3116101be27085d31eaa2eda036c98f003a333c03280030a8e0ed445884f31989010e2e9802b01ae00740548243007e010c45b884b045608c432b8e3a808700ac2e980a9007e014c121845f08ba0904015804300a7152c00381370895010e01580d500ca150426c84cf06d20d545798f02807f135406a402b81ae0334015803f060e03241358267064a0a1c142908f01aa010c24c80d0808712d42a0854b0bf2180c02984990085014e00e8cf11a4a0ab443f85f10efd010e0558971028d00fe01580cd01ae01042a58541007e138408680d5008617e40298619152a129424280d1015610f468d405380a600aa021c02b007e0354020810d01ae00742a582f3152a166201fc0cd01ae010400e854b000e1504001803f048617dc06a84d30086232408f404385320c8a01fc02b007e007406a88f900da16642a584a10c3100fe06b85410a9617e401580cd007e03540298a9501a202ac46988ce807f00ac020810b01ae15042a585f9019a019400180d500a6186454a83d3094a162c068844500f22d74021803f0a41014e00e85988057010400e8007000600ac08c812105be03aa021c243015d00ae06685410a96035c02983290bee090c58880d501a200ac02180ab00ca0074001854704d6130c01484a50e2a141c03e80250762013c04f404380ca0da4021402b80a60ca406b80cd0a82152c2fb824301a200ac4698cde8057035c066805306522c4406a85410a9617dc015824301a20194020801d0006151c0558111016e01bc01484a50a0e0ec42d380af040a0c340f18be100ed01be1218065003a000c58a806f00fa01cc1568a091ae902f61568e80816f0c143bf4073803a3c046dc80e91ce1014e066812b01ae03340298041000e000c03980c90986045c09e83090b6e054406940738082152c00380030c3203bc2a58619028a035c0668053008201947d2801d0a82044409e85b717e60c7c11e85f9016e01cc20940b780ca02b457989930b66333455d408b80ca3e9406e40538a96001c2a085f7089604ac02981450c32048c02081110486019400e80070006151c05e8b15076231ec03e804f01160b5c3d3899280a715042a585f70486001c22580650082007400185470192130c08b813d0612141c06983b100a6013c03b8f9905ae031405b87a7187104ae0208007000604ac0648117028e0c241928266825700742a586190246051c18e86768247152c30c8041000e) (ReplayFast.packedGroup 6 0x35948538d5700b6013c6b141a3836228840d181af0ba6172c5858471090a008412e8ff9001a086430d89c9211906c651081a3035e3cfc80441af8042097400682191852089c5f241a38042097400681a3185106b62ac8168834741bc62540af824e02ba0cec2050365065e19381fc832b07fc3914113822627da045c0a30115064e0508964831b14cc1774189851a07320c2c071125105e62118ce281071544041417389f21c7a0b8c2691aad05be37183a282db003469f416b855a40ca0b4c02102d205ac86d8485095205b4006860d189905b62308bfa82d305a40b5cfbf1abd05a686d8ae30946287406a40c9806603220aec3f52151056e0098d4682b3415454041578146002a0a9c1951e92414c0d18ae682a313b4200414d817643120a3c07100c1051655489a8828713d403241418b1a019209fc38900a504ee01980ee826f00cc09c90c0826b3b540738bd08267004c6bf4131a0b22d046cc40418b920102097c0170ca904b62a88393010504ae0098d6c825308640c48180824b004c6c5408b88de022a091c47b019d04760098b668237415408cc01721a5045e03880dc822703846a14111806a002a087c0a10191040e7a98d508203005c07c90550afe1c0486940ff8b5e284a07cd05500262612078c39701ea431205bc00f16dd02c62388429003902be2e884ff0afe046c19f40a9801e197a045c37d02a5022669d8d35208234e2037c08f0b962d42032c051011201bc6f1808b00ca02a46ef8de30cae1912054cdbd015e3754078904d07ae0f8460983c10daa26645cd4065811234a404e808900ca022c0258dd881170144044808b012b429c6e9406f811236f403780951bbe1b2c6e84095815e022a037c08900de374c02880a900d701ac6e9406f8112376c0328dbd00a201bc6e983330aa60a2c6ee81b7016d01be028809500de04a402840958b9a37640588094816f1b5486683b7190e022a04ec0151ba9022604e8089016e014407bd0bb070212141b483d704a902de04e823500ca012c044406d8026003c0364097811e010a044c2f500a2022403590b90da6025a044c065016e014403581290111000e001834e81df000c83540ed80063eb2075c003023903a6001877881cf000c3ed40e3800607aa06ec00302d10366001898281af000c79a40d180062e9a060c0030181033600186e08193000c7c440c580063e82005c0030015030e001854e816306dc05840b7846a027402880650b4a0bd2058cb2b029902be2aa8060815b11bc051806106fa24a406a4061a1760e04223836880b7016c030407d800601f2036c00317ee3cd45c4406580da01946de8de30e4e3742032d05500c902ae1de862481531b4c6ea409d802e025e0098d2e812b377c08989bb16a1014e029836a8117375400a8d288113005c503407d982a3cd45ce407383460632037cf4f1bbd01b668b806900a101ae853805080cb004c6934063811e2d42020c003008101862ee8251175e3e9202dc4a30aaa11b41a580d480a70bb41b4405182f2375a027c61d0cae08a42ef40438b9e308a020c5511fd900fe06a897b0f8100f600181968057000c85f838100e20ea47c4401d89e2009200dc4d7021d001e31883970ae5000e0158007084a10a4013842700360074001803d0cd200fc102820b148900fe00e8003007a19a40158007084a10a401280270526109c00d80d303820c34522403d800e0c745d2806e800700ac0038425085200942998027052603e4054806506d2109c01e804101f60074001805f00f201dc102830b0632068406985930ab2253c162813b162a106c31680730cca1a0458687590eba1dac3a287610a4605b409786af0be9001e01580650082007400380030a8e0ec4021803f009e10c41ca805108ce018c02c84bb0cd20b9c810866505c20c9408f81a10a0e2a9c629896c80a3013c03280430a8e00fc2d5830d003a000c5d283790205013e03280430a8e00fc2d5830d04c600aa01fc0430056019400e8003007e079c04a8077061602c446a8124807f00ac29980410006013c01f805100ae04e402d80f90656018a028c04f038600fe015804300ca10c41c680030036209c2a383b1007a00fa027c065003620a40218837009e000c2a383b1007a00ac216809b012a0da416185af00a1013e021800300ca151c1d8803d003600ac1ca86d90862026c04a81c303ce201444188268087000c0328547076200f400d802b0a8210ac21781f100a616e403083530122209c01fc0591106201201ec01b005600ec036803f007a10bc2dc8061038609c201fc02b00da0e5401f80430ab214cc20580650006109c214894f009e017c03c80770162164c20d8073161a1d643ae806b0ec101ce01583950ab2102c032888f114e22ec035c3eb07960dda027c06d007e01ac015806d0852253c213803f0076006c032801d0a8e16ac037831d037e20140278caf05ae06b2037c0650056109c2a385ab015d01b60158065003a151c029803d084a10a401280270526068419082050b5619e2035c30d03c500f601d802b008200740038003038612ec334902105c20c7401e8117012a059a031c003068d0186015842f00ca010400181e701da057c03b404f80ca000c044401b8056019400181cb0036025403c4043805601941c1401b80ca072c015804f15320104001854721d6))) (q (q (ReplayFast.packedGroup 6 0x2d47544043809200e40218050809f0124035815b009d01ae82a804f8072012402883351d12387404780eb177e06d4021804f0305010e19a80ed0085011e063804680a70124025c0191d49012602480530096012607b804880d30e040ba8473003a10a404f832b042218e47f8404b809601241c0824906d1012e0248019009601c405f404b8072019400c833501d62f02024c04b1322012c024800f00d20cd4047800b006603ac08e4069866a012c047803900da0122029c01902b1012e0298049809601ac043806913220cd404780eb009202245e584f302dd022619a828b066a401c22d8991178a2e0423080ed16d901a60248069066a023c0758991129a2f2a034c335011e03ac4c880691791012600c8335011e03ac024408780720252035c04b0072374c035808719a625d470c4087866a03b461f8087066a03345dd8019054a3d32043c28b08c23a3a037c1b506e901ae74980191d1601a415290131aad018e01c80651322006419a808f01d6018c5b980190635018e04780c8809700e4038804b01ce429c6e98bbb1c32094c0de903b19a5012e8538170809326445e040438096310a01cc043070200e483c804921760da40ae808680930e0400c836b031a12b201cc04300c60e0407d8019066a02fc1b5836900e212140058039213a0e041be8351080a012410a897a808701ac021856480d727ac035806304ae010c6ad406b80863a22031c04300323a9400c86ba8087163400c8043070201ac031907905a501ae021801900c63bbc00c8e31017e00641c0835900e20da41eb82db18ae3f2409a4063808600640ac8e1f00320aac4928eb302ea452c66c40438b1a429c00c81331d150066021801922b627ec15f405b86560792029d0550691013e08b8e1c807f097410c81991ff1006600c813f008500660218019024e00fc0278d6d1aee01a40688d79024e35b46958063123e35a2027c03f0032004c02190590946049c73c804f214e39d201fc01900860ffc01f805300b601ac03780891b760ab40d481cb0b3207ea044c25b0086416424290790c160e041b78f37043236246dc85d9068501be0219059090a049c219835900de04c46dd8d3b1b6e0abc14e406b8026016a031c1550085016e02180d1007e014c00c81270126016c6948d5b1ac60a746b3405b8086025c0358e2680a7172c0298019007e049c031805b008610cc1ac8013011204c46c38dbb123e34ea044c25b1ea61602031c5cb00b6010c029812700c6355c8538d5a80c7049c04b8de11d263b1c75584f91f66018a037c25b1e920aac044406b9bc20cbc031c6ab179100fe01f8019808603440318019011601ac0378d07002634ac47f8d7880df374473c81731d0901ae031801900d641546a0801900c6004c035c08b1d0601a473c40638086034400c80630116415403280130205018e02180d10032018c694806b00b6358a035c2ab1e8e34fa031c01900b6018c6f08ec3124a389a031c05b015a09741b182191bbe08ac65a4019808600640358d551ad203446b98d2b1e620ac46bc85d10302018c6b6406b802601ac00c8e831cfa053c740861d0c0e03947b3406b802600640218dd11d0639d473e806b1d0218740378e8502e6181c2458e7880df060473c806f030e3342037c1811cf2174402180a301ce02ac5dc406b803239d407e806f1cf10066021806b003235846d980d11ea634da00cc04301a201ac00c8d3b13d6359200cc0191ea634d40a98d268033010c02f83591a522b1456482ab0352087449081d703a2093c10d82cf00324192035c0b100d602bc009816900863b0c6f0816d0dd2338405180e2815f004c08285d11d86378437480af19c10416009825d030217440218433030a0d8c10c8ddf00a2376c115901d13761214073844f020a2e6a0c2c3631ba50606021803507f613fc574406b829e01ac0b480fd002605b67638de11d560abc27c864882d3004c04bc25d06c63cdc6f1406b80d6004c04b8e9280d7004c07e836300d5014e052805281fb010c1fd80fd0c95053e052814e80bb043402e414f8b96014e0298c1e8163034402140538946014c02140978ba2010c047809680a725bc02940af8086028c04bcc1f00a6128c4b740438086025c045c37b2175012e0068d5a8087012c02181270116310c0258127058d022e021800d0096049c5114043808609f41758043808601ee3ef800f02d9010e02188e7001e2b7a021c043014601ec047897c80f7010c057807b001e0294051800d193a196c694407b801e2bd2021c0b1015e01ec02180e9007a022c6098c7116d9010e62780e90086309c7a98c9680f724c405880af01d201ec1559010822f089c66b40b180960b94057804b0162300c02581170096003c75383f91fb5045e0078eac8163012c0dc40af812e045c04b84ff029e4444251832907da32a405784250161025e0258749001a351c82a8d5a81170ab4798404b8096415439c800f0095013e55180d4807f0f440c2803e8097013c045804b0086023c61f408b809e12a44bf8168809f429c04b8c3f00b6013c8538097187e06b46238c4d1896187461e8c29189608a4626826b17f6022c12e8243030228bc0c785311fe1025e0278069001a3592027c04f0952025c0d190bb187d068e04b804f095205a600690bb1aad025e04b804f82d2068c69f8d551ace) (ReplayFast.packedGroup 6 0x1a6a011c335066e00ac204801f83ce007c415801103b23a7200fc01f1d2e0f9474e401f87ce0f84753401b866e006c046807b013600241998023079a007a011c1ab009a3eac065401f8036023409a905106720cd419981048037006c00f8333066a00140128023005206841cc825e8053008c0028091004a0e5489c401b8012001429980290036009401180cf072e062489c8058805304d419c8333066a0cdc046807b0052134c0c981328053026400f805b0a6614fc01482070341016e00484d909aa00a40128957013218cc0d0401f8012007c02d829118c1016e00f833900b604fc03d831f026a152419a833702460a341428029038a1864269855702ce14d40c9812f0259048e00f833900b604fc192831f026a00242a4853f0a8a0cdc0cd81f900ca0ae42848139055208da00fc05b027e048c00f413f863e0014046810900ea066c0b24123867200241998291027e048a00fc07b026a0ce41998335066e007c014828d033604ce0978132803f0ccc19a80050286067c00f83990121050e1958333066a14fc0118b4d01362c7a09fc333066a0a5414b8635027d045e19c83330a920cd429f85fd022d04fe31b8b4c827300ac2ab816109c5016e18f805a82630ccc19a80050132080c013839900b1036e19c8549066a02c409886190956076c15140b1852a0a5c4b8407d8012001409c80db0cf20fdc09c800906660cdc06980b100fa082c1e6906082730ce419b8506816f001404680b6813f0ccc19a809f03ce19cc0f18379013208140a2409f813e0ce40048005066e077c0f0850701a6036e09e88d101b504d682a8049066a434a098c289050e25c2084c28f051a25c201bc33501e100c60068013005700c461f802b18860eec1d0834107ae0dbc1ae8369188100c6015869f02123102015c02b006e304c0188b6d0376248461e402b826230fc19d869f188200ac0018be516da04d43e889c900d104d67d7807a80570424652835700550426621810901ee3112098c33702123114070800a82130064084412d84d639ec6ec8c4513a23ad208cc0151ced043e00a810e822300e408841178966257429a88ae81cb005474b40bf82063a8a05cc03300f101be82a90d2808335640208d3f0172356c0938d6100062e340b5806f1ace0f0c5fd40b9873602e2020cd591a7e00e43938d67024e358400c8d5d1aae038405781190082436c5878d62817300e46ac4007800e02e202ec02f0c960fec253836901aa09b42168c8b075e02fc02e4007807227ec057800700060adc0478c3f1d1e24c474a40b9826a02e40988117000e012c09680e4817304d409c81090666031407680b9045a0e4c0a6413980220b6c74e413181e225d45f2412f825e31246208c4314ae304a097c131028604ba09ac09f025504ce7528e991d162cc46224131825e3d7c8878e9c825f3a9c1fc86d4825703c4084c69f188104165cf8cf501e3004408240918122016204fc007013e033604680cd1e761004299841f0039033608e80cc813f023404f80f1021204dc554812b175e3cea095c2030199042607881091e76326c18e832101aa070420e9060821300b40668203033a4184856839507990336046802d03ca0c7418581c100ee257c830409f811a027c09b8aa9019a257c79d40cd861a235204fc08d005a027c05bc69b00e9027e016830d03ca080c0ce906112e242b407a8398800f03340718071022e023401680a7025602dc79d807507e2042406d809f0c46001a05bc12b019a038c038811d03ca0c7418f81c100fa418405b8acd000f001c136412b819a038c046802d025a01d408480db02560cac105807c82570704192812a825b04740f2831f0257068403e411d8656081403e40cd81c60cdc06680b901e2047479d8c9b0c420c7419081c117b904760718337019a02e4078811d03ca0c740e080b717b902e60958c9b063a0c7c19080b8825704740f2831d063e02e60e081a10172036a08ec02d0406067454f80b9817225c208bc08d005a034408b811d135e326a08ec19703ca0c744d64119971a0d346af41178672055a088c9cd1d2d043e6208105801a3562081c0151acd03f682a811b003238c403d8335014638ac07081110072046a075cc9b1e7604dc1fb83cc80d33fdc85f806d00d103960a88f3a81b700b449d40c781c2292a05fc12707f616d403c830b11a902de01883c712a902d600c812e816304e40178afd1f9d024e0498038815f00f401c40418afe0102056c0e101c502ae00b80a88147415408c807b00da00e204fc02d218100861cd8020812f352400c8d44812b06f41e28044812700dc087408b824e00e2044c57f0a0a121c01b89aa810f036c496408195aa069a03ec08d135101b614d806080d706ec1ba404f83760202025c55307261b6409682090c620af2024c01721a100e602480390256012473c80398072051c025403980320124010804b0072019419a800b006603dc53a404b8042012401c804b054e038453b404b8042012401c83350016012c02780eb0066264405b404f866a00840248039001e264403e404b866a002c6f28033121900860258147007201940248335001600cc010404b80960124027806381c239d2027c3350072019407580491cea26445dc404b809200640318ecc80930124021815b20aa010e02780490096010c030855519ae)) (q (ReplayFast.packedGroup 6 0x3e00780f0803727ac07e400b80020312004c0010191001e7518011000e00b4015400780160006003803900360024033803b01c200840508dd30556001c0008e9300c601c409380d900be0914015819103ce058c4d84021800e00ec070800100ce0024749801b0866018c03880a70042044406c8e95055a00c402e8df91775008601080068013051c003400180ce000400d803b00c626cc001825d01c2008c79b80090b923a52011c0670002006c01d80631366000c0038071007202cc034400180ce00ec0008071000e03840308e8c8013018c01d8495003601c421c8451007d001e03380770036386c4a3897507c500060318015004608b42288393009a0e2c033801b007610cc03180710012000470d8027000608a471e8ea10516001c02581b7038641bc06080bb010d009e011838b00ce006c031808308f23a840138926809b008c1c58067009a01dc70d404d80460e2c033801b00ee1c9c751402380c60054033803b01c2008c743804d0036014c74980591c31014e033803b01c2008c74a801b14b2018a011c0670076038474380630046019c01d80e100723a1a026c03b00ce0384031808b1971006e07e804d003639f2026c063009a0e2c00a801e809b00ec21980fd00a9006e01d801b009a0384715401b80ee019c0298e77022202cc0938bb91cfe06ec036801a80a7019c73b802180ce0082026c06700ee39dc01d843300ce0154038804d0222049c0db8e7f095e3b3a026c03b086603dc02a403b80c6004c02680630076005402b403b809a014c01d806280a70134052801900c6251c04e404d80c601d4033804d011e014c745806d00610136033804d00c501de00a806280eb39ec033c01300c5017e1e1805f1d29018e033807500c601f4042806700ee038404780971382293a042c067010a023c063408580ea019c031807d807235ea03ac0a300e9019e024801700cd01de07e8d5480eb019c69f406380c634fc03180679aaa251c4ba83d880c7028c03380631a5a02846508d691aae350c113810121ba3622033c06300e2019c03a80a501ba34f203ac0e11b52040403a406780c6019c08940759a5202946ae406781c21be432c89f480c7018c03a80e100ce01040478101149e025c32d8d9680eb018c0388d691aae35ec08080191a8636246bf82af1e8e361411087010a86185a033cd6f003235aa031c0171aaa251c69f405f9cea008408884f7055e041c0a481272056072c824819080b7251c73a40599d2a1c1c304800280af006470d405580c639ea022c3d7008a069403f8067039602e4015403b8032046201bc019016a418a017c027030500a600c80be804b11b42aa802506a9009e66a82271ced00961c8838d01a9007e07e8e76803b0284017800a8007000c75f84371d3e049c088801d214e3a4200ec4371d3e000c75f838120f20ad2001c4371d3e00747598027000616340884003886e3a7c0128e9107163aec2c9806d000600ac0f3801f038616fc0ec80fe804b00747598e2501c200a4088803d178e06d400d8029022200740124029803a3acc07084371d3e009c27a910f00563ecc0738bc6804f009c6b1801500623a7c00c80051d66038401c806d1d21009e6b18ddf004e003401580151d3e278c01c4027978e3b1471281b5017a069a012c0ad1d65008e1e18030803f06ec5e3401d803210dc74f401b86ea00aa002c00501ad002e0058005800a04d401b4005826a00ac00d801d1e7600140468077003e036c336809f0d35007e09a8339066a155c259826b0a6a219400a8e7704ba3a8200ec337003a019400f801b026a008c05b8339066e19b428782370ce604e2011c337003a019400f801b0b2604d419c8335007612cc13585351062008c02f808d00a9008e19a83390a6a12cc2ab802b0296058c3eb401d866a0cdc011801d003e006c2c98135000a00ec012805f00ea057c013802904ce0154336807c80ab0ce419a84b30a6a1d8c43281f3010a0bdc35f868c80530ce419980570ace11f2013c025003e001403a815f00360ccc19b80ea804b0cd419b8403000a107420f8026803b0cd419b8025005201547e7801d001200940028055023e04f400d81211f9e00a409a83f702be03542b3913900b2015c069820b1351015e08480b101b6045a02ac029003e006c1998005066e01541fb8075021a2a9202ac029066a00147c9913b004f02440134029866a0cdc0114025866a0cdc011801f00520cd4002833700ea31ac02a805906062b040138025052605da02ac3370666257a014c0fb066a001419b803b02f20c0408a810b0ea2015402b88350f3e0b7420e85170576100c02f80291072193c85b82d9107d00a6199833702f9008e04d8692803b31ac89d801c803f16a400dc335066e007c204801b0666033200fc13500360cd419b8023003e00aa011c005011a3cec03b830b023a079200dc135000a008c046802900360f5c03b830b03ca080c5548164803704d42ab8335066e006c02d80e4803704d400d80f5004600a4046805f01e6001401d80770ebe0c2c0f2826703da0814098885f010a1fdc2ac827306da1a4202dc339026a006c01180f5066e016c5d781370a11016e19b8335026a0ce42ab8023005231f404c806500b60e9204cc009000a2bea02dc4f5009b005474c4029811a0cd400283371e7601d4200841d026e) (q (ReplayFast.packedGroup 5 0x62c10b81a8800f000c8298000800b03f4001c0030003000408d807b0052000400480048003000400981111c3e01ec86a80090281001600d80648007000c008800f000a0b244ba8cd30076007402780070112010a001c015001600e400a800b024e06dc00b8975003200ac1ba800d19ba05d40014019802a01b40054017802a002c09381b71cfe0dd4014802a802b0d6400240118022001400a8975002e008c5c04017802e024c0024017802a251c0088b9b004e019200ac0050022008c5dc4011837600441e281830682163c0bf8279032900461e281bb000a004408890cd0da900460db8375005600d41fd8a15039601e403f8094801f016c6e94005800a00840884005801600140008b70800b002c0078011002a00ac0028b8c801f002c00781b507360f044a383a1008a0192007c9ed1cea00c44f38dd10066003a005c00b004a01bc70d81b5002e3a1c00f8019077a39dc15583a1008a375200fc00b0101005e0378e1b002e001c005802502d6007a00bc06f002e000c0378e1b0016009446f801e802f19040378e1b001600940da85d3002e33543a083b71cee251c0238590802f007c03789751c35002e01f800100320e6c74c800b1d0e421400b8cd4804b2ef482a8bac804300a409540198032044400f8e1b004e2ef4016802e803302a400c8029022100660148124802f000474c8111003a42646ea4013805201ea000c001006d003e008802a801b06dc4b1894711be00f46ee400b8016003a000c019002e004c70d8013002e0004010800d005600645de8025005f0cbc6ea4025836a006419c80ed005d00860008019000a0082009c0130001005e00a80018032000400b8d8b086601042e5802501be025c4a38d2e804b009400c8001002e36446c5857d0672030a020c001002e00646c98d8b0866010406f8097124a34ba020c0250032005c6c8843307a2365c3838096804b000400c80171b1600a40138c0100d62e4200bc04b000a000401480d11726014415581a7036a0122000c001067601340204001802e006469f8d57004a000c492800f000234a200bc017008310cc0209055012d013600c8015002e003c0028ca31aad012e00c800f801e1b0a01fc00501f100f65e2801d19b900ee669801d17750006000813a805b000407440298002038a002c0010009001e0148001000e3adc01d8111005a3a8c008802b0276279c6f1402d95ea00ec0168eb6800f3a54003803d007627b4088403d807600e47514007800e2f2a01dc1031d4600040938ec1000e2f2c071806b0055001e011800680630004077402d822200242c68de2804f000401e4023800202ba010c0ab021d) (ReplayFast.packedGroup 0 0x1000a000c0038129001205ec039821c8013000400180050252)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33779 : (runProg 6 (evenMask 217) (s33779,get4 s33779 0) p33779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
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
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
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
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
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
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h82 h83 h85 h89 h110 h111 h115 h118 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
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
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s33779 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4302,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1221 32),Z5303,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2024 u111 111),(R Z7059 u75 75),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2998,Z7457,Z2998,Z2998⟩⟩,⟨⟨Z356,Z4546,Z356,Z356⟩,⟨(R u32 Z1431 32),(R Z6113 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2187 u110 110),Z7148,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7585 u83 83) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z628,Z4807,Z628,Z628⟩,⟨(R u96 Z1601 96),Z6342,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2339,Z7257,Z2339,Z2339⟩,⟨Z3733,(R Z7731 u89 89),Z3733,Z3733⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5144,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u68 Z1848 68),(R Z6904 u83 83),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7356 u75 75),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z4080⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4374,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1309,Z5459,Z1309,Z1309⟩,⟨(R u112 Z2064 112),Z7078,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3056,(R (R Z7495 u82 82) u83 83),Z3056,Z3056⟩⟩,⟨⟨(R u65 Z437 65),Z4622,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1476,(R Z6178 u82 82),Z1476,Z1476⟩,⟨Z2214,(R Z7178 u75 75),Z2214,Z2214⟩,⟨Z3437,(R Z7603 u83 83),Z3437,Z3437⟩⟩,⟨⟨Z670,Z4929,Z670,Z670⟩,⟨(R u96 Z1645 96),(R Z6411 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),Z7280,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3831,Z7791,Z3831,Z3831⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5208,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6937,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u127 Z2822 127),(R Z7376 u75 75),(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z4138⟩⟩,⟨⟨⟨Z263,Z4422,Z263,Z263⟩,⟨(R Z1356 u89 89),Z5718,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2113,(R Z7098 u83 83),Z2113,Z2113⟩,⟨Z3105,(R Z7525 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z495,Z4694,Z495,Z495⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6234 u75 75),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2254 48),(R Z7205 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3540,(R Z7629 u83 83),Z3540,Z3540⟩⟩,⟨⟨(R Z719 u110 110),Z5060,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6530 u89 89),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2510 113),(R (R (R Z7309 u75 75) u82 82) u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3881⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5239,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u54 Z1934 54),(R Z6964 u83 83),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z2890 u118 118) u128 128),(R Z7402 u82 82),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩,Z4200⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4486,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1380,(R Z6038 u75 75),Z1380,Z1380⟩,⟨Z2158,Z7128,Z2158,Z2158⟩,⟨Z3181,(R Z7548 u82 82),Z3181,Z3181⟩⟩,⟨⟨(R u3 Z530 3),Z4769,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1549 96),(R Z6282 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,(R Z7225 u83 83),Z2295,Z2295⟩,⟨Z3620,(R Z7705 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R Z771 u75 75),Z5097,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u3 Z1783 3),Z6650,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2648,(R (R Z7328 u75 75) u83 83),Z2648,Z2648⟩,Z4026⟩,⟨⟨Z1194,Z5261,Z1194,Z1194⟩,⟨Z1990,Z7038,Z1990,Z1990⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7421 u83 83),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1236 96),Z5308,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2029 u111 111),(R Z7064 u75 75),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187),Z7461,(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187)⟩⟩,⟨⟨(R Z378 u4 4),Z4562,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1445 96),(R Z6126 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2192,Z7154,Z2192,Z2192⟩,⟨Z3339,(R Z7589 u83 83),Z3339,Z3339⟩⟩,⟨⟨Z645,Z4831,Z645,Z645⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R Z6351 u82 82) u83 83),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R (R Z2343 u110 110) u111 111),Z7262,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3758,Z7741,Z3758,Z3758⟩⟩,⟨⟨(R u3 Z944 3),Z5158,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u68 Z1854 68),(R Z6917 u75 75),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u54 Z2754 54),(R Z7361 u75 75),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4094⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4390,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1316,Z5492,Z1316,Z1316⟩,⟨(R u112 Z2071 112),(R (R Z7082 u82 82) u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3077,(R (R Z7500 u82 82) u83 83),Z3077,Z3077⟩⟩,⟨⟨Z459,Z4638,Z459,Z459⟩,⟨Z1482,Z6193,Z1482,Z1482⟩,⟨Z2229,(R Z7182 u75 75),Z2229,Z2229⟩,⟨Z3454,(R Z7609 u83 83),Z3454,Z3454⟩⟩,⟨⟨Z678,Z4934,Z678,Z678⟩,⟨(R u96 Z1650 96),(R Z6421 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),(R (R Z7294 u75 75) u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3860,Z7830,Z3860,Z3860⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5217,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1901,(R (R Z6948 u82 82) u89 89),Z1901,Z1901⟩,⟨(R u127 Z2833 127),(R Z7382 u75 75),(R u127 Z2833 127),(R u127 Z2833 127)⟩,Z4150⟩⟩,⟨⟨⟨Z277,Z4438,Z277,Z277⟩,⟨Z1360,Z5738,Z1360,Z1360⟩,⟨Z2130,(R Z7103 u83 83),Z2130,Z2130⟩,⟨(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189),(R Z7533 u82 82),(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189),(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189)⟩⟩,⟨⟨Z504,Z4733,Z504,Z504⟩,⟨(R u32 Z1521 32),(R (R Z6243 u75 75) u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2261 48),(R Z7209 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3566,(R Z7688 u89 89),Z3566,Z3566⟩⟩,⟨⟨Z724,Z5064,Z724,Z724⟩,⟨Z1750,Z6558,Z1750,Z1750⟩,⟨(R u113 Z2518 113),(R (R Z7313 u75 75) u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3984⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5244,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1957,(R Z6969 u83 83),Z1957,Z1957⟩,⟨(R u113 Z2924 113),(R Z7407 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4212⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4498,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6058 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2165,Z7133,Z2165,Z2165⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),(R Z7553 u82 82),(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z581,Z4775,Z581,Z581⟩,⟨(R u96 Z1559 96),(R Z6294 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2305,(R Z7240 u89 89),Z2305,Z2305⟩,⟨Z3658,(R Z7710 u89 89),Z3658,Z3658⟩⟩,⟨⟨Z777,Z5106,Z777,Z777⟩,⟨(R (R Z1814 u67 67) u115 115),Z6886,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2670,(R (R Z7343 u75 75) u89 89),Z2670,Z2670⟩,Z4038⟩,⟨⟨(R Z1198 u85 85),Z5265,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2001,Z7043,Z2001,Z2001⟩,⟨Z2983,(R Z7436 u89 89),Z2983,Z2983⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4338,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1244 96),Z5422,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),(R Z7068 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z3032 127),Z7467,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z383,Z4578,Z383,Z383⟩,⟨(R u96 Z1452 96),Z6138,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2203,Z7160,Z2203,Z2203⟩,⟨Z3394,(R Z7594 u83 83),Z3394,Z3394⟩⟩,⟨⟨Z654,Z4868,Z654,Z654⟩,⟨(R u32 Z1628 32),(R Z6362 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2349 48),Z7266,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3762,Z7755,Z3762,Z3762⟩⟩,⟨⟨Z990,Z5173,Z990,Z990⟩,⟨(R u68 Z1859 68),(R Z6923 u75 75),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7366 u75 75),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4110⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4400,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,Z5601,Z1327,Z1327⟩,⟨Z2079,(R Z7087 u82 82),Z2079,Z2079⟩,⟨Z3086,(R (R Z7515 u82 82) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z478,Z4654,Z478,Z478⟩,⟨(R u21 Z1486 21),Z6205,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R (R Z2240 u75 75) u111 111),(R Z7187 u75 75),(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨Z3460,(R Z7614 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z693,Z4956,Z693,Z693⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6438 u83 83),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2471 48),(R Z7299 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3864⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5224,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1920,(R Z6952 u82 82),Z1920,Z1920⟩,⟨(R u54 Z2843 54),(R Z7392 u75 75),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z4166⟩⟩,⟨⟨⟨Z289,Z4454,Z289,Z289⟩,⟨Z1369,Z5800,Z1369,Z1369⟩,⟨Z2136,(R Z7118 u89 89),Z2136,Z2136⟩,⟨(R u127 Z3147 127),(R Z7538 u82 82),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨(R Z510 u66 66),Z4744,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1531 32),(R Z6255 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2275 112),(R (R Z7216 u83 83) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3591,(R Z7694 u89 89),Z3591,Z3591⟩⟩,⟨⟨Z738,Z5068,Z738,Z738⟩,⟨(R Z1760 u66 66),Z6586,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u113 Z2550 113),(R (R Z7318 u75 75) u82 82),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3996⟩,⟨⟨(R u21 Z1152 21),Z5252,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6985 u89 89),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u113 Z2936 113),(R (R Z7412 u83 83) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4224⟩⟩,⟨⟨⟨Z336,Z4518,Z336,Z336⟩,⟨(R u32 Z1414 32),Z6090,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2172,Z7138,Z2172,Z2172⟩,⟨(R u127 Z3252 127),(R Z7565 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z591 u4 4),Z4781,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1573 32),Z6313,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2311,(R Z7245 u89 89),Z2311,Z2311⟩,⟨Z3684,(R Z7715 u89 89),Z3684,Z3684⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5122,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1821,Z6891,Z1821,Z1821⟩,⟨Z2674,(R (R Z7347 u75 75) u89 89),Z2674,Z2674⟩,Z4058⟩,⟨⟨(R u32 Z1206 32),Z5280,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2007,Z7049,Z2007,Z2007⟩,⟨Z2989,(R Z7441 u89 89),Z2989,Z2989⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u4 4),Z4354,(R (R u3 Z113 3) u4 4),(R (R u3 Z113 3) u4 4)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5440,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2048 48),Z7073,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3049 u115 115),(R (R Z7491 u82 82) u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u68 Z391 68),Z4598,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1463,Z6166,Z1463,Z1463⟩,⟨Z2208,(R Z7173 u75 75),Z2208,Z2208⟩,⟨Z3432,(R Z7598 u83 83),Z3432,Z3432⟩⟩,⟨⟨Z666,Z4912,Z666,Z666⟩,⟨(R u32 Z1633 32),(R (R Z6405 u83 83) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),Z7272,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3827,Z7776,Z3827,Z3827⟩⟩,⟨⟨Z1004,Z5184,Z1004,Z1004⟩,⟨Z1865,(R Z6932 u82 82),Z1865,Z1865⟩,⟨(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),(R Z7370 u75 75),(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183)⟩,Z4126⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4408,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1349,Z5634,Z1349,Z1349⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7092 u82 82),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z3099 u128 128),(R (R Z7520 u82 82) u89 89),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z486,Z4674,Z486,Z486⟩,⟨(R (R Z1513 u85 85) u89 89),Z6221,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2247 48),Z7194,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3465,(R Z7619 u83 83),Z3465,Z3465⟩⟩,⟨⟨Z702,Z5007,Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6502 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R Z7304 u75 75),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩,Z3876⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5232,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R u54 Z1927 54),(R (R Z6960 u83 83) u89 89),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2872,(R Z7396 u75 75),Z2872,Z2872⟩,Z4182⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4474,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1374,Z5895,Z1374,Z1374⟩,⟨Z2144,(R Z7122 u89 89),Z2144,Z2144⟩,⟨Z3165,(R Z7543 u82 82),Z3165,Z3165⟩⟩,⟨⟨Z519,Z4757,Z519,Z519⟩,⟨(R u32 Z1535 32),(R Z6269 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2285 112),(R Z7220 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3616,(R Z7701 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z747,Z5083,Z747,Z747⟩,⟨Z1765,Z6629,Z1765,Z1765⟩,⟨Z2628,(R (R Z7323 u75 75) u83 83),Z2628,Z2628⟩,Z4010⟩,⟨⟨(R u21 Z1164 21),Z5256,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1978,Z6995,Z1978,Z1978⟩,⟨Z2962,(R Z7416 u83 83),Z2962,Z2962⟩,Z4234⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4534,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1424 32),Z6103,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2182,Z7143,Z2182,Z2182⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R Z7580 u83 83) u89 89),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩,⟨⟨(R Z614 u75 75),Z4802,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1578 32),Z6322,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2315,Z7251,Z2315,Z2315⟩,⟨Z3710,(R Z7720 u89 89),Z3710,Z3710⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5140,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1844 u4 4),Z6898,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R Z2678 u115 115),(R (R Z7352 u75 75) u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z4068⟩,⟨⟨(R u32 Z1215 32),Z5289,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2015,(R (R Z7054 u75 75) u82 82),Z2015,Z2015⟩,⟨Z2994,Z7449,Z2994,Z2994⟩,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4306,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1229 96),Z5304,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2025 u111 111),(R Z7060 u75 75),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2999,Z7458,Z2999,Z2999⟩⟩,⟨⟨Z357,Z4554,Z357,Z357⟩,⟨(R u32 Z1432 32),(R Z6114 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2188 u110 110),Z7149,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3333,(R (R Z7586 u83 83) u89 89),Z3333,Z3333⟩⟩,⟨⟨Z634,Z4808,Z634,Z634⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6346,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2340,Z7258,Z2340,Z2340⟩,⟨Z3735,Z7734,Z3735,Z3735⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5145,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1850,(R Z6906 u89 89),Z1850,Z1850⟩,⟨(R u54 Z2748 54),(R Z7358 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4082⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4378,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1312,Z5476,Z1312,Z1312⟩,⟨(R u112 Z2065 112),Z7079,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3060,(R (R Z7497 u82 82) u83 83),Z3060,Z3060⟩⟩,⟨⟨(R u65 Z441 65),Z4626,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1477 21),(R Z6181 u83 83),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2217,(R Z7179 u75 75),Z2217,Z2217⟩,⟨Z3439,(R Z7604 u83 83),Z3439,Z3439⟩⟩,⟨⟨Z671,Z4930,Z671,Z671⟩,⟨(R u96 Z1646 96),(R Z6413 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),Z7290,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3832,Z7794,Z3832,Z3832⟩⟩,⟨⟨(R u21 Z1044 21),Z5211,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6939,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2823,(R Z7377 u75 75),Z2823,Z2823⟩,Z4142⟩⟩,⟨⟨⟨Z267,Z4426,Z267,Z267⟩,⟨(R (R Z1357 u82 82) u89 89),Z5720,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2116,(R Z7099 u83 83),Z2116,Z2116⟩,⟨Z3115,(R Z7528 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z497,Z4710,Z497,Z497⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z6238 u75 75) u82 82),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),(R Z7206 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3543,(R Z7630 u83 83),Z3543,Z3543⟩⟩,⟨⟨(R Z720 u110 110),Z5061,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6541,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2515 113),(R (R Z7310 u75 75) u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3974⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5240,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u54 Z1936 54),(R Z6965 u83 83),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R Z2891 u128 128),(R Z7403 u82 82),(R Z2891 u128 128),(R Z2891 u128 128)⟩,Z4202⟩⟩,⟨⟨⟨Z308,Z4490,Z308,Z308⟩,⟨Z1383,Z6042,Z1383,Z1383⟩,⟨Z2159,Z7129,Z2159,Z2159⟩,⟨Z3191,(R Z7549 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z531,Z4770,Z531,Z531⟩,⟨(R u96 Z1556 96),(R Z6283 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2300,(R Z7226 u83 83),Z2300,Z2300⟩,⟨Z3652,(R Z7706 u89 89),Z3652,Z3652⟩⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z5100,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6665,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7329 u75 75) u83 83),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4028⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5262,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1991,(R Z7039 u82 82),Z1991,Z1991⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7422 u83 83),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4326,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z5310,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2030,(R Z7065 u75 75),Z2030,Z2030⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7462,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z379 u4 4),Z4566,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1446 96),(R Z6127 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2197,Z7155,Z2197,Z2197⟩,⟨Z3340,(R Z7590 u83 83),Z3340,Z3340⟩⟩,⟨⟨Z647,Z4850,Z647,Z647⟩,⟨(R u96 Z1606 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7263,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3759,Z7747,Z3759,Z3759⟩⟩,⟨⟨(R u3 Z953 3),Z5160,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1856,(R (R Z6918 u75 75) u82 82),Z1856,Z1856⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7362 u75 75),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4098⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4392,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1317,Z5506,Z1317,Z1317⟩,⟨(R u112 Z2073 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3078,(R (R Z7512 u82 82) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z471,Z4642,Z471,Z471⟩,⟨(R u21 Z1483 21),Z6194,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R (R Z2237 u75 75) u111 111),(R Z7184 u75 75),(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨Z3455,(R Z7610 u83 83),Z3455,Z3455⟩⟩,⟨⟨Z679,Z4935,Z679,Z679⟩,⟨(R u96 Z1652 96),(R Z6426 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),(R (R Z7296 u75 75) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3861,Z7837,Z3861,Z3861⟩⟩,⟨⟨Z1095,Z5219,Z1095,Z1095⟩,⟨Z1911,(R Z6949 u82 82),Z1911,Z1911⟩,⟨(R Z2836 u115 115),(R Z7384 u75 75),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4154⟩⟩,⟨⟨⟨Z283,Z4442,Z283,Z283⟩,⟨Z1362,Z5743,Z1362,Z1362⟩,⟨Z2133,(R Z7104 u83 83),Z2133,Z2133⟩,⟨(R u127 Z3133 127),(R Z7535 u82 82),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨(R Z506 u66 66),Z4734,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1522 32),(R (R Z6250 u75 75) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2269 112),(R Z7211 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3572,(R Z7689 u89 89),Z3572,Z3572⟩⟩,⟨⟨Z735,Z5065,Z735,Z735⟩,⟨Z1752,Z6566,Z1752,Z1752⟩,⟨(R u113 Z2519 113),(R (R Z7314 u75 75) u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3986⟩,⟨⟨Z1148,Z5245,Z1148,Z1148⟩,⟨Z1963,(R Z6970 u83 83),Z1963,Z1963⟩,⟨(R u113 Z2927 113),(R Z7408 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4214⟩⟩,⟨⟨⟨Z320,Z4502,Z320,Z320⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z6062,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2166,Z7134,Z2166,Z2166⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),(R Z7554 u82 82),(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R Z586 u4 4),Z4776,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u96 Z1560 96),(R Z6298 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2306,(R Z7241 u89 89),Z2306,Z2306⟩,⟨Z3660,(R Z7711 u89 89),Z3660,Z3660⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5107,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6887 u82 82),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2671,(R (R Z7344 u75 75) u89 89),Z2671,Z2671⟩,Z4042⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5266,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2002,Z7044,Z2002,Z2002⟩,⟨Z2984,(R Z7437 u89 89),Z2984,Z2984⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4342,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1245 96),Z5427,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),(R Z7069 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3035,Z7468,Z3035,Z3035⟩⟩,⟨⟨(R u68 Z385 68),Z4582,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1456 96),Z6142,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2204,Z7161,Z2204,Z2204⟩,⟨Z3395,(R Z7595 u83 83),Z3395,Z3395⟩⟩,⟨⟨Z657,Z4904,Z657,Z657⟩,⟨(R u32 Z1629 32),(R Z6363 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),Z7269,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3763,Z7770,Z3763,Z3763⟩⟩,⟨⟨Z991,Z5176,Z991,Z991⟩,⟨(R u68 Z1860 68),(R Z6924 u75 75),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2787,(R Z7367 u75 75),Z2787,Z2787⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4402,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1329,Z5602,Z1329,Z1329⟩,⟨Z2083,(R Z7088 u82 82),Z2083,Z2083⟩,⟨Z3092,(R (R Z7516 u82 82) u89 89),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4658,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1489,Z6206,Z1489,Z1489⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z7188 u82 82),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3462,(R Z7615 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z694,Z4957,Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6446 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2481 112),(R Z7300 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3873⟩,⟨⟨(R u21 Z1100 21),Z5227,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1922,(R Z6953 u82 82),Z1922,Z1922⟩,⟨(R u54 Z2852 54),(R Z7393 u75 75),(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z4170⟩⟩,⟨⟨⟨Z293,Z4458,Z293,Z293⟩,⟨Z1370,Z5857,Z1370,Z1370⟩,⟨Z2138,(R Z7119 u89 89),Z2138,Z2138⟩,⟨Z3156,(R Z7539 u82 82),Z3156,Z3156⟩⟩,⟨⟨(R Z511 u66 66),Z4751,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1532 32),(R Z6258 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2279 112),(R Z7217 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3596,(R Z7697 u89 89),Z3596,Z3596⟩⟩,⟨⟨Z739,Z5069,Z739,Z739⟩,⟨(R Z1761 u66 66),Z6598,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2551 113),(R (R Z7319 u75 75) u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3998⟩,⟨⟨(R u21 Z1160 21),Z5253,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6989 u89 89),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2946,(R Z7413 u83 83),Z2946,Z2946⟩,Z4226⟩⟩,⟨⟨⟨Z346,Z4522,Z346,Z346⟩,⟨(R u32 Z1418 32),Z6098,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2176,Z7139,Z2176,Z2176⟩,⟨(R u127 Z3255 127),(R Z7566 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u68 Z605 68),Z4782,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u32 Z1574 32),Z6314,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2312,(R Z7247 u89 89),Z2312,Z2312⟩,⟨Z3688,(R Z7716 u89 89),Z3688,Z3688⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5127,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1826,Z6894,Z1826,Z1826⟩,⟨(R Z2675 u115 115),(R (R Z7349 u75 75) u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z4062⟩,⟨⟨(R u32 Z1209 32),Z5281,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2009,Z7050,Z2009,Z2009⟩,⟨Z2990,(R Z7442 u89 89),Z2990,Z2990⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4358,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5441,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2050 48),Z7074,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3052,(R (R Z7492 u82 82) u83 83),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z392 68),Z4606,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1466,(R Z6170 u75 75),Z1466,Z1466⟩,⟨Z2209,(R (R Z7174 u75 75) u82 82),Z2209,Z2209⟩,⟨Z3433,(R Z7599 u83 83),Z3433,Z3433⟩⟩,⟨⟨Z667,Z4916,Z667,Z667⟩,⟨(R u32 Z1642 32),(R (R Z6406 u83 83) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),Z7275,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3828,Z7779,Z3828,Z3828⟩⟩,⟨⟨(R Z1014 u4 4),Z5185,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1871,(R Z6933 u83 83),Z1871,Z1871⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7373 u75 75),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4130⟩⟩,⟨⟨⟨Z247,Z4410,Z247,Z247⟩,⟨Z1352,Z5636,Z1352,Z1352⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7093 u82 82),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z3101 u128 128),(R (R Z7521 u82 82) u89 89),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z489,Z4678,Z489,Z489⟩,⟨(R (R Z1514 u85 85) u89 89),Z6222,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z7199,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3510,(R Z7620 u83 83),Z3510,Z3510⟩⟩,⟨⟨Z703,Z5057,Z703,Z703⟩,⟨Z1712,(R Z6506 u89 89),Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R Z7305 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3877⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5233,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u54 Z1930 54),(R Z6961 u83 83),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2876,(R Z7397 u75 75),Z2876,Z2876⟩,Z4190⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4478,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1375,Z5951,Z1375,Z1375⟩,⟨Z2145,(R Z7124 u89 89),Z2145,Z2145⟩,⟨(R u54 Z3166 54),(R Z7544 u82 82),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u3 Z520 3),Z4760,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1546 96),(R Z6270 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),(R Z7221 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3617,(R Z7702 u89 89),Z3617,Z3617⟩⟩,⟨⟨Z748,Z5091,Z748,Z748⟩,⟨Z1770,Z6637,Z1770,Z1770⟩,⟨Z2645,(R (R Z7324 u75 75) u83 83),Z2645,Z2645⟩,Z4014⟩,⟨⟨Z1167,Z5258,Z1167,Z1167⟩,⟨Z1980,Z6997,Z1980,Z1980⟩,⟨Z2965,(R Z7417 u83 83),Z2965,Z2965⟩,Z4236⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4536,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1425 32),(R Z6106 u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2183 u110 110),Z7144,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R Z7581 u83 83) u89 89),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨Z618,Z4804,Z618,Z618⟩,⟨(R u32 Z1580 32),Z6326,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2318,Z7253,Z2318,Z2318⟩,⟨Z3716,(R Z7721 u89 89),Z3716,Z3716⟩⟩,⟨⟨Z894,Z5141,Z894,Z894⟩,⟨Z1845,Z6899,Z1845,Z1845⟩,⟨(R u113 Z2718 113),(R Z7353 u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4070⟩,⟨⟨(R u32 Z1216 32),Z5290,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,(R (R Z7055 u75 75) u83 83),Z2016,Z2016⟩,⟨Z2995,Z7452,Z2995,Z2995⟩,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4314,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1232 96),Z5305,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2027 u111 111),(R Z7061 u75 75),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3009,Z7459,Z3009,Z3009⟩⟩,⟨⟨(R Z374 u4 4),Z4556,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1440 96),(R Z6118 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,Z7151,Z2189,Z2189⟩,⟨Z3335,(R (R Z7587 u83 83) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4811,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1603 96),(R (R Z6349 u82 82) u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2341,Z7259,Z2341,Z2341⟩,⟨Z3737,Z7737,Z3737,Z3737⟩⟩,⟨⟨Z941,Z5146,Z941,Z941⟩,⟨(R u68 Z1851 68),Z6908,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u54 Z2749 54),(R Z7359 u75 75),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4086⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4382,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1313,Z5479,Z1313,Z1313⟩,⟨(R u112 Z2067 112),Z7080,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3061,(R (R Z7498 u82 82) u83 83),Z3061,Z3061⟩⟩,⟨⟨(R u65 Z450 65),Z4630,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1480 21),(R Z6182 u83 83),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2218,(R Z7180 u75 75),Z2218,Z2218⟩,⟨Z3451,(R Z7605 u83 83),Z3451,Z3451⟩⟩,⟨⟨Z676,Z4932,Z676,Z676⟩,⟨(R u96 Z1648 96),(R Z6414 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),Z7291,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3858,Z7804,Z3858,Z3858⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5212,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6945,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u127 Z2827 127),(R Z7380 u75 75),(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z4146⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4430,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5727,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2122,(R Z7100 u83 83),Z2122,Z2122⟩,⟨(R (R (R (R Z3126 u53 53) u57 57) u63 63) u189 189),(R Z7531 u82 82),(R (R (R (R Z3126 u53 53) u57 57) u63 63) u189 189),(R (R (R (R Z3126 u53 53) u57 57) u63 63) u189 189)⟩⟩,⟨⟨Z498,Z4714,Z498,Z498⟩,⟨Z1519,(R (R Z6241 u75 75) u83 83),Z1519,Z1519⟩,⟨(R u48 Z2259 48),(R Z7207 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3563,(R Z7631 u83 83),Z3563,Z3563⟩⟩,⟨⟨(R Z721 u110 110),Z5062,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6542,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2516 113),(R (R Z7311 u75 75) u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3978⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5242,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u54 Z1943 54),(R Z6967 u83 83),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R Z2892 u118 118) u128 128),(R Z7404 u82 82),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩,Z4206⟩⟩,⟨⟨⟨Z309,Z4492,Z309,Z309⟩,⟨Z1385,(R Z6045 u82 82),Z1385,Z1385⟩,⟨Z2162,Z7130,Z2162,Z2162⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),(R Z7550 u82 82),(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R u3 Z532 3),Z4771,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u96 Z1557 96),(R Z6290 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2303,(R Z7238 u89 89),Z2303,Z2303⟩,⟨Z3654,(R Z7708 u89 89),Z3654,Z3654⟩⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z5103,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨Z1796,Z6884,Z1796,Z1796⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7330 u75 75) u83 83),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4030⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5263,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1993,(R Z7040 u83 83),Z1993,Z1993⟩,⟨Z2978,(R Z7434 u89 89),Z2978,Z2978⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4330,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1241 96),Z5325,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),(R Z7066 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),Z7465,(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187)⟩⟩,⟨⟨(R u68 Z380 68),Z4570,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1450 96),Z6130,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2201,Z7157,Z2201,Z2201⟩,⟨Z3392,(R Z7591 u83 83),Z3392,Z3392⟩⟩,⟨⟨Z648,Z4852,Z648,Z648⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R Z6359 u82 82) u89 89),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R (R Z2345 u110 110) u111 111),Z7264,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3760,Z7748,Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5163,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u68 Z1857 68),(R (R Z6919 u75 75) u83 83),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7363 u75 75),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4394,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z5537,Z1321,Z1321⟩,⟨(R u112 Z2074 112),(R Z7085 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3080,(R (R Z7513 u82 82) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z472,Z4650,Z472,Z472⟩,⟨(R u21 Z1484 21),Z6201,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R (R Z2238 u75 75) u111 111),(R Z7185 u75 75),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z3456,(R Z7611 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z680,Z4953,Z680,Z680⟩,⟨(R u96 Z1653 96),(R Z6433 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),(R Z7297 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3862,Z7852,Z3862,Z3862⟩⟩,⟨⟨(R u21 Z1096 21),Z5220,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1918,(R Z6950 u82 82),Z1918,Z1918⟩,⟨Z2840,(R Z7385 u75 75),Z2840,Z2840⟩,Z4158⟩⟩,⟨⟨⟨Z287,Z4446,Z287,Z287⟩,⟨Z1363,Z5744,Z1363,Z1363⟩,⟨Z2134,(R Z7105 u83 83),Z2134,Z2134⟩,⟨(R u127 Z3134 127),(R Z7536 u82 82),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨(R Z507 u66 66),Z4736,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1523 32),(R Z6253 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2273 112),(R Z7212 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3575,(R Z7690 u89 89),Z3575,Z3575⟩⟩,⟨⟨Z736,Z5066,Z736,Z736⟩,⟨Z1755,Z6574,Z1755,Z1755⟩,⟨(R u113 Z2520 113),(R (R Z7316 u75 75) u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3990⟩,⟨⟨(R u21 Z1149 21),Z5247,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6982 u89 89),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u113 Z2930 113),(R Z7409 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4218⟩⟩,⟨⟨⟨Z334,Z4506,Z334,Z334⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z6066,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2170,Z7136,Z2170,Z2170⟩,⟨(R u127 Z3248 127),(R Z7556 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z588,Z4779,Z588,Z588⟩,⟨(R u96 Z1561 96),(R Z6306 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2308,(R Z7242 u89 89),Z2308,Z2308⟩,⟨Z3680,(R Z7712 u89 89),Z3680,Z3680⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5110,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6888 u83 83),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2672,(R (R Z7345 u75 75) u89 89),Z2672,Z2672⟩,Z4050⟩,⟨⟨Z1201,Z5272,Z1201,Z1201⟩,⟨Z2004,Z7046,Z2004,Z2004⟩,⟨Z2985,(R Z7438 u89 89),Z2985,Z2985⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4346,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1247 96),Z5433,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),(R Z7071 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 Z3037 127),Z7475,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u68 Z386 68),Z4590,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1457 96),Z6158,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2205,Z7167,Z2205,Z2205⟩,⟨Z3397,(R Z7596 u83 83),Z3397,Z3397⟩⟩,⟨⟨Z660,Z4906,Z660,Z660⟩,⟨(R u32 Z1631 32),(R Z6370 u82 82),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2351 48),Z7270,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3764,Z7774,Z3764,Z3764⟩⟩,⟨⟨Z993,Z5178,Z993,Z993⟩,⟨(R u68 Z1863 68),(R Z6925 u75 75),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2797,(R Z7368 u75 75),Z2797,Z2797⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4404,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,Z5603,Z1330,Z1330⟩,⟨Z2084,(R Z7089 u82 82),Z2084,Z2084⟩,⟨Z3093,(R (R Z7518 u82 82) u89 89),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4662,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1502,Z6210,Z1502,Z1502⟩,⟨Z2242,(R Z7189 u83 83),Z2242,Z2242⟩,⟨Z3463,(R Z7616 u83 83),Z3463,Z3463⟩⟩,⟨⟨Z695,Z4980,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6494 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2483 112),(R Z7301 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3874⟩,⟨⟨(R u21 Z1101 21),Z5230,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1923,(R Z6955 u82 82),Z1923,Z1923⟩,⟨(R u54 Z2853 54),(R Z7394 u75 75),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z4172⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4462,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1371,Z5883,Z1371,Z1371⟩,⟨Z2140,(R Z7120 u89 89),Z2140,Z2140⟩,⟨Z3158,(R Z7540 u82 82),Z3158,Z3158⟩⟩,⟨⟨(R u3 Z517 3),Z4753,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1533 32),(R Z6262 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2280 112),(R Z7218 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3614,(R Z7698 u89 89),Z3614,Z3614⟩⟩,⟨⟨Z740,Z5070,Z740,Z740⟩,⟨(R Z1762 u66 66),Z6602,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2556 113),(R (R (R Z7321 u75 75) u83 83) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4002⟩,⟨⟨(R u21 Z1161 21),Z5254,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6990 u89 89),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2958,(R Z7414 u83 83),Z2958,Z2958⟩,Z4230⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4526,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1419 32),Z6101,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2177,Z7141,Z2177,Z2177⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R Z7578 u83 83) u89 89),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u68 Z606 68),Z4799,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u32 Z1575 32),Z6315,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2313,Z7248,Z2313,Z2313⟩,⟨Z3707,(R Z7717 u89 89),Z3707,Z3707⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5133,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1840 u4 4),Z6895,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R Z2676 u115 115),(R (R Z7350 u75 75) u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z4064⟩,⟨⟨(R u32 Z1210 32),Z5287,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2010,Z7051,Z2010,Z2010⟩,⟨Z2991,Z7445,Z2991,Z2991⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4362,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5444,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2058 112),Z7075,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3054,(R (R Z7493 u82 82) u83 83),Z3054,Z3054⟩⟩,⟨⟨(R u68 Z398 68),Z4610,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u21 Z1471 21),Z6174,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2211,(R (R Z7175 u75 75) u83 83),Z2211,Z2211⟩,⟨Z3434,(R Z7601 u83 83),Z3434,Z3434⟩⟩,⟨⟨Z668,Z4923,Z668,Z668⟩,⟨(R u96 Z1643 96),(R Z6409 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),Z7277,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3829,Z7783,Z3829,Z3829⟩⟩,⟨⟨(R u68 Z1034 68),Z5197,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1873,(R Z6935 u89 89),Z1873,Z1873⟩,⟨(R u127 Z2815 127),(R Z7374 u75 75),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z4134⟩⟩,⟨⟨⟨Z261,Z4414,Z261,Z261⟩,⟨(R (R Z1354 u82 82) u89 89),Z5658,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7096 u83 83) u89 89),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z3103 u128 128),(R Z7522 u82 82),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z491,Z4682,Z491,Z491⟩,⟨(R Z1515 u89 89),Z6223,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z7202 u82 82) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3515,(R Z7621 u83 83),Z3515,Z3515⟩⟩,⟨⟨Z705,Z5058,Z705,Z705⟩,⟨Z1723,(R Z6510 u89 89),Z1723,Z1723⟩,⟨(R u113 Z2508 113),(R Z7306 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3878⟩,⟨⟨(R u54 Z1114 54),Z5236,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1931,(R Z6962 u83 83),Z1931,Z1931⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R Z7398 u82 82) u83 83),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩,Z4194⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4482,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1376,Z6030,Z1376,Z1376⟩,⟨Z2146,(R Z7125 u89 89),Z2146,Z2146⟩,⟨(R u54 Z3175 54),(R Z7545 u82 82),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z522,Z4761,Z522,Z522⟩,⟨(R u96 Z1547 96),(R Z6278 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),(R Z7223 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3618,(R Z7703 u89 89),Z3618,Z3618⟩⟩,⟨⟨Z749,Z5092,Z749,Z749⟩,⟨(R u3 Z1772 3),Z6641,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2646,(R (R Z7325 u75 75) u83 83),Z2646,Z2646⟩,Z4018⟩,⟨⟨Z1173,Z5259,Z1173,Z1173⟩,⟨Z1988,Z7018,Z1988,Z1988⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7419 u83 83),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z4238⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4538,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1426 32),Z6110,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2184 u110 110),Z7145,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7582 u83 83) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z621,Z4805,Z621,Z621⟩,⟨(R u96 Z1599 96),Z6334,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2319,Z7254,Z2319,Z2319⟩,⟨Z3719,(R Z7727 u89 89),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5142,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1846,(R Z6901 u75 75),Z1846,Z1846⟩,⟨(R u113 Z2719 113),(R Z7354 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4074⟩,⟨⟨(R u32 Z1218 32),Z5293,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2019,(R (R Z7057 u75 75) u89 89),Z2019,Z2019⟩,⟨Z2996,Z7453,Z2996,Z2996⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1235 96),Z5307,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2028 u111 111),(R Z7062 u75 75),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),Z7460,(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187)⟩⟩,⟨⟨Z377,Z4558,Z377,Z377⟩,⟨(R u96 Z1444 96),(R Z6125 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2191,Z7152,Z2191,Z2191⟩,⟨Z3337,(R Z7588 u83 83),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4817,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1604 96),(R (R Z6350 u82 82) u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2342 u110 110) u111 111),Z7261,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3741,Z7738,Z3741,Z3741⟩⟩,⟨⟨(R u3 Z942 3),Z5152,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u68 Z1853 68),Z6914,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u54 Z2750 54),(R Z7360 u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4090⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4386,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1315,Z5491,Z1315,Z1315⟩,⟨(R u112 Z2070 112),Z7081,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3075,(R (R Z7499 u82 82) u83 83),Z3075,Z3075⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4634,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u21 Z1481 21),(R Z6190 u89 89),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2223,(R Z7181 u75 75),Z2223,Z2223⟩,⟨Z3452,(R Z7608 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z677,Z4933,Z677,Z677⟩,⟨(R u96 Z1649 96),(R Z6415 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),(R (R Z7293 u75 75) u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3859,Z7819,Z3859,Z3859⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5213,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1899,(R (R Z6946 u82 82) u83 83),Z1899,Z1899⟩,⟨(R u127 Z2828 127),(R Z7381 u75 75),(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z4148⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4434,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R Z1359 u82 82),Z5733,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2125,(R Z7101 u83 83),Z2125,Z2125⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7532 u82 82),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z501,Z4722,Z501,Z501⟩,⟨(R u32 Z1520 32),(R (R Z6242 u75 75) u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2260 48),(R Z7208 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3564,(R Z7632 u83 83),Z3564,Z3564⟩⟩,⟨⟨(R Z723 u110 110),Z5063,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1749,Z6557,Z1749,Z1749⟩,⟨(R u113 Z2517 113),(R (R Z7312 u75 75) u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3982⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5243,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1954,(R Z6968 u83 83),Z1954,Z1954⟩,⟨(R u113 Z2921 113),(R Z7405 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4210⟩⟩,⟨⟨⟨Z310,Z4494,Z310,Z310⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R Z6050 u83 83),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2164,Z7131,Z2164,Z2164⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7551 u82 82),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z565,Z4773,Z565,Z565⟩,⟨(R u96 Z1558 96),(R Z6293 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2304,(R Z7239 u89 89),Z2304,Z2304⟩,⟨Z3656,(R Z7709 u89 89),Z3656,Z3656⟩⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z5104,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R Z1812 u115 115),(R Z6885 u75 75),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7331 u75 75) u83 83),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4034⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5264,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1996,(R Z7042 u89 89),Z1996,Z1996⟩,⟨Z2979,(R Z7435 u89 89),Z2979,Z2979⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4334,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1242 96),Z5368,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R Z7067 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u127 Z3031 127),Z7466,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z382,Z4574,Z382,Z382⟩,⟨(R u96 Z1451 96),Z6134,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2202,Z7159,Z2202,Z2202⟩,⟨Z3393,(R Z7593 u83 83),Z3393,Z3393⟩⟩,⟨⟨Z651,Z4854,Z651,Z651⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z6361 u82 82),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R Z2346 u110 110),Z7265,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3761,Z7753,Z3761,Z3761⟩⟩,⟨⟨Z989,Z5167,Z989,Z989⟩,⟨Z1858,(R (R Z6921 u75 75) u89 89),Z1858,Z1858⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7364 u75 75),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4398,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1325,Z5595,Z1325,Z1325⟩,⟨(R u112 Z2076 112),(R Z7086 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3081,(R (R Z7514 u82 82) u89 89),Z3081,Z3081⟩⟩,⟨⟨Z475,Z4652,Z475,Z475⟩,⟨Z1485,Z6203,Z1485,Z1485⟩,⟨(R Z2239 u75 75),(R Z7186 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3458,(R Z7612 u83 83),Z3458,Z3458⟩⟩,⟨⟨Z692,Z4955,Z692,Z692⟩,⟨(R u96 Z1655 96),(R Z6437 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),(R Z7298 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3863⟩,⟨⟨(R u21 Z1098 21),Z5222,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1919,(R Z6951 u82 82),Z1919,Z1919⟩,⟨(R u54 Z2841 54),(R Z7386 u75 75),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z4162⟩⟩,⟨⟨⟨Z288,Z4450,Z288,Z288⟩,⟨Z1364,Z5745,Z1364,Z1364⟩,⟨Z2135,(R Z7106 u83 83),Z2135,Z2135⟩,⟨(R u127 Z3135 127),(R Z7537 u82 82),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨(R Z509 u66 66),Z4742,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1530 32),(R Z6254 u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2274 112),(R Z7214 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3589,(R Z7693 u89 89),Z3589,Z3589⟩⟩,⟨⟨Z737,Z5067,Z737,Z737⟩,⟨Z1759,Z6577,Z1759,Z1759⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R Z7317 u75 75) u82 82),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3994⟩,⟨⟨(R u21 Z1151 21),Z5248,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1972 u110 110),(R Z6983 u89 89),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u113 Z2933 113),(R Z7410 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4222⟩⟩,⟨⟨⟨Z335,Z4514,Z335,Z335⟩,⟨Z1413,Z6070,Z1413,Z1413⟩,⟨Z2171,Z7137,Z2171,Z2171⟩,⟨(R u127 Z3250 127),(R Z7561 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z590 u4 4),Z4780,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1570,Z6310,Z1570,Z1570⟩,⟨Z2310,(R Z7244 u89 89),Z2310,Z2310⟩,⟨Z3683,(R Z7714 u89 89),Z3683,Z3683⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5116,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,(R Z6890 u89 89),Z1818,Z1818⟩,⟨Z2673,(R (R Z7346 u75 75) u89 89),Z2673,Z2673⟩,Z4054⟩,⟨⟨(R u32 Z1203 32),Z5277,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2006,Z7047,Z2006,Z2006⟩,⟨Z2988,(R Z7440 u89 89),Z2988,Z2988⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4350,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1255,Z5436,Z1255,Z1255⟩,⟨(R u48 Z2047 48),Z7072,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u127 Z3044 127),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z389,Z4594,Z389,Z389⟩,⟨(R u96 Z1458 96),Z6162,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2206,Z7172,Z2206,Z2206⟩,⟨Z3399,(R Z7597 u83 83),Z3399,Z3399⟩⟩,⟨⟨Z665,Z4910,Z665,Z665⟩,⟨(R u32 Z1632 32),(R Z6377 u82 82),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),Z7271,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3826,Z7775,Z3826,Z3826⟩⟩,⟨⟨Z1002,Z5183,Z1002,Z1002⟩,⟨(R u68 Z1864 68),(R Z6930 u75 75),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),(R Z7369 u75 75),(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4406,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1333,Z5632,Z1333,Z1333⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7091 u82 82),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3094,(R (R Z7519 u82 82) u89 89),Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4666,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1508,Z6218,Z1508,Z1508⟩,⟨(R u48 Z2243 48),(R Z7191 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3464,(R Z7617 u83 83),Z3464,Z3464⟩⟩,⟨⟨Z697,Z5003,Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6498 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2485 112),(R Z7303 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3875⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5231,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1924,(R Z6956 u82 82),Z1924,Z1924⟩,⟨Z2865,(R Z7395 u75 75),Z2865,Z2865⟩,Z4174⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4470,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1372,Z5887,Z1372,Z1372⟩,⟨Z2141,(R Z7121 u89 89),Z2141,Z2141⟩,⟨(R u54 Z3163 54),(R Z7542 u82 82),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z518,Z4754,Z518,Z518⟩,⟨(R u32 Z1534 32),(R Z6266 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2281 112),(R Z7219 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3615,(R Z7699 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z745,Z5071,Z745,Z745⟩,⟨(R Z1763 u66 66),Z6606,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R Z2574 u82 82) u118 118),(R (R Z7322 u75 75) u83 83),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z4006⟩,⟨⟨(R u21 Z1163 21),Z5255,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1977,(R Z6991 u89 89),Z1977,Z1977⟩,⟨Z2959,(R Z7415 u83 83),Z2959,Z2959⟩,Z4232⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4530,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1420 32),Z6102,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2178,Z7142,Z2178,Z2178⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R Z7579 u83 83) u89 89),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u68 Z611 68),Z4800,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u32 Z1577 32),Z6318,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2314,Z7250,Z2314,Z2314⟩,⟨Z3708,(R Z7719 u89 89),Z3708,Z3708⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5139,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1843 u4 4),Z6897,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R Z2677 u115 115),(R (R Z7351 u75 75) u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z4066⟩,⟨⟨(R u32 Z1212 32),Z5288,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2013,(R Z7053 u75 75),Z2013,Z2013⟩,⟨Z2993,Z7446,Z2993,Z2993⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4370,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1307,Z5455,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z7076,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3055,(R (R Z7494 u82 82) u83 83),Z3055,Z3055⟩⟩,⟨⟨Z403,Z4614,Z403,Z403⟩,⟨(R u21 Z1475 21),(R Z6177 u82 82),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2212,(R (R Z7177 u75 75) u89 89),Z2212,Z2212⟩,⟨Z3436,(R Z7602 u83 83),Z3436,Z3436⟩⟩,⟨⟨Z669,Z4926,Z669,Z669⟩,⟨(R u96 Z1644 96),(R Z6410 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),Z7279,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3830,Z7785,Z3830,Z3830⟩⟩,⟨⟨(R u68 Z1035 68),Z5203,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6936,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u127 Z2821 127),(R Z7375 u75 75),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z4136⟩⟩,⟨⟨⟨Z262,Z4416,Z262,Z262⟩,⟨(R (R Z1355 u82 82) u89 89),Z5712,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2110,(R Z7097 u83 83),Z2110,Z2110⟩,⟨(R Z3104 u128 128),(R Z7524 u82 82),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z492,Z4686,Z492,Z492⟩,⟨(R Z1516 u85 85),Z6230,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2253 48),(R (R Z7204 u82 82) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3536,(R Z7627 u83 83),Z3536,Z3536⟩⟩,⟨⟨Z714,Z5059,Z714,Z714⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6522 u89 89),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2509 113),(R (R (R Z7307 u75 75) u82 82) u83 83),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3879⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5238,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u54 Z1932 54),(R Z6963 u83 83),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R Z2888 u118 118) u128 128),(R (R Z7400 u82 82) u89 89),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩,Z4198⟩⟩,⟨⟨⟨Z300,Z4484,Z300,Z300⟩,⟨Z1378,Z6034,Z1378,Z1378⟩,⟨Z2156,(R Z7127 u89 89),Z2156,Z2156⟩,⟨(R u54 Z3176 54),(R Z7546 u82 82),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u3 Z529 3),Z4763,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1548 96),(R Z6281 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2292,(R Z7224 u83 83),Z2292,Z2292⟩,⟨Z3619,(R Z7704 u89 89),Z3619,Z3619⟩⟩,⟨⟨Z764,Z5093,Z764,Z764⟩,⟨(R u3 Z1774 3),Z6642,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2647,(R (R Z7326 u75 75) u83 83),Z2647,Z2647⟩,Z4020⟩,⟨⟨Z1184,Z5260,Z1184,Z1184⟩,⟨Z1989,(R Z7037 u75 75),Z1989,Z1989⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7420 u83 83),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z4240⟩⟩,⟨⟨⟨Z353,Z4542,Z353,Z353⟩,⟨(R u32 Z1430 32),Z6111,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2185 u110 110),Z7146,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7584 u83 83) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z622,Z4806,Z622,Z622⟩,⟨(R u96 Z1600 96),Z6338,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2338,Z7256,Z2338,Z2338⟩,⟨Z3724,(R Z7730 u89 89),Z3724,Z3724⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5143,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1847,(R Z6903 u82 82),Z1847,Z1847⟩,⟨(R u113 Z2724 113),(R Z7355 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4078⟩,⟨⟨(R u32 Z1219 32),Z5298,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2022,(R Z7058 u75 75),Z2022,Z2022⟩,⟨Z2997,Z7455,Z2997,Z2997⟩,Z4298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33779 ok33779)
